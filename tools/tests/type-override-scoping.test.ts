import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compile(tsText: string, backend: "dafny" | "lean" = "dafny"): string {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile("/override_scoping.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
    return emitDafnyFile(combined);
  }
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function verifyDafny(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-override-scoping-"));
  try {
    const p = join(dir, "override_scoping.dfy");
    const dfy = compile(tsText, "dafny");
    writeFileSync(p, dfy);
    const stdlib = dfy.includes("Std.") ? ["--standard-libraries"] : [];
    const res = spawnSync("dafny", ["verify", ...stdlib, "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr, dfy };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("shadowed parameter and local //@ type overrides do not leak onto inner or for...in bindings", () => {
  const trueSrc = `//@ verify
export function compareForIn(k: number, arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures \\result
  for (const k in arr) return k < "1";
  return false;
}

//@ verify
export function compareBlock(k: number): boolean {
  //@ type k nat
  //@ ensures \\result
  {
    const k = "0";
    return k < "1";
  }
}

//@ verify
export function compareLocalOuter(arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures \\result
  const k = 0;
  for (const k in arr) return k < "1";
  return k === 0;
}

//@ verify
export function compareNestedLocalShadow(): boolean {
  //@ type k nat
  //@ ensures \\result
  const k = 0;
  {
    const k = "0";
    return k < "1";
  }
}

//@ verify
export function compareNestedBeforeEnclosing(flag: boolean): boolean {
  //@ type k nat
  //@ ensures \\result
  if (flag) {
    const k = "0";
    return k < "1";
  }
  const k = 0;
  return k === 0;
}

//@ verify
export function compareGlobalRenamedOuterShadow(flag: boolean): boolean {
  //@ type Map nat
  //@ requires flag
  //@ ensures \\result
  if (flag) {
    const Map = 0;
    for (const _ of [0]) {
      const Map = "0";
      return Map < "1";
    }
    return Map === 0;
  }
  return false;
}
`;
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, `true postconditions should verify:\n${ok.output}\n${ok.dfy}`);
  assert.match(ok.dfy, /method compareForIn\(k: nat,/);
  assert.match(ok.dfy, /JSStringLt\(k_2, "1"\)/);

  // False postconditions (the #602 counterexample and block-shadow variant) must fail.
  const falseForIn = verifyDafny(`//@ verify
export function compare(k: number, arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures !\\result
  for (const k in arr) return k < "1";
  return false;
}
`);
  assert.notEqual(falseForIn.status, 0, `false for...in postcondition must fail:\n${falseForIn.output}`);
  assert.match(falseForIn.output, /postcondition could not be proved/);

  const falseBlock = verifyDafny(`//@ verify
export function compare2(k: number): boolean {
  //@ type k nat
  //@ ensures !\\result
  {
    const k = "0";
    return k < "1";
  }
}
`);
  assert.notEqual(falseBlock.status, 0, `false block postcondition must fail:\n${falseBlock.output}`);
  assert.match(falseBlock.output, /postcondition could not be proved/);

  const lean = compile(`//@ verify
export function compare2(k: number): boolean {
  //@ type k nat
  {
    const k = "0";
    return k < "1";
  }
}
`, "lean");
  assert.match(lean, /\(k : Nat\)/);
  assert.match(lean, /let k_2 := "0"/);
});

test("nested for-before-let does not inherit outer //@ type override, while sibling loops still do", () => {
  const src = `//@ verify
export function sumThenCount(xs: number[]): number {
  //@ type i nat
  //@ ensures \\result >= 0
  let total = 0;
  for (let i = 0; i < xs.length; i = i + 1) {
    //@ invariant i <= xs.length
    //@ invariant total >= 0
    //@ decreases xs.length - i
    if (xs[i]! > 0) total = total + 1;
  }
  let i = 0;
  while (i < total) {
    //@ invariant 0 <= i && i <= total
    //@ invariant total >= 0
    //@ decreases total - i
    i = i + 1;
  }
  return total;
}
`;
  const ok = verifyDafny(src);
  assert.equal(ok.status, 0, `block-scope reuse should verify:\n${ok.output}\n${ok.dfy}`);
  const lean = compile(src, "lean");
  assert.match(lean, /let mut i_2 : Int := 0/);
  assert.match(lean, /let mut i : Nat := 0/);

  const siblingLoops = `//@ verify
export function twoLoops(xs: number[]): number {
  //@ type i nat
  //@ ensures \\result >= 0
  let total = 0;
  for (let i = 0; i < xs.length; i = i + 1) {
    //@ invariant i <= xs.length
    //@ invariant total >= 0
    //@ decreases xs.length - i
    if (xs[i]! > 0) total = total + 1;
  }
  for (let i = 0; i < xs.length; i = i + 1) {
    //@ invariant i <= xs.length
    //@ invariant total >= 0
    //@ decreases xs.length - i
    if (xs[i]! < 0) total = total + 1;
  }
  return total;
}
`;
  const siblingOk = verifyDafny(siblingLoops);
  assert.equal(siblingOk.status, 0, `sibling loops should verify:\n${siblingOk.output}\n${siblingOk.dfy}`);
  const siblingLean = compile(siblingLoops, "lean");
  assert.match(siblingLean, /let mut i : Nat := 0/);
  assert.match(siblingLean, /let mut i_2 : Nat := 0/);
});

test("for...in key bypasses //@ type overrides regardless of loop order", () => {
  const falseRes = verifyDafny(`//@ verify
export function f(xs: string[]): boolean {
  //@ type k nat
  //@ requires xs.length === 1 && xs[0] === "a"
  //@ ensures !\\result
  for (const k in xs) {
    //@ invariant _k_idx === 0
    if (k < "1") return true;
  }
  for (let k = 0; k < xs.length; k++) {
    //@ invariant 0 <= k && k <= xs.length
    if (xs[k] === "b") return true;
  }
  return false;
}
`);
  assert.notEqual(falseRes.status, 0, `false postcondition must fail:\n${falseRes.output}\n${falseRes.dfy}`);
  assert.match(falseRes.output, /postcondition could not be proved/);
  assert.match(falseRes.dfy, /JSStringLt\(k, "1"\)/);

  const trueRes = verifyDafny(`//@ verify
export function f(xs: string[]): boolean {
  //@ type k nat
  //@ requires xs.length === 1 && xs[0] === "a"
  //@ ensures \\result
  for (const k in xs) {
    //@ invariant _k_idx === 0
    if (k < "1") return true;
  }
  for (let k = 0; k < xs.length; k++) {
    //@ invariant 0 <= k && k <= xs.length
    if (xs[k] === "b") return true;
  }
  return false;
}
`);
  assert.equal(trueRes.status, 0, `true postcondition should verify:\n${trueRes.output}\n${trueRes.dfy}`);

  const swappedFalse = verifyDafny(`//@ verify
export function g(xs: string[]): boolean {
  //@ type k nat
  //@ requires xs.length === 1 && xs[0] === "a"
  //@ ensures !\\result
  for (let k = 0; k < xs.length; k++) {
    //@ invariant 0 <= k && k <= xs.length
    if (xs[k] === "b") return true;
  }
  for (const k in xs) {
    //@ invariant _k_idx === 0
    if (k < "1") return true;
  }
  return false;
}
`);
  assert.notEqual(swappedFalse.status, 0, `swapped false postcondition must fail:\n${swappedFalse.output}\n${swappedFalse.dfy}`);
  assert.match(swappedFalse.output, /postcondition could not be proved/);
  assert.match(swappedFalse.dfy, /JSStringLt\(k_2, "1"\)/);
});

test("counting-loop initializers shadowing an enclosing local do not inherit outer //@ type nat", () => {
  const nestedFalse = verifyDafny(`//@ verify
export function f(flag: boolean): boolean {
  //@ type k nat
  //@ ensures !\\result
  if (flag) {
    for (let k = "0"; flag;) {
      //@ decreases 0
      return k < "1";
    }
  }
  const k = 0;
  return k !== 0;
}
`);
  assert.notEqual(nestedFalse.status, 0, `nested string for-init false contract must fail:\n${nestedFalse.output}\n${nestedFalse.dfy}`);
  assert.match(nestedFalse.output, /postcondition could not be proved/);
  assert.match(nestedFalse.dfy, /JSStringLt\(k_2, "1"\)/);

  const sameBlockFalse = verifyDafny(`//@ verify
export function g(flag: boolean): boolean {
  //@ type k nat
  //@ ensures !\\result
  for (let k = "0"; flag;) {
    //@ decreases 0
    return k < "1";
  }
  const k = 0;
  return k !== 0;
}
`);
  assert.notEqual(sameBlockFalse.status, 0, `same-block string for-init false contract must fail:\n${sameBlockFalse.output}\n${sameBlockFalse.dfy}`);
  assert.match(sameBlockFalse.output, /postcondition could not be proved/);
  assert.match(sameBlockFalse.dfy, /JSStringLt\(k_2, "1"\)/);
});
