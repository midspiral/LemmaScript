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

function compile(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile("/nat_arith.ts", tsText, { overwrite: true });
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
  const dir = mkdtempSync(join(tmpdir(), "lsc-nat-arith-"));
  try {
    const p = join(dir, "nat_arith.dfy");
    writeFileSync(p, compile(tsText, "dafny"));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("nat-left arithmetic widens to int so % uses JSRem and Math.floor uses Int.fdiv (#427)", () => {
  const remSrc = `//@ verify
//@ requires x === 1
//@ ensures \\result === -1
export function negRem(x: number): number {
  return (0 - x) % 3;
}
//@ verify
//@ requires x === -1
//@ ensures \\result === -1
export function addRem(x: number): number {
  return (0 + x) % 3;
}
//@ verify
//@ requires x === -1
//@ ensures \\result === -1
export function mulRem(x: number): number {
  return (1 * x) % 3;
}
//@ verify
//@ requires arr.length === 0
//@ ensures \\result === -1
export function lenSubRem(arr: number[]): number {
  return (arr.length - 1) % 3;
}`;
  const dafny = compile(remSrc, "dafny");
  assert.match(dafny, /JSRem\(\(0 - x\), 3\)/, dafny);
  assert.match(dafny, /JSRem\(\(0 \+ x\), 3\)/, dafny);
  assert.match(dafny, /JSRem\(\(1 \* x\), 3\)/, dafny);
  assert.match(dafny, /JSRem\(\(\|arr\| - 1\), 3\)/, dafny);
  const ok = verifyDafny(remSrc);
  assert.equal(ok.status, 0, ok.output);

  const bad = verifyDafny(`//@ verify
//@ requires x === 1
//@ ensures \\result === 2
export function negRemFalse(x: number): number {
  return (0 - x) % 3;
}`);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const leanRem = compile(remSrc, "lean");
  assert.equal((leanRem.match(/Int\.tmod /g) ?? []).length, 4, leanRem);

  const leanFloor = compile(`//@ verify
//@ requires a === 7 && b === 2
//@ ensures \\result === -4
export function negFloorDiv(a: number, b: number): number {
  return Math.floor(a / (0 - b));
}`, "lean");
  assert.match(leanFloor, /Int\.fdiv a \(0 - b\)/, leanFloor);
});

test("Lean coerces Nat operands of subtraction to Int so .length/.size - k does not saturate at 0 (#429)", () => {
  const lean = compile(`//@ verify
//@ ensures \\result === false
export function isEmptyViaSub(arr: number[]): boolean {
  return arr.length - 1 < 0;
}
//@ verify
export function sizeDiff(a: number[], b: number[]): number {
  return a.length - b.length;
}
//@ verify
export function litSub(): boolean {
  return 1 - 2 < 0;
}
//@ verify
export function sumWithDecreases(arr: number[]): number {
  let i = 0;
  while (i < arr.length) {
    //@ decreases arr.length - i
    i = i + 1;
  }
  return i;
}`, "lean");
  assert.match(lean, /\(arr\.size : Int\) - 1 < 0/, lean);
  assert.match(lean, /\(a\.size : Int\) - \(b\.size : Int\)/, lean);
  assert.match(lean, /\(1 : Int\) - 2 < 0/, lean);
  assert.match(lean, /decreasing arr\.size - i/, lean);
});

test("Lean coerces signed subtraction back to Nat at Nat call, var, and return boundaries (#429)", () => {
  const lean = compile(`//@ pure
function sumTo(arr: number[], n: number): number {
  //@ type n nat
  //@ requires n <= arr.length
  if (n === 0) return 0;
  return sumTo(arr, n - 1) + arr[n - 1]!;
}
export function decNat(n: number): number {
  //@ type n nat
  //@ type x nat
  //@ type \\result nat
  //@ requires n > 0
  let x = n;
  x = x - 1;
  return x;
}
export function retNat(n: number): number {
  //@ type n nat
  //@ type \\result nat
  //@ requires n > 0
  return n - 1;
}`, "lean");
  // Pure mirror preserved and Nat call arg coerced via .toNat
  assert.match(lean, /def sumTo \(arr : Array Int\) \(n : Nat\) : Int :=/, lean);
  assert.match(lean, /sumTo arr \(\(n : Int\) - 1\)\.toNat \+ arr\[\(\(n : Int\) - 1\)\.toNat\]!/, lean);
  assert.doesNotMatch(lean, /LemmaScript\.arrayGet/, lean);
  // Nat local assignment and Nat return coerced via .toNat with nonnegativity assertions
  assert.match(lean, /assertGadget \(0 ≤ \(x : Int\) - 1\)\n\s+x := \(\(x : Int\) - 1\)\.toNat/, lean);
  assert.match(lean, /method retNat \(n : Nat\) returns \(res : Nat\)[\s\S]*?assertGadget \(0 ≤ \(n : Int\) - 1\)\n\s+return \(\(n : Int\) - 1\)\.toNat/, lean);
});

test("Lean requires nonnegativity assertGadget at Int -> Nat call boundaries and blocks Pure bypass (#429)", () => {
  const lean = compile(`//@ verify
function idNat(n: number): number {
  //@ type n nat
  return n;
}
//@ verify
export function badNegCall(): number {
  return idNat(0 - 1);
}
//@ verify
export function badNegCaller(): number {
  return badNegCall();
}
//@ verify
export function guardedPredCall(n: number): number {
  //@ type n nat
  if (n > 0) {
    return idNat(n - 1);
  }
  return 0;
}`, "lean");
  const defOnly = lean.slice(lean.indexOf("set_option velvet.semantics.termination"));
  assert.match(defOnly, /method badNegCall[\s\S]*?assertGadget \(0 ≤ \(0 : Int\) - 1\)\n\s+let _t\d+ ← idNat \(\(0 : Int\) - 1\)\.toNat/, defOnly);
  assert.match(defOnly, /method badNegCaller[\s\S]*?let _t\d+ ← badNegCall/, defOnly);
  assert.match(defOnly, /method guardedPredCall[\s\S]*?if n > 0 then\n\s+assertGadget \(0 ≤ \(n : Int\) - 1\)\n\s+let _t\d+ ← idNat \(\(n : Int\) - 1\)\.toNat/, defOnly);
  assert.doesNotMatch(defOnly, /return Pure\.badNegCall/, defOnly);
  assert.doesNotMatch(defOnly, /return Pure\.badNegCaller/, defOnly);
});
