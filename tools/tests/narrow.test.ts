import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { classify, classifyContent } from "../fixtures/negated-array-ternary.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileInline(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/narrow_inline.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  }
  return [typesFile ? emitLeanFile(typesFile) : "", emitLeanFile(defFile)].filter(Boolean).join("\n\n");
}

function verifyDafnyInline(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-narrow-"));
  try {
    const p = join(dir, "narrow.dfy");
    writeFileSync(p, compileInline(tsText, "dafny"));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function fixture() {
  const project = new Project({ compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const source = project.addSourceFileAtPath(fileURLToPath(new URL("../fixtures/negated-array-ternary.ts", import.meta.url)));
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "the regression must be valid TypeScript");
  return narrowModule(resolveModule(extractModule(source)));
}

test("negated Array.isArray ternaries agree with source execution for both variants", () => {
  for (const value of ["", "text", [], [0]] as (string | number[])[]) {
    const expected = Array.isArray(value) ? 2 : 1;
    assert.equal(classify(value), expected);
    assert.equal(classifyContent({ content: value }), expected);
  }
  for (const fn of fixture().functions) {
    const statement = fn.body[0];
    assert.equal(statement.kind, "return");
    if (statement.kind !== "return") continue;
    const value = statement.value;
    assert.equal(value.kind, "tagMatch");
    if (value.kind !== "tagMatch") continue;
    assert.equal(value.cases[0].variant, "NonArrayBranch");
    assert.deepEqual(value.cases[0].body, { kind: "num", value: 1, ty: { kind: "nat" } });
    assert.deepEqual(value.fallthrough, { kind: "num", value: 2, ty: { kind: "nat" } });
  }
});

test("Dafny preserves the branches of negated array tests on variables and paths", () => {
  const { typesFile, defFile } = transformModuleDafny(fixture());
  const output = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  assert.equal([...output.matchAll(/case NonArrayBranch\([^)]*\) =>\s+1\s+case _ =>\s+2/g)].length, 2, output);
});

test("Lean preserves the branches of negated array tests on variables and paths", () => {
  const { typesFile } = transformModuleLean(fixture());
  assert.ok(typesFile);
  resetLeanModule();
  const output = emitLeanFile(typesFile);
  assert.equal([...output.matchAll(/\| \.NonArrayBranch [^\n]+ =>\s+1\s+\| _ =>\s+2/g)].length, 2, output);
});

test("ruleNullishIndex and ruleOptChainIndex unwrap optional and nullish array elements (#422)", () => {
  const src = `interface Box { x: number; }
export function getOrFallback(
  arr: (number | undefined)[],
  i: number,
  fallback: number | undefined,
): number | undefined {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === undefined && i === 0 && fallback === 99
  //@ ensures \\result === 99
  return arr[i] ?? fallback;
}
export function readOptBox(
  arr: (Box | undefined)[],
  i: number,
): number | undefined {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === undefined && i === 0
  //@ ensures \\result === undefined
  return arr[i]?.x;
}
export function getNullishOrFallback(
  arr: (number | null | undefined)[],
  i: number,
  fallback: number,
): number {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === null && i === 0 && fallback === 7
  //@ ensures \\result === 7
  return arr[i] ?? fallback;
}`;
  const ok = verifyDafnyInline(src);
  assert.equal(ok.status, 0, ok.output);

  const bad = verifyDafnyInline(`export function getOrFallbackFalse(
  arr: (number | undefined)[],
  i: number,
  fallback: number | undefined,
): number | undefined {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === undefined && i === 0 && fallback === 99
  //@ ensures \\result === undefined
  return arr[i] ?? fallback;
}`);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compileInline(src, "lean");
  assert.match(lean, /match arr\[i\.toNat\]! with/, lean);
});

test("ruleImplOptional checks value truthiness for falsy-capable bare optional premises (#438)", () => {
  const falseBool = `//@ verify
//@ requires enabled ==> limit > 0
//@ ensures \\result === 1
export function checkLimit(enabled: boolean | undefined, limit: number): number {
  if (enabled !== undefined) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}`;
  const badBool = verifyDafnyInline(falseBool);
  assert.notEqual(badBool.status, 0, badBool.output);
  assert.match(badBool.output, /Error: a postcondition could not be proved/, badBool.output);

  const trueBool = `//@ verify
//@ requires enabled ==> limit > 0
//@ ensures \\result === 1
export function checkLimitSound(enabled: boolean | undefined, limit: number): number {
  if (enabled) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}
//@ verify
//@ requires n ==> limit > 0
//@ ensures \\result === 1
export function checkNumSound(n: number | undefined, limit: number): number {
  if (n) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}
//@ verify
//@ requires s ==> limit > 0
//@ ensures \\result === 1
export function checkStrSound(s: string | undefined, limit: number): number {
  if (s) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}`;
  const ok = verifyDafnyInline(trueBool);
  assert.equal(ok.status, 0, ok.output);

  const lean = compileInline(falseBool, "lean");
  assert.match(lean, /match enabled with \| \.some _enabled_val => if _enabled_val then limit > 0 else true \| \.none => true/, lean);
});

test("ruleDiscriminantChain does not merge non-terminating if with a following else or scrutinee mutation (#433)", () => {
  const trueSrc = `type Tag = { kind: "a" } | { kind: "b" } | { kind: "c" };
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 3
export function fallthroughElse(x: Tag): number {
  let r = 0;
  if (x.kind === "a") {
    r = 1;
  }
  if (x.kind === "b") {
    r = 2;
  } else {
    r = 3;
  }
  return r;
}
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 2
export function reassignScrutinee(x: Tag): number {
  let cur: Tag = x;
  let r = 0;
  if (cur.kind === "a") {
    cur = { kind: "b" };
  }
  if (cur.kind === "b") {
    r = 2;
  }
  return r;
}
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 3
export function repeatVariant(x: Tag): number {
  let r = 0;
  if (x.kind === "a") {
    r = r + 1;
  }
  if (x.kind === "a") {
    r = r + 2;
  }
  return r;
}`;
  const ok = verifyDafnyInline(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseSrc = `type Tag = { kind: "a" } | { kind: "b" } | { kind: "c" };
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 1
export function badChain(x: Tag): number {
  let r = 0;
  if (x.kind === "a") {
    r = 1;
  }
  if (x.kind === "b") {
    r = 2;
  } else {
    r = 3;
  }
  return r;
}`;
  const bad = verifyDafnyInline(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compileInline(falseSrc, "lean");
  assert.equal((lean.match(/if \(match x with/g) ?? []).length, 2, lean);
});

test("a later presence check cannot hide an earlier obligation in an if or a discarded &&", () => {
  const src = `
    function probe(n: number): boolean {
      //@ requires n > 0
      if (n <= 0) throw new Error("bad");
      let ok = true;
      return ok;
    }
    export function readFirst(xs: number[] | undefined): number {
      let r = 0;
      if (xs!.length > 0 && xs !== undefined) r = 1;
      return r;
    }
    export function callFirst(xs: number[] | undefined): void {
      //@ requires xs === undefined
      probe(0) && xs !== undefined;
    }
  `;
  const res = verifyDafnyInline(src);
  assert.notEqual(res.status, 0, res.output);
  assert.match(res.output, /destructor 'value'/, res.output);
  assert.match(res.output, /precondition for this call/, res.output);
  const lean = compileInline(src, "lean");
  assert.match(lean, /method readFirst[^]*?\.get \(by grind\)/);
  assert.match(lean, /method callFirst[^]*?do\s+let \w+ ← probe 0/);
});

test("a discarded && checks reads before an array test in the prefix", () => {
  const src = `
    export function mixed(a: string | number[], xs: number[] | undefined, ys: number[] | undefined): void {
      //@ requires !Array.isArray(a)
      //@ requires ys !== undefined
      xs!.length > 0 && Array.isArray(a) && ys !== undefined;
    }
  `;
  const res = verifyDafnyInline(src);
  assert.notEqual(res.status, 0, res.output);
  assert.match(res.output, /destructor 'value'/, res.output);
  const lean = compileInline(src, "lean");
  assert.match(lean, /do\s+if [^\n]*\(xs\)\.get \(by grind\)/, lean);
});

test("a prefix before a presence check keeps the binder around the suffix and body", () => {
  const src = `
    function accept(n: number): boolean {
      //@ requires n >= 0
      let ok = true;
      return ok;
    }
    export function count(p: boolean, xs: number[] | undefined): number {
      //@ ensures \\result >= 0
      let r = 0;
      if (p && xs !== undefined && accept(xs.length)) r = xs.length;
      return r;
    }
  `;
  const res = verifyDafnyInline(src);
  assert.equal(res.status, 0, res.output);
  const lean = compileInline(src, "lean");
  assert.match(lean, /if p then\s+if \w+ : \(xs\)\.isSome/);
  assert.doesNotMatch(lean, /\.get \(by grind\)/);
});
