import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileLean(tsText: string): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/arr_idx.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(narrowModule(resolveModule(extractModule(sf))));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

test("Lean normalizes negative Int indices for array.with and array.includes and checks arr[i] / arr[i] = v (#426)", () => {
  const lean = compileLean(`//@ verify
export function negWith(arr: number[], i: number): number[] {
  return arr.with(i, 99);
}
//@ verify
export function negIncludes(arr: number[], fromIdx: number): boolean {
  return arr.includes(10, fromIdx);
}
//@ verify
export function negRead(arr: number[], i: number): number {
  return arr[i]!;
}
//@ verify
export function negWrite(arr: number[], i: number): number[] {
  let a = arr;
  a[i] = 99;
  return a;
}`);
  // Relative-index normalization on .with and .includes
  assert.match(lean, /let _idx : Int := if i < 0 then \(arr\.size : Int\) \+ i else i/, lean);
  assert.match(lean, /if fromIdx < 0 then max 0 \(\(arr\.size : Int\) \+ fromIdx\) else fromIdx/, lean);
  // Checked bounds assertions on signed Int arr[i] and arr[i] = v in Velvet methods
  assert.match(lean, /assertGadget \(0 ≤ i ∧ i < arr\.size\)\n\s+return arr\[i\.toNat\]!/, lean);
  assert.match(lean, /assertGadget \(0 ≤ i ∧ i < a\.size\)\n\s+a := a\.set! i\.toNat 99/, lean);
  assert.doesNotMatch(lean, /return Pure\.negRead/, lean);
  assert.doesNotMatch(lean, /return Pure\.negWrite/, lean);
});

test("Lean short-circuits && around signed Int array bounds assertions (#426)", () => {
  const lean = compileLean(`//@ verify
export function guardedRead(arr: number[], i: number): boolean {
  return i >= 0 && i < arr.length && arr[i] === 10;
}`);
  assert.match(lean, /let mut _branch0 : Bool := i ≥ 0 && i < arr\.size\n\s+if _branch0 then\n\s+assertGadget \(0 ≤ i ∧ i < arr\.size\)/, lean);
});

test("Lean propagates checked-method requirement through callers so Pure delegation cannot bypass bounds checks (#426)", () => {
  const lean = compileLean(`//@ verify
function read(xs: number[], i: number): number {
  return xs[i]!;
}
//@ verify
export function caller(xs: number[], i: number): number {
  return read(xs, i);
}
//@ verify
export function grandCaller(xs: number[], i: number): number {
  return caller(xs, i);
}
//@ verify
export function mapRead(xs: number[], idxs: number[]): number[] {
  return idxs.map(i => read(xs, i));
}`);
  const defOnly = lean.slice(lean.indexOf("set_option velvet.semantics.termination"));
  assert.match(defOnly, /method read[\s\S]*?assertGadget \(0 ≤ i ∧ i < xs\.size\)/, defOnly);
  assert.match(defOnly, /method caller[\s\S]*?let _t\d+ ← read xs i/, defOnly);
  assert.match(defOnly, /method grandCaller[\s\S]*?let _t\d+ ← caller xs i/, defOnly);
  assert.match(defOnly, /method mapRead[\s\S]*?idxs\.mapM/, defOnly);
  assert.doesNotMatch(defOnly, /Pure\./, defOnly);
});

test("Lean does not treat a shadowing callback parameter as a checked top-level function (#426)", () => {
  const lean = compileLean(`//@ verify
function read(xs: number[], i: number): number {
  return xs[i]!;
}
//@ verify
export function apply(read: (n: number) => number, x: number): number {
  return read(x);
}
//@ verify
export function applyWithArray(read: (n: number) => number, xs: number[]): number[] {
  return xs.map(read);
}
//@ verify
export function applyWithCheckedRead(read: (n: number) => number, xs: number[], i: number): number {
  const v = xs[i]!;
  return read(v);
}`);
  const defOnly = lean.slice(lean.indexOf("set_option velvet.semantics.termination"));
  // `apply` and `applyWithArray` shadow `read` — stay pure (no monadic `← read x` or `Pure.read`)
  assert.match(lean, /def apply \(read : Int → Int\) \(x : Int\) : Int :=\n  read x/, lean);
  assert.match(defOnly, /method apply \(read : Int → Int\) \(x : Int\) returns \(res : Int\)\n  do\n    return Pure\.apply read x/, defOnly);
  assert.match(defOnly, /method applyWithArray \(read : Int → Int\) \(xs : Array Int\) returns \(res : Array Int\)\n  do\n    return Pure\.applyWithArray read xs/, defOnly);
  assert.doesNotMatch(lean, /Pure\.read/, lean);
  // Inside a checked method whose body also calls the shadowing callback `read(v)`, `read v` stays pure!
  assert.match(defOnly, /method applyWithCheckedRead[\s\S]*?assertGadget \(0 ≤ i ∧ i < xs\.size\)[\s\S]*?return read v/, defOnly);
  assert.doesNotMatch(defOnly, /← read v/, defOnly);
});

test("Lean checks optional array indexing xs?.[i] on Nullish and Option arrays and checked calls in index (#426)", () => {
  const lean = compileLean(`//@ verify
function read(ys: number[], j: number): number {
  return ys[j]!;
}
//@ verify
export function optIdxNullish(xs: number[] | null | undefined, i: number): number | undefined {
  return xs?.[i];
}
//@ verify
export function optIdxOption(xs: number[] | undefined, i: number): number | undefined {
  return xs?.[i];
}
//@ verify
export function optIdxCheckedIndex(xs: number[] | null | undefined, ys: number[], j: number): number | undefined {
  return xs?.[read(ys, j)];
}
//@ verify
export function optIdxCaller(xs: number[] | null | undefined, i: number): number | undefined {
  return optIdxNullish(xs, i);
}`);
  const defOnly = lean.slice(lean.indexOf("set_option velvet.semantics.termination"));
  // Nullish optional indexing checks bounds inside the .isValue branch
  assert.match(defOnly, /method optIdxNullish[\s\S]*?if h_xs : \(xs\)\.isValue = true then\n\s+let (_oc\d+_val) := \(xs\)\.get h_xs\n\s+assertGadget \(0 ≤ i ∧ i < \1\.size\)\n\s+_branch\d+ := Option\.some \1\[i\.toNat\]!/, defOnly);
  // Option optional indexing checks bounds inside the .isSome branch
  assert.match(defOnly, /method optIdxOption[\s\S]*?if h_xs : \(xs\)\.isSome = true then\n\s+let (_oc\d+_val) := \(xs\)\.get h_xs\n\s+assertGadget \(0 ≤ i ∧ i < \1\.size\)\n\s+_branch\d+ := Option\.some \1\[i\.toNat\]!/, defOnly);
  // Checked call inside optChain index expression is lifted inside the .isValue branch
  assert.match(defOnly, /method optIdxCheckedIndex[\s\S]*?if h_xs : \(xs\)\.isValue = true then[\s\S]*?let (_t\d+) ← read ys j\n\s+assertGadget \(0 ≤ \1 ∧ \1 < _oc\d+_val\.size\)/, defOnly);
  // Caller delegates through checked Velvet method, never Pure
  assert.match(defOnly, /method optIdxCaller[\s\S]*?let _t\d+ ← optIdxNullish xs i/, defOnly);
  assert.doesNotMatch(defOnly, /Pure\./, defOnly);
});

test("Lean keeps Nat-indexed array reads and spec reads direct (#426)", () => {
  const lean = compileLean(`//@ verify
//@ requires 0 <= i && i < arr.length
//@ ensures \\result === arr[i]
export function readNat(arr: number[], i: number): number {
  //@ type i nat
  return arr[i]!;
}`);
  assert.match(lean, /arr\[i\]!/, lean);
  assert.doesNotMatch(lean, /assertGadget/, lean);
});
