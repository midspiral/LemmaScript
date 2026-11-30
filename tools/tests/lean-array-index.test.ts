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
