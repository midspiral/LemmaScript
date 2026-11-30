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

test("Lean carries checked-method monadic calls through local aliases and elaborates in Lean (#426)", () => {
  const lean = compileLean(`//@ verify
function read(xs: number[], i: number): number {
  return xs[i]!;
}
//@ verify
export function viaAlias(xs: number[], i: number): number {
  const f = read;
  return f(xs, i);
}
//@ verify
export function viaMultiAlias(xs: number[], i: number): number {
  const f = read;
  const g = f;
  return g(xs, i);
}
//@ verify
export function viaMutAlias(xs: number[], i: number): number {
  let f = read;
  f = read;
  return f(xs, i);
}
//@ verify
export function viaLambdaAlias(xs: number[], i: number): number {
  const f = (a: number[], k: number) => a[k]!;
  return f(xs, i);
}
//@ verify
export function viaAssignAlias(xs: number[], i: number): number {
  const f = read;
  let r = 0;
  r = f(xs, i);
  return r;
}
//@ verify
export function viaMapAlias(xs: number[], idxs: number[]): number[] {
  const f = read;
  return idxs.map(i => f(xs, i));
}
//@ verify
export function applyPureAlias(read: (n: number) => number, x: number): number {
  const f = read;
  return f(x);
}
//@ verify
export function mixedTernary(useRead: boolean, xs: number[], i: number): number {
  const f = useRead ? read : (_xs: number[], _i: number) => 7;
  return f(xs, i);
}
//@ verify
export function mixedTernaryPureFirst(useRead: boolean, xs: number[], i: number): number {
  const f = useRead ? (_xs: number[], _i: number) => 7 : read;
  return f(xs, i);
}
//@ verify
export function mixedMutPureThenChecked(useRead: boolean, xs: number[], i: number): number {
  let f = (_xs: number[], _i: number) => 7;
  if (useRead) {
    f = read;
  }
  return f(xs, i);
}
//@ verify
export function mixedMutCheckedThenPure(useRead: boolean, xs: number[], i: number): number {
  let f = read;
  if (!useRead) {
    f = (_xs: number[], _i: number) => 7;
  }
  return f(xs, i);
}
//@ verify
export function mixedTernaryCallback(useRead: boolean, cb: (xs: number[], i: number) => number, xs: number[], i: number): number {
  const f = useRead ? read : cb;
  return f(xs, i);
}
//@ verify
export function viaApplyToBeforeDecl(useRead: boolean, xs: number[], i: number): number {
  const f = useRead ? read : (_xs: number[], _i: number) => 7;
  return applyTo(f, xs, i);
}
//@ verify
export function applyTo(f: (xs: number[], i: number) => number, xs: number[], i: number): number {
  return f(xs, i);
}
//@ verify
export function applyToOuter(f: (xs: number[], i: number) => number, xs: number[], i: number): number {
  return applyTo(f, xs, i);
}
//@ verify
export function pickAndCall(
  useFirst: boolean,
  f: (xs: number[], i: number) => number,
  g: (xs: number[], i: number) => number,
  xs: number[],
  i: number,
): number {
  const h = useFirst ? f : g;
  return h(xs, i);
}
//@ verify
export function pureSeven(_xs: number[], _i: number): number {
  return 7;
}
//@ verify
export function viaApplyToMixed(useRead: boolean, xs: number[], i: number): number {
  const f = useRead ? read : (_xs: number[], _i: number) => 7;
  return applyTo(f, xs, i);
}
//@ verify
export function viaApplyToDirect(xs: number[], i: number): number {
  return applyTo(read, xs, i);
}
//@ verify
export function viaApplyToInlineLambda(xs: number[], i: number): number {
  return applyTo((a: number[], k: number) => a[k]!, xs, i);
}
//@ verify
export function viaApplyToMutMixed(useRead: boolean, xs: number[], i: number): number {
  let f = (_xs: number[], _i: number) => 7;
  if (useRead) {
    f = read;
  }
  return applyTo(f, xs, i);
}
//@ verify
export function viaApplyToOuter(useRead: boolean, xs: number[], i: number): number {
  const f = useRead ? read : (_xs: number[], _i: number) => 7;
  return applyToOuter(f, xs, i);
}
//@ verify
export function viaPickFirstChecked(useFirst: boolean, xs: number[], i: number): number {
  return pickAndCall(useFirst, read, (_xs: number[], _i: number) => 7, xs, i);
}
//@ verify
export function viaPickSecondChecked(useFirst: boolean, xs: number[], i: number): number {
  return pickAndCall(useFirst, (_xs: number[], _i: number) => 9, read, xs, i);
}
//@ verify
export function viaPickBothPure(useFirst: boolean, xs: number[], i: number): number {
  return pickAndCall(useFirst, (_xs: number[], _i: number) => 9, (_xs: number[], _i: number) => 7, xs, i);
}
//@ verify
export function viaApplyPureInChecked(xs: number[], i: number): number {
  const v = read(xs, i);
  return v + applyTo(pureSeven, xs, i);
}
type Reader = (xs: number[], i: number) => number;
//@ verify
export function applyReader(f: Reader, xs: number[], i: number): number {
  return f(xs, i);
}
//@ verify
export function viaApplyReaderAlias(useRead: boolean, xs: number[], i: number): number {
  const f: Reader = useRead ? read : (_xs: number[], _i: number) => 7;
  return applyReader(f, xs, i);
}
//@ verify
export function pickReader(useRead: boolean): (xs: number[], i: number) => number {
  return useRead ? read : (_xs: number[], _i: number) => 7;
}
//@ verify
export function viaPickReaderDirect(useRead: boolean, xs: number[], i: number): number {
  const f = pickReader(useRead);
  return f(xs, i);
}
//@ verify
export function viaPickReaderApply(useRead: boolean, xs: number[], i: number): number {
  return applyTo(pickReader(useRead), xs, i);
}
//@ verify
export function viaInlineMixedMap(useRead: boolean, xs: number[], idxs: number[]): number[] {
  return idxs.map(useRead ? (k: number) => read(xs, k) : (_k: number) => 7);
}`);
  const defOnly = lean.slice(lean.indexOf("set_option velvet.semantics.termination"));
  assert.match(defOnly, /method viaAlias[\s\S]*?let f := read\n\s+let (_t\d+) ← f xs i\n\s+return \1/, defOnly);
  assert.match(defOnly, /method viaMultiAlias[\s\S]*?let f := read\n\s+let g := f\n\s+let (_t\d+) ← g xs i\n\s+return \1/, defOnly);
  assert.match(defOnly, /method viaMutAlias[\s\S]*?let mut f : \(Array Int\) → Int → \(Option Int\) := read[\s\S]*?let (_t\d+) ← f xs i\n\s+return \1/, defOnly);
  assert.match(defOnly, /method viaLambdaAlias[\s\S]*?let (_t\d+) ← f xs i\n\s+return \1/, defOnly);
  assert.match(defOnly, /method viaAssignAlias[\s\S]*?r ← f xs i/, defOnly);
  assert.match(defOnly, /method viaMapAlias[\s\S]*?idxs\.mapM/, defOnly);
  // Shadowing pure callback aliased locally stays pure
  assert.match(defOnly, /method applyPureAlias[\s\S]*?return Pure\.applyPureAlias read x/, defOnly);
  // Mixed pure/checked local bindings lift pure alternatives with `pure`
  assert.match(defOnly, /method mixedTernary[\s\S]*?if useRead then read else \(fun _xs _i => pure 7\)[\s\S]*?let (_t\d+) ← f xs i/, defOnly);
  assert.match(defOnly, /method mixedTernaryPureFirst[\s\S]*?if useRead then \(fun _xs _i => pure 7\) else read[\s\S]*?let (_t\d+) ← f xs i/, defOnly);
  assert.match(defOnly, /method mixedMutPureThenChecked[\s\S]*?let mut f : \(Array Int\) → Int → \(Option Int\) := \(fun _xs _i => pure 7\)[\s\S]*?f := read[\s\S]*?let (_t\d+) ← f xs i/, defOnly);
  assert.match(defOnly, /method mixedMutCheckedThenPure[\s\S]*?let mut f : \(Array Int\) → Int → \(Option Int\) := read[\s\S]*?f := \(fun _xs _i => pure 7\)[\s\S]*?let (_t\d+) ← f xs i/, defOnly);
  assert.match(defOnly, /method mixedTernaryCallback[\s\S]*?pure \(cb _a0 _a1\)[\s\S]*?let (_t\d+) ← f xs i/, defOnly);
  // Helper boundary: original `applyTo` keeps its pure signature; monadic callers dispatch to `applyTo__m`
  assert.match(defOnly, /method applyTo \(f : \(Array Int\) → Int → Int\)/, defOnly);
  assert.match(defOnly, /method applyTo__m \(f : \(Array Int\) → Int → \(Option Int\)\)/, defOnly);
  assert.match(defOnly, /method viaApplyToMixed[\s\S]*?let (_t\d+) ← applyTo__m f xs i/, defOnly);
  assert.match(defOnly, /method viaApplyPureInChecked[\s\S]*?let (_t\d+) ← applyTo Pure\.pureSeven xs i/, defOnly);
  assert.match(defOnly, /method applyReader__m \(f : \(Array Int\) → Int → \(Option Int\)\)/, defOnly);
  assert.match(defOnly, /method pickReader \(useRead : Bool\) returns \(res : \(Array Int\) → Int → \(Option Int\)\)/, defOnly);
  assert.match(defOnly, /method viaInlineMixedMap[\s\S]*?idxs\.mapM/, defOnly);

  // Passing a monadic/checked function to an opaque higher-order callback parameter fails loudly instead of emitting ill-typed Lean.
  assert.throws(() => compileLean(`//@ verify
export function read(xs: number[], i: number): number {
  return xs[i]!;
}
//@ verify
export function runOpaque(
  ap: (f: (xs: number[], i: number) => number, xs: number[], i: number) => number,
  xs: number[],
  i: number,
): number {
  return ap(read, xs, i);
}`), /cannot pass a bounds-checked\/monadic function/);

  // Elaborate and execute the generated Velvet methods directly in Lean when installed.
  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const typesSection = lean.slice(lean.indexOf("import LemmaScript\n") + "import LemmaScript\n".length, lean.indexOf("set_option velvet.semantics.termination")).replace(/import «[^»]+»\n?/g, "");
    const methodsOnly = defOnly
      .replace(/^set_option velvet\.semantics\.termination.*\n+/m, "")
      .replace(/^method (\w+)(.*?) returns \(\w+ : ([^\n]+)\)\n  do/gm, "def $1$2 : Option ($3) := do");
    const checkSrc = `def assertGadget (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

${typesSection}

${methodsOnly}

example : viaAlias #[13] (-1) = none := by decide
example : viaAlias #[13] 0 = some 13 := by decide
example : viaMultiAlias #[13] (-1) = none := by decide
example : viaMultiAlias #[13] 0 = some 13 := by decide
example : viaMutAlias #[13] (-1) = none := by decide
example : viaMutAlias #[13] 0 = some 13 := by decide
example : viaLambdaAlias #[13] (-1) = none := by decide
example : viaLambdaAlias #[13] 0 = some 13 := by decide
example : viaAssignAlias #[13] (-1) = none := by decide
example : viaAssignAlias #[13] 0 = some 13 := by decide
example : viaMapAlias #[13] #[0] = some #[13] := by simp [viaMapAlias, _root_.read, assertGadget]
example : viaMapAlias #[13] #[-1] = none := by simp [viaMapAlias, _root_.read, assertGadget]
example : applyPureAlias (fun x => x + 1) 4 = some 5 := by decide
example : mixedTernary true #[13] (-1) = none := by decide
example : mixedTernary true #[13] 0 = some 13 := by decide
example : mixedTernary false #[13] (-1) = some 7 := by decide
example : mixedTernaryPureFirst false #[13] (-1) = none := by decide
example : mixedTernaryPureFirst true #[13] (-1) = some 7 := by decide
example : mixedMutPureThenChecked true #[13] (-1) = none := by decide
example : mixedMutPureThenChecked true #[13] 0 = some 13 := by decide
example : mixedMutPureThenChecked false #[13] (-1) = some 7 := by decide
example : mixedMutCheckedThenPure true #[13] (-1) = none := by decide
example : mixedMutCheckedThenPure false #[13] (-1) = some 7 := by decide
example : mixedTernaryCallback true (fun _ _ => 9) #[13] (-1) = none := by decide
example : mixedTernaryCallback false (fun _ _ => 9) #[13] (-1) = some 9 := by decide
example : applyTo (fun _ _ => 7) #[13] 0 = some 7 := by decide
example : viaApplyToBeforeDecl true #[13] (-1) = none := by decide
example : viaApplyToBeforeDecl true #[13] 0 = some 13 := by decide
example : viaApplyToBeforeDecl false #[13] (-1) = some 7 := by decide
example : viaApplyToMixed true #[13] (-1) = none := by decide
example : viaApplyToMixed true #[13] 0 = some 13 := by decide
example : viaApplyToMixed false #[13] (-1) = some 7 := by decide
example : viaApplyToDirect #[13] (-1) = none := by decide
example : viaApplyToDirect #[13] 0 = some 13 := by decide
example : viaApplyToInlineLambda #[13] (-1) = none := by decide
example : viaApplyToInlineLambda #[13] 0 = some 13 := by decide
example : viaApplyToMutMixed true #[13] (-1) = none := by decide
example : viaApplyToMutMixed true #[13] 0 = some 13 := by decide
example : viaApplyToMutMixed false #[13] (-1) = some 7 := by decide
example : viaApplyToOuter true #[13] (-1) = none := by decide
example : viaApplyToOuter true #[13] 0 = some 13 := by decide
example : viaApplyToOuter false #[13] (-1) = some 7 := by decide
example : viaPickFirstChecked true #[13] (-1) = none := by decide
example : viaPickFirstChecked true #[13] 0 = some 13 := by decide
example : viaPickFirstChecked false #[13] (-1) = some 7 := by decide
example : viaPickSecondChecked true #[13] (-1) = some 9 := by decide
example : viaPickSecondChecked false #[13] (-1) = none := by decide
example : viaPickSecondChecked false #[13] 0 = some 13 := by decide
example : viaPickBothPure true #[13] (-1) = some 9 := by decide
example : viaPickBothPure false #[13] (-1) = some 7 := by decide
example : viaApplyPureInChecked #[13] 0 = some 20 := by decide
example : viaApplyPureInChecked #[13] (-1) = none := by decide
example : applyReader (fun _ _ => 7) #[13] 0 = some 7 := by decide
example : viaApplyReaderAlias true #[13] (-1) = none := by decide
example : viaApplyReaderAlias true #[13] 0 = some 13 := by decide
example : viaApplyReaderAlias false #[13] (-1) = some 7 := by decide
example : viaPickReaderDirect true #[13] (-1) = none := by decide
example : viaPickReaderDirect true #[13] 0 = some 13 := by decide
example : viaPickReaderDirect false #[13] (-1) = some 7 := by decide
example : viaPickReaderApply true #[13] (-1) = none := by decide
example : viaPickReaderApply true #[13] 0 = some 13 := by decide
example : viaPickReaderApply false #[13] (-1) = some 7 := by decide
example : viaInlineMixedMap true #[13] #[0] = some #[13] := by simp [viaInlineMixedMap, _root_.read, assertGadget]
example : viaInlineMixedMap true #[13] #[-1] = none := by simp [viaInlineMixedMap, _root_.read, assertGadget]
example : viaInlineMixedMap false #[13] #[-1] = some #[7] := by simp [viaInlineMixedMap]
`;
    const dir = mkdtempSync(join(tmpdir(), "lsc-lean-alias-"));
    try {
      const p = join(dir, "AliasCheck.lean");
      writeFileSync(p, checkSrc);
      const res = spawnSync("lean", [p], { encoding: "utf8", timeout: 30_000 });
      assert.ifError(res.error);
      assert.equal(res.status, 0, `Lean elaboration failed:\n${checkSrc}\n${res.stdout}\n${res.stderr}`);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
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
