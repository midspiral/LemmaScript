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
  assert.match(leanFloor, /Int\.fdiv a \(\(0 : Int\) - \(b : Int\)\)/, leanFloor);
});

test("Lean preserves signed subtraction and unary negation via Int operand casts (#429)", () => {
  const src = `//@ verify
//@ ensures \\result === false
export function isEmptyViaSub(arr: number[]): boolean {
  return arr.length - 1 < 0;
}
//@ verify
//@ ensures \\result === false
export function strLenSub(s: string): boolean {
  return s.length - 3 < 0;
}
//@ verify
//@ ensures \\result === false
export function arrLit(): boolean {
  const xs = [1];
  return xs[0] - 3 < 0;
}
//@ verify
export function asrt(s: string): boolean {
  const n = s.length;
  //@ assert n - 3 >= 0
  return true;
}
//@ verify
export function negLen(arr: number[]): boolean {
  return -arr.length < 0;
}
//@ verify
export function negSub(a: number, b: number): number {
  return -(a - b);
}
//@ verify
export function chainedSub(a: number, b: number, c: number): number {
  //@ type a nat
  //@ type b nat
  //@ type c nat
  return a - b - c;
}`;
  const lean = compile(src, "lean");
  assert.match(lean, /\(arr\.size : Int\) - \(1 : Int\) < 0/, lean);
  assert.match(lean, /\(s\.length : Int\) - \(3 : Int\) < 0/, lean);
  assert.match(lean, /\(xs\[0\]! : Int\) - \(3 : Int\) < 0/, lean);
  assert.match(lean, /assertGadget \(\(n : Int\) - \(3 : Int\) ≥ 0\)/, lean);
  assert.match(lean, /\(-\(arr\.size : Int\)\) < 0/, lean);
  // Unary negation of a subtraction keeps parentheses around the whole operand.
  assert.match(lean, /\(-\(\(a : Int\) - \(b : Int\)\)\)/, lean);
  // Chained subtraction avoids redundant double-casting on the inner `-`.
  assert.match(lean, /\(a : Int\) - \(b : Int\) - \(c : Int\)/, lean);
  assert.doesNotMatch(lean, /: Int\) : Int\)/, lean);
});

test("Lean enforces explicit nat annotations on immutable and mutable locals (#429)", () => {
  const pureSubRem = compile(`//@ verify
export function subRem(): number {
  //@ ensures \\result === 2
  //@ type n nat
  const n = 0 - 1;
  return n % 3;
}`, "lean");
  assert.match(pureSubRem, /let n : Nat := \(0 : Int\) - \(1 : Int\)/, pureSubRem);

  const impureSubRem = compile(`//@ verify
export function subRemImpure(): number {
  //@ type n nat
  const n = 0 - 1;
  let k = 0;
  while (k < 1) {
    //@ invariant 0 <= k && k <= 1
    //@ decreases 1 - k
    k = k + 1;
  }
  return n % 3;
}`, "lean");
  assert.match(impureSubRem, /let n : Nat := \(0 : Int\) - \(1 : Int\)/, impureSubRem);
  assert.match(impureSubRem, /decreasing _root_\.Int\.toNat \(\(1 : Int\) - \(k : Int\)\)/, impureSubRem);

  const aliasSubRem = compile(`//@ type nat
type Count = number;
type CountAlias = Count;

//@ verify
export function aliasSubRemPure(): number {
  //@ ensures \\result === 2
  const n: Count = 0 - 1;
  return n % 3;
}
//@ verify
export function aliasSubRemImpure(): number {
  const n: CountAlias = 0 - 1;
  let k = 0;
  while (k < 1) {
    //@ invariant 0 <= k && k <= 1
    //@ decreases 1 - k
    k = k + 1;
  }
  return n % 3;
}`, "lean");
  assert.match(aliasSubRem, /abbrev Count := Nat/, aliasSubRem);
  assert.match(aliasSubRem, /let n : Count := \(0 : Int\) - \(1 : Int\)/, aliasSubRem);
  assert.match(aliasSubRem, /let n : CountAlias := \(0 : Int\) - \(1 : Int\)/, aliasSubRem);

  const natLet = compile(`//@ verify
//@ ensures \\result === 0
export function natLet(): number {
  //@ type i nat
  let i = 0;
  i = i - 1;
  return i;
}
//@ verify
//@ ensures \\result === 0
export function natDec(): number {
  //@ type i nat
  let i = 0;
  i--;
  return i;
}`, "lean");
  assert.match(natLet, /let mut i : Nat := 0\n\s+i := \(i : Int\) - \(1 : Int\)/, natLet);
  assert.equal((natLet.match(/i := \(i : Int\) - \(1 : Int\)/g) ?? []).length, 2, natLet);
});

test("Lean wraps Int decreases/termination_by and index subtractions in .toNat, preserving .pop() (#429)", () => {
  const src = `//@ type nat
type Count = number;
//@ verify
export function recCount(arr: number[], i: number): boolean {
  //@ type i nat
  //@ decreases arr.length - i
  if (i >= arr.length) return true;
  return recCount(arr, i + 1);
}
//@ verify
export function recFloorLen(xs: number[]): number {
  //@ decreases Math.floor(xs.length)
  if (xs.length === 0) return 0;
  return recFloorLen(xs.slice(1));
}
//@ verify
export function loopIdx(arr: number[]): number {
  //@ type i nat
  let i = 1;
  let acc = 0;
  while (i < arr.length) {
    //@ invariant 1 <= i
    //@ decreases arr.length - i
    acc = acc + arr[i - 1];
    i = i + 1;
  }
  return acc;
}
//@ verify
export function loopAliasSub(hi: Count, lo: Count): number {
  let i: Count = lo;
  while (i < hi) {
    //@ decreases hi - i
    i = i + 1;
  }
  return i;
}
//@ verify
export function loopChainedAndNestedSub(n: Count, a: Count, b: Count): number {
  let i: Count = 0;
  while (i < n) {
    //@ decreases (n - 1) - i
    i = i + 1;
  }
  let j: Count = 0;
  while (j < a) {
    //@ decreases a - (b - j)
    j = j + 1;
  }
  return i + j;
}
//@ verify
export function withLast(arr: number[]): number[] {
  return arr.with(arr.length - 1, 0);
}
//@ verify
export function explicitToNat(hi: number, lo: number): number {
  let x = lo;
  while (x <= hi) {
    //@ decreases (hi - x + 1).toNat
    x = x + 1;
  }
  return x;
}
//@ verify
export function popLast(arr: number[]): number | undefined {
  const xs = arr;
  const last = xs.pop();
  return last;
}`;
  const lean = compile(src, "lean");
  // `nat - nat` measures keep native Nat subtraction (extensionally equal to Int.toNat).
  assert.match(lean, /termination_by arr\.size - i/, lean);
  assert.match(lean, /termination_by _root_\.Int\.toNat xs\.size/, lean);
  assert.match(lean, /decreasing arr\.size - i/, lean);
  assert.match(lean, /decreasing hi - i/, lean);
  // Left-nested `nat` subtraction simplifies cleanly; right-nested stays signed under Int.toNat.
  assert.match(lean, /decreasing n - 1 - i/, lean);
  assert.match(lean, /decreasing _root_\.Int\.toNat \(\(a : Int\) - \(\(b : Int\) - \(j : Int\)\)\)/, lean);
  assert.match(lean, /arr\[\(\(i : Int\) - \(1 : Int\)\)\.toNat\]!/, lean);
  assert.match(lean, /arr\.set! \(\(arr\.size : Int\) - \(1 : Int\)\)\.toNat 0/, lean);
  assert.doesNotMatch(lean, /\.toNat\.toNat/, lean);
  // Compiler-generated .pop() keeps Nat `xs.size - 1` directly.
  assert.match(lean, /xs\[xs\.size - 1\]!/, lean);
});

test("Lean emits checked Int-to-Nat narrowing when signed subtraction flows into a Nat parameter (#429)", () => {
  const src = `//@ type nat
type Count = number;

//@ pure
export function countdown(n: number): number {
  //@ type n nat
  //@ decreases n
  return n === 0 ? 0 : countdown(n - 1) + 1;
}

//@ pure
export function aliasCountdown(n: Count): number {
  //@ decreases n
  if (n === 0) return 0;
  return aliasCountdown(n - 1) + 1;
}

//@ pure
export function guardedAnd(n: number): boolean {
  //@ type n nat
  return n > 0 && countdown(n - 1) >= 0;
}

export function methodCaller(n: number): number {
  //@ type n nat
  //@ requires n > 0
  //@ ensures n > 0 ==> countdown(n - 1) >= 0
  let r = 0;
  r = countdown(n - 1);
  return r;
}

export function methodLiftCaller(n: number): number {
  //@ type n nat
  //@ requires n > 0
  let acc = 0;
  acc = acc + countdown(n - 1);
  return acc;
}`;
  const lean = compile(src, "lean");
  // Pure recursive nat countdown uses dependent `if` + `_root_.LemmaScript.checkedToNat`.
  assert.match(lean, /if _h\d+ : n = 0 then\n\s+0\n\s+else\n\s+countdown \(_root_\.LemmaScript\.checkedToNat \(\(n : Int\) - \(1 : Int\)\)\) \+ 1/, lean);
  // Named `nat` alias parameter also gets checked narrowing.
  assert.match(lean, /aliasCountdown \(_root_\.LemmaScript\.checkedToNat \(\(n : Int\) - \(1 : Int\)\)\) \+ 1/, lean);
  // Short-circuit `&&` with checkedToNat on RHS emits a dependent `if` so `n > 0` is in scope.
  assert.match(lean, /if _h\d+ : n > 0 then \(decide \(countdown \(_root_\.LemmaScript\.checkedToNat \(\(n : Int\) - \(1 : Int\)\)\) ≥ 0\)\) else false/, lean);
  // Spec `==>` with checkedToNat in conclusion binds the premise dependently.
  assert.match(lean, /∀ \(_h\d+ : n > 0\), Pure\.countdown \(_root_\.LemmaScript\.checkedToNat \(\(n : Int\) - \(1 : Int\)\)\) ≥ 0/, lean);
  // Velvet method bodies emit `assertGadget (0 ≤ ...)` + `Int.toNat` at both direct assign and lifted calls.
  assert.equal((lean.match(/assertGadget \(0 ≤ \(n : Int\) - \(1 : Int\)\)/g) ?? []).length, 2, lean);
  assert.equal((lean.match(/countdown \(_root_\.Int\.toNat \(\(n : Int\) - \(1 : Int\)\)\)/g) ?? []).length, 2, lean);
});

test("Lean pins _root_.LemmaScript.checkedToNat, preserves assignment builtin lowering, and falls back on uncertain-type decreases (#429)", () => {
  const shadowSrc = `interface Fake { checkedToNat: (x: number) => number; }
//@ pure
export function keep(n: number): number {
  //@ type n nat
  return n;
}
//@ pure
export function shadowed(LemmaScript: { checkedToNat: number }, n: number): number {
  //@ type n nat
  return n === 0 ? LemmaScript.checkedToNat : keep(n - 1);
}`;
  const shadowLean = compile(shadowSrc, "lean");
  assert.match(shadowLean, /keep \(_root_\.LemmaScript\.checkedToNat \(\(n : Int\) - \(1 : Int\)\)\)/, shadowLean);

  const assignBuiltinSrc = `export function MaxOfSeq(xs: number[]): number {
  let y = 7;
  return y;
}
export function assignMaxSpread(xs: number[]): number {
  //@ requires xs.length > 0
  let v = 0;
  v = Math.max(...xs);
  return v;
}`;
  const assignLean = compile(assignBuiltinSrc, "lean");
  assert.match(assignLean, /v ← _root_\.LemmaScript\.maxOfArray xs/, assignLean);
  assert.doesNotMatch(assignLean, /v ← MaxOfSeq xs/, assignLean);

  const orMeasureSrc = `export function loopOrMeasure(x: number): number {
  //@ type i nat
  let i = 0;
  while (i < (x || 0)) {
    //@ decreases (x || 0) - i
    i = i + 1;
  }
  return i;
}
export function loopOrBare(x: number): number {
  let y = x;
  while (y > 0) {
    //@ decreases y || 0
    y = y - 1;
  }
  return y;
}`;
  const orLean = compile(orMeasureSrc, "lean");
  assert.match(orLean, /decreasing _root_\.Int\.toNat \(\(\(if x ≠ 0 then x else 0\) : Int\) - \(i : Int\)\)|decreasing _root_\.Int\.toNat \(\(if x ≠ 0 then x else 0 : Int\) - \(i : Int\)\)/, orLean);
  assert.match(orLean, /decreasing _root_\.Int\.toNat \(if y ≠ 0 then y else 0\)/, orLean);

  const shadowIntSrc = `interface FakeInt { toNat: number; }
export function isZero(n: number): boolean {
  //@ type n nat
  return n === 0;
}
export function shadowedInt(Int: FakeInt, x: number): boolean {
  //@ requires x > 0
  let r = false;
  r = isZero(x - 1);
  return r || Int.toNat === 0;
}`;
  const shadowIntLean = compile(shadowIntSrc, "lean");
  assert.match(shadowIntLean, /isZero \(_root_\.Int\.toNat \(\(x : _root_\.Int\) - \(1 : _root_\.Int\)\)\)/, shadowIntLean);

  const budgetSrc = `interface Budget { toNat: number; }
export function spendBudget(budget: Budget): number {
  //@ type i nat
  let i = 0;
  while (i < budget.toNat) {
    //@ decreases budget.toNat - i
    i = i + 1;
  }
  return i;
}`;
  const budgetLean = compile(budgetSrc, "lean");
  assert.match(budgetLean, /decreasing _root_\.Int\.toNat \(\(budget\.toNat : Int\) - \(i : Int\)\)/, budgetLean);
});
