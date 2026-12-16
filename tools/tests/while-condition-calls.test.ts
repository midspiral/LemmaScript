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
import { transformModuleLean, transformModuleDafny } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

function parseTyped(tsText: string, fileName: string) {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  return narrowModule(resolveModule(extractModule(sf)));
}

function compileLean(tsText: string, fileName: string): string {
  const typed = parseTyped(tsText, fileName);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(typed);
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function compileDafny(tsText: string, fileName: string): string {
  const typed = parseTyped(tsText, fileName);
  let { typesFile, defFile } = transformModuleDafny(typed);
  if (typesFile) typesFile = peepholeModule(typesFile, "dafny");
  defFile = peepholeModule(defFile, "dafny");
  const merged = { ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] };
  return emitDafnyFile(merged, fileName);
}

test("pure without requires in while condition emits Pure.<fn> directly on Lean (#465)", () => {
  const src = `
//@ pure
export function small(k: number): boolean {
  return k < 3;
}

export function count(): number {
  let k = 0;
  while (small(k)) {
    //@ invariant k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "wloop.ts");
  assert.match(lean, /while Pure\.small k\n/, lean);
  assert.doesNotMatch(lean, /while true/, lean);
  assert.doesNotMatch(lean, /while small k/, lean);

  const dafny = compileDafny(src, "wloop.ts");
  assert.match(dafny, /while small\(k\)/, dafny);
});

test("pure without requires inside && while condition emits Pure.<fn> inline (#465)", () => {
  const src = `
//@ pure
export function isA(ch: string): boolean {
  return ch === "a";
}

export function scan(s: string): number {
  let e = 0;
  while (e < s.length && isA(s.slice(e, e + 1))) {
    //@ invariant 0 <= e && e <= s.length
    //@ decreases s.length - e
    e = e + 1;
  }
  return e;
}
`;
  const lean = compileLean(src, "wloop_and.ts");
  assert.match(lean, /while e < s\.length && Pure\.isA \(JSString\.slice s e \(e \+ 1\)\)/, lean);
  assert.doesNotMatch(lean, /while true/, lean);
});

test("pure with requires in while condition lifts via method on Lean to preserve precondition check", () => {
  const src = `
//@ pure
export function isSmallNonNeg(k: number): boolean {
  //@ requires k >= 0
  //@ ensures \\result === (k < 3)
  return k < 3;
}

export function count(): number {
  //@ ensures \\result === 3
  let k = 0;
  while (isSmallNonNeg(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "wloop_pure_req.ts");
  assert.match(lean, /while true\n/, lean);
  assert.match(lean, /let _t0 ← isSmallNonNeg k\n\s+if !\(_t0\) then\n\s+break/, lean);
  assert.doesNotMatch(lean, /while Pure\.isSmallNonNeg/, lean);

  // Dafny checks function requires directly in while conditions.
  const dafny = compileDafny(src, "wloop_pure_req.ts");
  assert.match(dafny, /while isSmallNonNeg\(k\)/, dafny);
  assert.doesNotMatch(dafny, /while true/, dafny);
});

test("pure with requires in && while condition preserves short-circuiting on Lean", () => {
  const src = `
//@ pure
export function isCharA(ch: string): boolean {
  //@ requires ch.length === 1
  //@ ensures \\result === (ch === "a")
  return ch === "a";
}

export function scan(s: string): number {
  let e = 0;
  while (e < s.length && isCharA(s.slice(e, e + 1))) {
    //@ invariant 0 <= e && e <= s.length
    //@ decreases s.length - e
    //@ done_with true
    e = e + 1;
  }
  return e;
}
`;
  const lean = compileLean(src, "wloop_pure_req_and.ts");
  assert.match(lean, /while true\n/, lean);
  assert.match(
    lean,
    /let mut _branch0 : Bool := e < s\.length\n\s+if _branch0 then\n\s+let _t0 ← isCharA \(JSString\.slice s e \(e \+ 1\)\)\n\s+_branch0 := _t0\n\s+if !\(_branch0\) then\n\s+break/,
    lean,
  );
});

test("non-pure method in while condition lifts via while true + break on Lean and Dafny", () => {
  const src = `
export function stepNeeded(k: number): boolean {
  //@ requires k >= 0
  //@ ensures \\result === (k < 3)
  let remaining = 3 - k;
  if (remaining < 0) {
    remaining = 0;
  }
  return remaining > 0;
}

export function count(): number {
  //@ ensures \\result === 3
  let k = 0;
  while (stepNeeded(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "wloop_impure.ts");
  assert.match(lean, /while true\n/, lean);
  assert.match(lean, /let _t0 ← stepNeeded k\n\s+if !\(_t0\) then\n\s+break/, lean);

  const dafny = compileDafny(src, "wloop_impure.ts");
  assert.match(dafny, /while true\n/, dafny);
  assert.match(dafny, /var i_t0 := stepNeeded\(k\);\n\s+if !\(i_t0\) \{\n\s+break;\n\s+\}/, dafny);
});

test("lifted while condition without //@ done_with is rejected clearly on Lean", () => {
  const srcPureReq = `
//@ pure
export function isSmallNonNeg(k: number): boolean {
  //@ requires k >= 0
  return k < 3;
}

export function count(): number {
  let k = 0;
  while (isSmallNonNeg(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(
    () => compileLean(srcPureReq, "wloop_missing_done_with.ts"),
    /needs \/\/@ done_with on the Lean backend.*lifted call in a while condition/,
  );
});

test("pure function whose Pure mirror was stripped (Math.max spread) lifts instead of emitting broken Pure.<fn>", () => {
  const src = `
export function hasPositiveMax(xs: number[]): boolean {
  return Math.max(...xs) > 0;
}

export function count(xs: number[]): number {
  //@ requires xs.length > 0
  let k = 0;
  while (k < 3 && hasPositiveMax(xs)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with true
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "wloop_max_spread.ts");
  assert.match(lean, /let _t\d+ ← hasPositiveMax xs/, lean);
  assert.doesNotMatch(lean, /Pure\.hasPositiveMax/, lean);
});

test("while condition supports negated lifted calls and calls inside field/index/argument subexpressions", () => {
  const src = `
//@ pure
export function small(k: number): boolean {
  return k < 3;
}

//@ pure
export function makeTag(k: number): string {
  return k < 3 ? "a" : "";
}

export function isDone(k: number): boolean {
  let d = k >= 3;
  if (d) {
    d = true;
  }
  return d;
}

export function nextVal(k: number): number {
  let v = k;
  v = v + 0;
  return v;
}

export function loopNegated(): number {
  let k = 0;
  while (!isDone(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with true
    k = k + 1;
  }
  return k;
}

export function loopPureField(): number {
  let k = 0;
  while (makeTag(k).length > 0) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

export function loopPureWithImpureArg(): number {
  let k = 0;
  while (small(nextVal(k))) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with true
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "wloop_subexprs.ts");
  // `!isDone(k)` negates cleanly to `if _t0 then break` (no double negation)
  assert.match(lean, /let _t0 ← isDone k\n\s+if _t0 then\n\s+break/, lean);
  // Pure call inside `.length` receiver emits `Pure.makeTag k` inline without `while true`
  assert.match(lean, /while \(Pure\.makeTag k\)\.length > 0\n/, lean);
  // Pure outer call with impure argument lifts the argument and calls `Pure.small _t1`
  assert.match(lean, /let _t1 ← nextVal k\n\s+if !\(Pure\.small _t1\) then\n\s+break/, lean);
});

test("Lean lifts method calls inside field/index receivers in imperative statements too", () => {
  const src = `
//@ pure
export function makeTag(k: number): string {
  return k < 3 ? "a" : "";
}

//@ pure
export function nextIdx(k: number): number {
  return k;
}

export function readInMethod(xs: number[], k: number): number {
  //@ requires 0 <= k && k < xs.length
  let len = makeTag(k).length;
  if (len > 0) {
    return xs[nextIdx(k)]!;
  }
  return 0;
}
`;
  const lean = compileLean(src, "lean_field_index_lift.ts");
  assert.match(lean, /let _t0 ← makeTag k\n\s+let mut len : Int := _t0\.length/, lean);
  assert.match(lean, /let _t1 ← nextIdx k\n\s+return xs\[_t1\.toNat\]!/, lean);

  // Dafny keeps pure function calls inline in field/index expressions.
  const dafny = compileDafny(src, "lean_field_index_lift.ts");
  assert.match(dafny, /var len := \|makeTag\(k\)\|;/, dafny);
  assert.match(dafny, /return xs\[nextIdx\(k\)\];/, dafny);
});

test("shadowed callback parameter (including via function alias) calls parameter, not Pure.<fn>", () => {
  const src = `
type Predicate = (k: number) => boolean;
type ChainedPredicate = Predicate;
type Thunk = () => boolean;

//@ pure
export function small(k: number): boolean {
  return k < 3;
}

//@ pure
export function flag(): boolean {
  return true;
}

export function countUnshadowed(): number {
  let k = 0;
  while (small(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

export function countShadowed(small: Predicate): number {
  let k = 0;
  while (small(k)) {
    //@ invariant 0 <= k
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

export function countChainedShadowed(small: ChainedPredicate): number {
  let k = 0;
  while (small(k)) {
    //@ invariant 0 <= k
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

export function countShadowedThunk(flag: Thunk): number {
  let k = 0;
  while (flag()) {
    //@ invariant 0 <= k
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "wloop_shadowed_callback.ts");
  // Unshadowed top-level call still emits Pure.small k
  assert.match(lean, /method countUnshadowed[\s\S]*?while Pure\.small k\n/, lean);
  // Shadowed callback parameters emit `while small k` / `while flag ()`, never `Pure.` or `←`
  assert.match(lean, /method countShadowed \(small : Predicate\)[\s\S]*?while small k\n/, lean);
  assert.match(lean, /method countChainedShadowed \(small : ChainedPredicate\)[\s\S]*?while small k\n/, lean);
  assert.match(lean, /method countShadowedThunk \(flag : Thunk\)[\s\S]*?while flag \(\)\n/, lean);
  assert.doesNotMatch(lean, /method countShadowed[\s\S]*?Pure\.small/, lean);
  assert.doesNotMatch(lean, /method countShadowed[\s\S]*?← small/, lean);
  assert.doesNotMatch(lean, /method countShadowedThunk[\s\S]*?Pure\.flag/, lean);
});

test("short-circuiting || and ?? keep lifted fallback calls inside the fallback branch", () => {
  const src = `
export function fallbackStr(s: string): string {
  //@ requires s.length === 0
  //@ ensures \\result === "x"
  let out = s;
  out = "x";
  return out;
}

export function fallbackNullish(x: string | null | undefined): string {
  //@ requires x === null || x === undefined
  //@ ensures \\result === "x"
  let out = "x";
  out = "x";
  return out;
}

export function fallbackNum(n: number): number {
  //@ requires n === 0
  //@ ensures \\result === 1
  let out = n;
  out = 1;
  return out;
}

export function checkStr(s: string): boolean {
  return (s || fallbackStr(s)) === "x";
}

export function checkNullish(x: string | null | undefined): boolean {
  return (x ?? fallbackNullish(x)) === "x";
}

export function checkNum(n: number): boolean {
  return (n || fallbackNum(n)) > 0;
}
`;
  const lean = compileLean(src, "short_circuit_fallbacks.ts");
  assert.match(
    lean,
    /if s\.length > 0 then\n\s+_branch\d+ := s\n\s+else\n\s+let _t\d+ ← fallbackStr s\n\s+_branch\d+ := _t\d+/,
    lean,
  );
  assert.match(
    lean,
    /if _h\d+ : \(\(x\)\.isValue\) = true then\n\s+let _oc\d+_val := \(\(x\)\.get \(by grind\)\)\n\s+_branch\d+ := _oc\d+_val\n\s+else\n\s+let _t\d+ ← fallbackNullish x\n\s+_branch\d+ := _t\d+/,
    lean,
  );
  assert.match(
    lean,
    /if n ≠ 0 then\n\s+_branch\d+ := n\n\s+else\n\s+let _t\d+ ← fallbackNum n\n\s+_branch\d+ := _t\d+/,
    lean,
  );
});

test("index expressions evaluate receiver before index when lifting calls", () => {
  const src = `
export function make(k: number): number[] {
  let arr = [k, k + 1];
  arr = [k, k + 1];
  return arr;
}

export function ix(k: number): number {
  let i = 0;
  if (k > 0) {
    i = 1;
  }
  return i;
}

export function readElem(k: number): number {
  return make(k)[ix(k)]!;
}
`;
  const lean = compileLean(src, "index_eval_order.ts");
  assert.match(lean, /let _t0 ← make k\n\s+let _t1 ← ix k\n\s+return _t0\[_t1\.toNat\]!/, lean);
});

test("Dafny lifts while-condition helpers emitted as methods (assert helper and method under .length)", () => {
  const src = `
export function keep(k: number): boolean {
  //@ requires k >= 0
  //@ ensures \\result === (k < 3)
  //@ assert k >= 0
  return k < 3;
}

export function letters(k: number): string {
  //@ requires k >= 0
  //@ ensures (\\result.length > 0) === (k < 3)
  let s = "";
  if (k < 3) {
    s = "a";
  }
  return s;
}

export function countKeep(): number {
  let k = 0;
  while (keep(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}

export function countLetters(): number {
  let k = 0;
  while (letters(k).length > 0) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}
`;
  const dafny = compileDafny(src, "dafny_while_methods.ts");
  assert.match(dafny, /method keep\(k: int\)/, dafny);
  assert.match(dafny, /method countKeep[\s\S]*?while true[\s\S]*?var i_t\d+ := keep\(k\);\n\s+if !\(i_t\d+\) \{\n\s+break;/, dafny);
  assert.doesNotMatch(dafny, /while keep\(k\)/, dafny);
  assert.match(dafny, /method countLetters[\s\S]*?while true[\s\S]*?var i_t\d+ := letters\(k\);\n\s+if !\(\(\|i_t\d+\| > 0\)\) \{\n\s+break;/, dafny);
  assert.doesNotMatch(dafny, /while \(\|letters\(k\)\| > 0\)/, dafny);
});

function verifyDafnyText(dfyText: string, fileName: string): void {
  const dir = mkdtempSync(join(tmpdir(), "lsc-while-cond-"));
  try {
    const file = join(dir, fileName);
    writeFileSync(file, dfyText);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit", "20", file], {
      encoding: "utf8",
      timeout: 60_000,
    });
    assert.ifError(res.error);
    assert.equal(res.status, 0, res.stdout + res.stderr);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("numeric || with signed int left and nat fallback widens branch temp to int and verifies in Dafny", () => {
  const src = `
export function fallbackNat(): number {
  //@ type \\result nat
  //@ ensures \\result === 1
  let r = 0;
  r = 1;
  return r;
}

export function pickIntOrNat(n: number): number {
  //@ ensures n !== 0 ==> \\result === n
  //@ ensures n === 0 ==> \\result === 1
  return n || fallbackNat();
}
`;
  const dafny = compileDafny(src, "numeric_or_widening.ts");
  assert.match(dafny, /var i_branch0: int := \*;/, dafny);
  assert.doesNotMatch(dafny, /var i_branch0: nat := \*;/, dafny);
  verifyDafnyText(dafny, "numeric_or_widening.dfy");
});

test("pure Number(n) conversion on bigint stays inline in while condition and preserves Dafny termination", () => {
  const src = `
export function countToBig(n: bigint): number {
  //@ requires n >= 0n
  //@ ensures \\result === Number(n)
  let i = 0;
  while (i < Number(n)) {
    //@ invariant 0 <= i && i <= Number(n)
    i = i + 1;
  }
  return i;
}
`;
  const dafny = compileDafny(src, "while_number_conv.ts");
  assert.match(dafny, /while \(i < n\)/, dafny);
  assert.doesNotMatch(dafny, /while true/, dafny);
  verifyDafnyText(dafny, "while_number_conv.dfy");

  const lean = compileLean(src, "while_number_conv.ts");
  assert.match(lean, /while i < n\n/, lean);
  assert.doesNotMatch(lean, /while true/, lean);
});

test("generic ?? with lifted fallback avoids (default : T) on Lean", () => {
  const src = `
export function fallbackGeneric<T>(y: T): T {
  //@ ensures \\result === y
  let out = y;
  out = y;
  return out;
}

export function pickGeneric<T>(x: T | null | undefined, y: T): T {
  return x ?? fallbackGeneric(y);
}
`;
  const lean = compileLean(src, "generic_nullish_fallback.ts");
  assert.doesNotMatch(lean, /\(default : T\)/, lean);
  assert.match(
    lean,
    /let _branch0 ←\n\s+if _h0 : \(\(x\)\.isValue\) = true then\n\s+let _oc0_val := \(\(x\)\.get \(by grind\)\)\n\s+pure _oc0_val\n\s+else\n\s+let _t\d+ ← fallbackGeneric y\n\s+pure _t\d+/,
    lean,
  );
});

test("narrowed Array.isArray ternary in while condition lifts call only inside the ArrayBranch arm", () => {
  const src = `
export function takeChecked(n: number): boolean {
  //@ requires n >= 0
  //@ ensures \\result === (n < 3)
  let r = 3 - n;
  if (r < 0) {
    r = 0;
  }
  return r > 0;
}

export function loopArrayOrString(x: number[] | string, start: number): number {
  //@ requires Array.isArray(x) ==> start >= 0 && start <= 3
  //@ ensures !Array.isArray(x) ==> \\result === start
  let n = start;
  while (Array.isArray(x) ? takeChecked(n) : false) {
    //@ invariant Array.isArray(x) ==> n >= 0 && n <= 3
    //@ invariant !Array.isArray(x) ==> n === start
    //@ decreases 3 - n
    //@ done_with true
    n = n + 1;
  }
  return n;
}
`;
  const dafny = compileDafny(src, "while_narrowed_ternary.ts");
  assert.match(
    dafny,
    /match x \{\n\s+case ArrayBranch\([^)]+\) =>\n\s+var i_t0 := takeChecked\(n\);\n\s+i_branch0 := i_t0;\n\s+case _ =>\n\s+i_branch0 := false;\n\s+\}/,
    dafny,
  );
  verifyDafnyText(dafny, "while_narrowed_ternary.dfy");

  const lean = compileLean(src, "while_narrowed_ternary.ts");
  assert.match(
    lean,
    /if \(match x with \| \.ArrayBranch \.\. => true \| _ => false\) then\n\s+let _t0 ← takeChecked n\n\s+_branch0 := _t0\n\s+else\n\s+_branch0 := false/,
    lean,
  );
});
