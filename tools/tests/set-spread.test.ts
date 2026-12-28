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
import { checkModuleLiveAliases } from "../src/alias-check-pass.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileModule(tsText: string, fileName = "/set_spread.ts") {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  return narrowModule(resolveModule(extractModule(sf)));
}

function compileDafny(tsText: string, fileName = "set_spread.ts"): string {
  const { typesFile, defFile } = transformModuleDafny(compileModule(tsText, `/${fileName}`));
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(mod, fileName);
}

function compileLean(tsText: string, fileName = "set_spread.ts"): { types: string; def: string } {
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(compileModule(tsText, `/${fileName}`));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return {
    types: optTypes ? emitLeanFile(optTypes) : "",
    def: emitLeanFile(optDef),
  };
}

function verifyDafny(dfyText: string): { status: number | null; output: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-set-spread-dfy-"));
  try {
    const filePath = join(dir, "check.dfy");
    writeFileSync(filePath, dfyText);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit", "15", filePath], {
      encoding: "utf8",
      timeout: 60_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
const hasLean = !leanProbe.error && leanProbe.status === 0;

function checkStandaloneLean(typesText: string, checkCode: string): void {
  const dir = mkdtempSync(join(tmpdir(), "lsc-set-spread-lean-"));
  try {
    // Replace `import LemmaScript` with `import Std` to mirror checking the generated
    // pure definition in isolation (issue #455).
    const nsMatch = typesText.match(/^namespace (\S+)$/m);
    const wrappedCheck = nsMatch ? `namespace ${nsMatch[1]}\n${checkCode}\nend ${nsMatch[1]}` : checkCode;
    const standalone = typesText.replace(/^import LemmaScript$/m, "import Std") + "\n" + wrappedCheck + "\n";
    const filePath = join(dir, "check.lean");
    writeFileSync(filePath, standalone);
    const res = spawnSync("lean", [filePath], { encoding: "utf8", timeout: 60_000 });
    assert.ifError(res.error);
    assert.equal(res.status, 0, `Lean check failed:\n${standalone}\nOutput:\n${res.stdout}\n${res.stderr}`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("issue #455: [...new Set(xs)] generates insertion-order array deduplication on Dafny and Lean", () => {
  const src = `
export function distinct(xs: number[]): number[] {
  return [...new Set(xs)];
}
`;

  const dafny = compileDafny(src, "distinct.ts");
  assert.match(dafny, /function SeqDistinct<T\(==\)>\(s: seq<T>\): seq<T>/);
  assert.match(dafny, /function distinct\(xs: seq<int>\): seq<int>\s*\{\s*SeqDistinct\(xs\)\s*\}/);
  assert.doesNotMatch(dafny, /SetFromSeq/);

  const ok = verifyDafny(dafny + `
lemma CheckDistinctBasic()
  ensures distinct([2, 1, 2]) == [2, 1]
  ensures distinct([]) == []
{
  assert [2, 1, 2][..2] == [2, 1];
  assert [2, 1][..1] == [2];
  assert [2][..0] == [];
}

lemma CheckDistinctLonger()
  ensures distinct([3, 1, 2, 1, 3, 2]) == [3, 1, 2]
{
  assert [3, 1, 2, 1, 3, 2][..5] == [3, 1, 2, 1, 3];
  assert [3, 1, 2, 1, 3][..4] == [3, 1, 2, 1];
  assert [3, 1, 2, 1][..3] == [3, 1, 2];
  assert [3, 1, 2][..2] == [3, 1];
  assert [3, 1][..1] == [3];
  assert [3][..0] == [];
}

lemma CheckDistinctProperties(xs: seq<int>)
  ensures forall x :: x in distinct(xs) <==> x in xs
  ensures forall i, j :: 0 <= i < j < |distinct(xs)| ==> distinct(xs)[i] != distinct(xs)[j]
  ensures |distinct(xs)| <= |xs|
{
}
`);
  assert.equal(ok.status, 0, ok.output);

  // Wrong order must fail verification.
  const wrong = verifyDafny(dafny + `
lemma CheckWrongOrder()
  ensures distinct([2, 1, 2]) == [1, 2]
{
  assert [2, 1, 2][..2] == [2, 1];
  assert [2, 1][..1] == [2];
  assert [2][..0] == [];
}
`);
  assert.notEqual(wrong.status, 0, wrong.output);

  const lean = compileLean(src, "distinct.ts");
  assert.match(lean.types, /def distinct \(xs : Array Int\) : Array Int :=\s*xs\.toList\.eraseDups\.toArray/);
  assert.doesNotMatch(lean.types, /HashSet/);

  if (hasLean) {
    checkStandaloneLean(lean.types, `
example : Pure.distinct #[2, 1, 2] = #[2, 1] := by rfl
example : Pure.distinct #[3, 1, 2, 1, 3, 2] = #[3, 1, 2] := by rfl
example : Pure.distinct #[] = #[] := by rfl
`);
  }
});

test("Set spread works with literals, surrounding elements, nested sets, strings, optionals, and Math.max", () => {
  const shared = `
export function padded(xs: number[]): number[] {
  return [0, ...new Set(xs), 9];
}

export function fromLiteral(): number[] {
  return [...new Set([2, 1, 2])];
}

export function fromEmpty(): number[] {
  return [...new Set<number>()];
}

export function fromSpreadLiteral(xs: number[]): number[] {
  return [...new Set([2, ...xs, 2])];
}

export function nestedSet(xs: number[]): number[] {
  return [...new Set(new Set(xs))];
}

export function distinctStrings(xs: string[]): string[] {
  return [...new Set(xs)];
}

export function distinctNullable(xs: (number | null)[]): (number | null)[] {
  return [...new Set(xs)];
}

export function multiSetSpread(xs: number[], ys: number[]): number[] {
  return [...new Set(xs), ...new Set(ys)];
}

export function mixedMultiSpread(xs: number[], ys: number[]): number[] {
  return [0, ...xs, ...new Set(ys), 9];
}

export function unionDistinct(xs: number[], ys: number[]): number[] {
  return [...new Set([...xs, ...ys])];
}
`;
  const dafnySrc = `${shared}
export function maxDistinct(xs: number[]): number {
  //@ requires xs.length > 0
  return Math.max(...new Set(xs));
}

export function maxMultiDistinct(xs: number[], ys: number[]): number {
  //@ requires xs.length > 0 || ys.length > 0
  return Math.max(...new Set(xs), ...new Set(ys));
}
`;

  const dafny = compileDafny(dafnySrc, "variants.ts");
  const res = verifyDafny(dafny + `
lemma CheckPadded() ensures padded([2, 1, 2]) == [0, 2, 1, 9] {
  assert [2, 1, 2][..2] == [2, 1]; assert [2, 1][..1] == [2]; assert [2][..0] == [];
}
lemma CheckFromLiteral() ensures fromLiteral() == [2, 1] {
  assert [2, 1, 2][..2] == [2, 1]; assert [2, 1][..1] == [2]; assert [2][..0] == [];
}
lemma CheckFromEmpty() ensures fromEmpty() == [] {}
lemma CheckFromSpreadLiteral() ensures fromSpreadLiteral([1]) == [2, 1] {
  assert [2] + [1] + [2] == [2, 1, 2];
  assert [2, 1, 2][..2] == [2, 1]; assert [2, 1][..1] == [2]; assert [2][..0] == [];
}
lemma CheckNestedSet() ensures nestedSet([2, 1, 2]) == [2, 1] {
  assert [2, 1, 2][..2] == [2, 1]; assert [2, 1][..1] == [2]; assert [2][..0] == [];
}
lemma CheckDistinctStrings() ensures distinctStrings(["b", "a", "b"]) == ["b", "a"] {
  assert ["b", "a", "b"][..2] == ["b", "a"]; assert ["b", "a"][..1] == ["b"]; assert ["b"][..0] == [];
}
lemma CheckDistinctNullable() ensures distinctNullable([Some(2), None, Some(2)]) == [Some(2), None] {
  assert [Some(2), None, Some(2)][..2] == [Some(2), None]; assert [Some(2), None][..1] == [Some(2)]; assert [Some(2)][..0] == [];
}
lemma CheckMultiSetSpread() ensures multiSetSpread([2, 1, 2], [3, 2, 3]) == [2, 1, 3, 2] {
  assert [2, 1, 2][..2] == [2, 1]; assert [2, 1][..1] == [2]; assert [2][..0] == [];
  assert [3, 2, 3][..2] == [3, 2]; assert [3, 2][..1] == [3]; assert [3][..0] == [];
}
lemma CheckMixedMultiSpread() ensures mixedMultiSpread([4, 4], [2, 1, 2]) == [0, 4, 4, 2, 1, 9] {
  assert [2, 1, 2][..2] == [2, 1]; assert [2, 1][..1] == [2]; assert [2][..0] == [];
}
lemma CheckUnionDistinct() ensures unionDistinct([2, 1], [1, 3]) == [2, 1, 3] {
  assert [2, 1] + [1, 3] == [2, 1, 1, 3];
  assert [2, 1, 1, 3][..3] == [2, 1, 1]; assert [2, 1, 1][..2] == [2, 1]; assert [2, 1][..1] == [2]; assert [2][..0] == [];
}
`);
  assert.equal(res.status, 0, res.output);

  const lean = compileLean(shared, "variants_lean.ts");
  assert.match(lean.types, /#\[0\] \+\+ xs\.toList\.eraseDups\.toArray \+\+ #\[9\]/);
  assert.match(lean.types, /#\[2, 1, 2\]\.toList\.eraseDups\.toArray/);
  assert.match(lean.types, /def fromEmpty  : Array Int :=\s*#\[\]/);
  assert.match(lean.types, /\(#\[2\] \+\+ xs \+\+ #\[2\]\)\.toList\.eraseDups\.toArray/);
  assert.doesNotMatch(lean.types, /HashSet/);

  if (hasLean) {
    checkStandaloneLean(lean.types, `
example : Pure.padded #[2, 1, 2] = #[0, 2, 1, 9] := by rfl
example : Pure.fromLiteral = #[2, 1] := by rfl
example : Pure.fromEmpty = #[] := by rfl
example : Pure.fromSpreadLiteral #[1] = #[2, 1] := by rfl
example : Pure.nestedSet #[2, 1, 2] = #[2, 1] := by rfl
example : Pure.distinctStrings #["b", "a", "b"] = #["b", "a"] := by rfl
example : Pure.distinctNullable #[some 2, none, some 2] = #[some 2, none] := by rfl
example : Pure.multiSetSpread #[2, 1, 2] #[3, 2, 3] = #[2, 1, 3, 2] := by rfl
example : Pure.mixedMultiSpread #[4, 4] #[2, 1, 2] = #[0, 4, 4, 2, 1, 9] := by rfl
example : Pure.unionDistinct #[2, 1] #[1, 3] = #[2, 1, 3] := by rfl
`);
  }
});

test("array concatenation with spread keeps array type for downstream operations", () => {
  const src = `
export function distinctPlusOne(xs: number[], x: number): boolean {
  const ys = [x, ...new Set(xs)];
  return ys.includes(x);
}
`;
  const dafny = compileDafny(src, "concat_ty.ts");
  const res = verifyDafny(dafny);
  assert.equal(res.status, 0, res.output);
});

test("alias checker treats [...new Set(xs)] and multi-spreads as shallow clones", () => {
  const primitiveOk = compileModule(`
export function pushDistinct(xs: number[]): number {
  const ys = [...new Set(xs)];
  ys.push(99);
  return xs.length + ys.length;
}
`, "/alias_prim.ts");
  assert.deepEqual(checkModuleLiveAliases(primitiveOk), []);

  const multiSpreadPushOk = compileModule(`
type Box = { n: number };
export function pushMulti(xs: Box[], ys: Box[], extra: Box): number {
  const zs = [...xs, ...ys];
  zs.push(extra);
  return xs.length + ys.length + zs.length;
}
`, "/alias_multi_push.ts");
  assert.deepEqual(checkModuleLiveAliases(multiSpreadPushOk), []);

  for (const [label, init] of [
    ["multi array spread", "[...xs, ...ys]"],
    ["literal + array spread", "[extra, ...ys]"],
  ] as const) {
    const mod = compileModule(`
type Box = { n: number };
export function mutateMulti(xs: Box[], ys: Box[], extra: Box): number {
  const zs = ${init};
  const b = zs[0];
  b.n = 99;
  return ys[0].n;
}
`, `/alias_${label.replace(/\W+/g, "_")}.ts`);
    assert.ok(checkModuleLiveAliases(mod).length > 0, `mutating element through ${label} must be flagged`);
  }
});

test("rejects [...new Set(...)] on reference-valued or generic elements whose JS equality differs from structural equality", () => {
  for (const [label, src] of [
    ["nested array literal", `export function sample(): number { return [...new Set([[0], [0]])].length; }`],
    ["nested array param", `export function f(xs: number[][]): number[][] { return [...new Set(xs)]; }`],
    ["record array", `type Box = { n: number }; export function f(xs: Box[]): Box[] { return [...new Set(xs)]; }`],
    ["optional record array", `type Box = { n: number }; export function f(xs: (Box | null)[]): (Box | null)[] { return [...new Set(xs)]; }`],
    ["discriminated union array", `type S = { kind: "a"; n: number } | { kind: "b" }; export function f(xs: S[]): S[] { return [...new Set(xs)]; }`],
    ["unconstrained generic array", `export function f<T>(xs: T[]): T[] { return [...new Set(xs)]; }`],
    ["unknown array", `export function f(xs: unknown[]): unknown[] { return [...new Set(xs)]; }`],
  ] as const) {
    assert.throws(
      () => compileModule(src, `/ref_eq_${label.replace(/\W+/g, "_")}.ts`),
      /value-equality elements/,
      label,
    );
  }

  // String-union enums and primitive aliases use JS value equality and remain supported.
  const okSrc = `
type Mode = "a" | "b";
type UserId = string;
export function distinctModes(xs: Mode[]): Mode[] {
  return [...new Set(xs)];
}
export function distinctIds(xs: UserId[]): UserId[] {
  return [...new Set(xs)];
}
`;
  const dafny = compileDafny(okSrc, "value_eq_aliases.ts");
  const dafnyRes = verifyDafny(dafny);
  assert.equal(dafnyRes.status, 0, dafnyRes.output);
  const lean = compileLean(okSrc, "value_eq_aliases.ts");
  assert.match(lean.types, /xs\.toList\.eraseDups\.toArray/);
});

test("user-defined __spread, __setFromArray, and SeqDistinct functions are not mistaken for compiler ops", () => {
  const src = `
export function __spread(xs: number[]): number[] {
  return [];
}

export function __setFromArray(xs: number[]): number[] {
  return [];
}

export function SeqDistinct(xs: number[]): number[] {
  return [];
}

export function callUserSpread(): number {
  //@ ensures \\result === 0
  return __spread([1, 2]).length;
}

export function callUserSetFromArray(): number {
  //@ ensures \\result === 0
  return [...__setFromArray([1, 2])].length;
}

export function callUserSeqDistinct(): number {
  //@ ensures \\result === 0
  return SeqDistinct([1, 2]).length;
}
`;

  const dafny = compileDafny(src, "user_collision.ts");
  assert.doesNotMatch(dafny, /function SeqDistinct<T\(==\)>/);
  const res = verifyDafny(dafny);
  assert.equal(res.status, 0, res.output);

  const lean = compileLean(src, "user_collision.ts");
  assert.doesNotMatch(lean.types, /eraseDups/);
  assert.match(lean.types, /def callUserSeqDistinct[\s\S]*SeqDistinct #\[1, 2\]/);
  if (hasLean) {
    checkStandaloneLean(lean.types, `
example : Pure.callUserSpread = 0 := by rfl
example : Pure.callUserSetFromArray = 0 := by rfl
example : Pure.callUserSeqDistinct = 0 := by rfl
`);
  }
});

test("rejects Set spread that would conflate distinct JS values while keeping ordinary array spreads working", () => {
  for (const [label, src, pattern] of [
    [
      "null-optional + undefined-optional Set spread (inline)",
      `export function count(a: (number | null)[], b: (number | undefined)[]): number { return [...new Set([...a, ...b])].length; }`,
      /conflates null and undefined/,
    ],
    [
      "null-optional + undefined-optional Set spread (named local)",
      `export function count(a: (number | null)[], b: (number | undefined)[]): number { const xs = [...a, ...b]; return [...new Set(xs)].length; }`,
      /conflates null and undefined/,
    ],
    [
      "number[] + bigint[] Set spread (inline)",
      `export function count(a: number[], b: bigint[]): number { return [...new Set([...a, ...b])].length; }`,
      /conflates number and bigint/,
    ],
    [
      "number[] + bigint[] Set spread (named local)",
      `export function count(a: number[], b: bigint[]): number { const xs = [...a, ...b]; return [...new Set(xs)].length; }`,
      /conflates number and bigint/,
    ],
    [
      "optional number + optional bigint Set spread",
      `export function count(a: (number | null)[], b: (bigint | null)[]): number { return [...new Set([...a, ...b])].length; }`,
      /conflates number and bigint/,
    ],
    [
      "number-or-null + bare undefined literal Set spread",
      `export function count(a: (number | null)[]): number { return [...new Set([...a, undefined])].length; }`,
      /conflates null and undefined/,
    ],
    [
      "heterogeneous Set literal [1, 1n]",
      `export function count(): number { return [...new Set([1, 1n])].length; }`,
      /value-equality elements/,
    ],
    [
      "heterogeneous Set literal [1, 'a']",
      `export function count(): number { return [...new Set([1, "a"])].length; }`,
      /value-equality elements/,
    ],
  ] as const) {
    assert.throws(
      () => compileModule(src, `/mixed_${label.replace(/\W+/g, "_")}.ts`),
      pattern,
      label,
    );
  }

  // Ordinary array spreads (nested arrays with nat/int elements, primitive type aliases)
  // and Nullish<T> Set spread (preserving null !== undefined) all continue to verify.
  const okSrc = `
type TaskId = number;
export function appendRow(rows: number[][]): number[][] {
  //@ ensures \\result.length === rows.length + 1
  return [...rows, [0]];
}
export function appendTaskId(lane: TaskId[], id: TaskId): TaskId[] {
  //@ ensures \\result.length === lane.length + 1
  return [...lane, id];
}
export function distinctTaskIds(lane: TaskId[], id: number): number[] {
  return [...new Set([...lane, id])];
}
export function distinctNullish(xs: (number | null | undefined)[]): (number | null | undefined)[] {
  return [...new Set(xs)];
}
`;
  const dafny = compileDafny(okSrc, "ordinary_and_nullish.ts");
  const res = verifyDafny(dafny + `
lemma CheckNullishDistinct()
  ensures distinctNullish([Nullish.Null, Nullish.Undefined]) == [Nullish.Null, Nullish.Undefined]
{
  var xs: seq<Nullish<int>> := [Nullish.Null, Nullish.Undefined];
  assert xs[..1] == [Nullish.Null];
  assert xs[..1][..0] == [];
}
`);
  assert.equal(res.status, 0, res.output);

  // Widening (number | null)[] to a (number | null | undefined)[] local must keep
  // Nullish<T> on the local so Dafny rejects pushing undefined into Option<int> storage.
  const widenMismatch = verifyDafny(compileDafny(`
export function sample(a: (number | null)[]): boolean {
  //@ ensures \\result === true
  const xs: (number | null | undefined)[] = [...a];
  xs.push(undefined);
  return xs[xs.length - 1] === null;
}
`, "nullish_widen_mismatch.ts"));
  assert.notEqual(widenMismatch.status, 0, widenMismatch.output);
});

test("spreading an arbitrary Set variable, string, or Map fails closed instead of emitting ill-typed code", () => {
  for (const [label, src, pattern] of [
    [
      "Set parameter",
      `export function fromSet(s: Set<number>): number[] { return [...s]; }`,
      /Spreading a Set value into an array is not supported/,
    ],
    [
      "Set local variable",
      `export function viaVar(xs: number[]): number[] { const s = new Set(xs); return [...s]; }`,
      /Spreading a Set value into an array is not supported/,
    ],
    [
      "new Set(setParam)",
      `export function cloneSet(s: Set<number>): number[] { return [...new Set(s)]; }`,
      /Spreading a Set value into an array is not supported/,
    ],
    [
      "string spread",
      `export function chars(s: string): string[] { return [...s]; }`,
      /Array spread requires an array or new Set/,
    ],
    [
      "Map spread",
      `export function entries(m: Map<string, number>): [string, number][] { return [...m]; }`,
      /Array spread requires an array or new Set/,
    ],
  ] as const) {
    assert.throws(() => compileModule(src, `/${label.replace(/\W+/g, "_")}.ts`), pattern, label);
  }
});
