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
import { autoHavocModule } from "../src/autohavoc.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile, DAFNY_HELPER_NAMES } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { functionOf } from "../src/runs-command.ts";

function makeProject(source: string) {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  const file = project.createSourceFile("/soundness.ts", source);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  return file;
}

function compileDafny(source: string): string {
  const file = makeProject(source);
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(file))));
  const { typesFile, defFile } = transformModuleDafny(typed);
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(mod, "soundness.ts");
}

function compileLean(source: string): { types: string | null; def: string } {
  const file = makeProject(source);
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(file))));
  const { typesFile, defFile } = transformModuleLean(typed);
  resetLeanModule();
  const types = typesFile ? emitLeanFile(peepholeModule(typesFile, "lean")) : null;
  const def = emitLeanFile(peepholeModule(defFile, "lean"));
  return { types, def };
}

function verifyDafny(text: string, symbol?: string): { status: number | null; output: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-builtin-soundness-"));
  try {
    const filePath = join(dir, "soundness.dfy");
    writeFileSync(filePath, text);
    const args = ["verify", "--verification-time-limit=15", "--unicode-char:true"];
    if (symbol) args.push(`--filter-symbol=${symbol}`);
    args.push(filePath);
    const result = spawnSync("dafny", args, { encoding: "utf8", timeout: 60_000 });
    assert.ifError(result.error);
    return { status: result.status, output: result.stdout + result.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("user functions named Number or BigInt are not erased to identity", () => {
  for (const fnName of ["Number", "BigInt"] as const) {
    const gen = compileDafny(String.raw`
//@ ensures \result === x
export function ${fnName}(x: number): number {
  return x + 1;
}

//@ ensures \result === x
export function callUser(x: number): number {
  return ${fnName}(x);
}
`);
    assert.match(gen, new RegExp(`lemma ${fnName}_ensures\\(x: int\\)\\n  ensures \\(${fnName}\\(x\\) == x\\)`));
    assert.match(gen, new RegExp(`function callUser\\(x: int\\): int\\n\\{\\n  ${fnName}\\(x\\)\\n\\}`));
    assert.doesNotMatch(gen, /ensures \(x == x\)/);
    const res = verifyDafny(gen, `${fnName}_ensures`);
    assert.notEqual(res.status, 0, res.output);
  }

  // Genuine global Number(BigInt(x)) still verifies as integer identity.
  const builtinGen = compileDafny(String.raw`
//@ ensures \result === x
export function roundTrip(x: number): number {
  const b = BigInt(x);
  return Number(b);
}
`);
  const builtinRes = verifyDafny(builtinGen);
  assert.equal(builtinRes.status, 0, builtinRes.output);
});

test("user-declared MaxOfSeq/MinOfSeq and Math.max/min spreads coexist cleanly in the same file", () => {
  for (const [fnName, mathMethod, leanHelper] of [
    ["MaxOfSeq", "max", "LemmaScript.maxOfArray"],
    ["MinOfSeq", "min", "LemmaScript.minOfArray"],
  ] as const) {
    const okSource = String.raw`
export function ${fnName}(xs: number[]): number {
  return 0;
}

//@ ensures \result === 0
export function callUser(): number {
  return ${fnName}([7]);
}

//@ ensures \result === 7
export function peak(): number {
  return Math.${mathMethod}(...[7]);
}
`;
    const okGen = compileDafny(okSource);
    // User declaration is freshened away from the preamble helper name, so
    // both functions coexist and verify with their distinct meanings.
    assert.match(okGen, new RegExp(`function ${fnName}\\(s: seq<int>\\): int`));
    assert.match(okGen, new RegExp(`function ${fnName}'\\(xs: seq<int>\\): int\\n\\{\\n  0\\n\\}`));
    assert.match(okGen, new RegExp(`function callUser\\(\\): int\\n\\{\\n  ${fnName}'\\(\\[7\\]\\)\\n\\}`));
    assert.match(okGen, new RegExp(`function peak\\(\\): int\\n\\{\\n  ${fnName}\\(\\[7\\]\\)\\n\\}`));
    const okRes = verifyDafny(okGen);
    assert.equal(okRes.status, 0, okRes.output);

    // False postcondition claiming Math.max/min(...[7]) == 0 must fail verification.
    const badGen = compileDafny(okSource.replace("ensures \\result === 7", "ensures \\result === 0"));
    const badRes = verifyDafny(badGen, "peak_ensures");
    assert.notEqual(badRes.status, 0, badRes.output);

    // lsc runs does not filter out the freshened user function name (#523).
    assert.ok(DAFNY_HELPER_NAMES.has(fnName));
    assert.equal(functionOf(`${fnName}'`), `${fnName}'`);

    // On Lean, callUser calls the user function while peak calls LemmaScript.maxOfArray/minOfArray.
    const lean = compileLean(okSource);
    assert.match(lean.types ?? "", new RegExp(`def ${fnName} `));
    assert.match(lean.types ?? "", new RegExp(`def callUser[\\s\\S]*?${fnName} #\\[7\\]`));
    assert.match(lean.def, new RegExp(`method peak[\\s\\S]*?${leanHelper.replace(".", "\\.")} #\\[\\(7 : Int\\)\\]`));
  }
});

test("local callbacks/params named like Dafny helpers cannot shadow generated helper calls (#522)", () => {
  const source = String.raw`
//@ ensures \result === 7
export function peak(MaxOfSeq: (xs: number[]) => number): number {
  const ignored = MaxOfSeq([7]);
  return Math.max(...[7]);
}

//@ ensures \result === 0
export function bogusPeak(MaxOfSeq: (xs: number[]) => number): number {
  const ignored = MaxOfSeq([7]);
  return Math.max(...[7]);
}
`;
  const gen = compileDafny(source);
  assert.match(gen, /function peak\(MaxOfSeq': \(seq<int>\) -> int\): int/);
  assert.match(gen, /MaxOfSeq\(\[7\]\)/);
  assert.equal(verifyDafny(gen, "peak_ensures").status, 0);
  assert.notEqual(verifyDafny(gen, "bogusPeak_ensures").status, 0);

  // Also check local shadowing of BitAnd and SeqDistinct.
  const moreSource = String.raw`
//@ ensures \result === 1
export function mask(BitAnd: (a: number, b: number) => number): number {
  const _ = BitAnd(3, 5);
  return 3 & 5;
}

//@ ensures \result.length === 1
export function uniq(SeqDistinct: (xs: number[]) => number[]): number[] {
  const _ = SeqDistinct([1, 1]);
  return [...new Set([1, 1])];
}
`;
  const moreGen = compileDafny(moreSource);
  assert.match(moreGen, /BitAnd'/);
  assert.match(moreGen, /SeqDistinct'/);
  const moreRes = verifyDafny(moreGen);
  assert.equal(moreRes.status, 0, moreRes.output);
});

test("unbound MaxOfSeq/MinOfSeq in real[] specs retains type-directed real helper selection", () => {
  for (const [fnName, mathMethod] of [
    ["MaxOfSeq", "max"],
    ["MinOfSeq", "min"],
  ] as const) {
    const gen = compileDafny(String.raw`
//@ type xs real[]
//@ type \result real
//@ requires xs.length > 0
//@ ensures \result === ${fnName}(xs)
export function peak(xs: number[]): number {
  return Math.${mathMethod}(...xs);
}
`);
    assert.match(gen, new RegExp(`function peak\\(xs: seq<real>\\): real\\n  requires \\(\\|xs\\| > 0\\)\\n\\{\\n  ${fnName}Real\\(xs\\)\\n\\}`));
    assert.match(gen, new RegExp(`lemma peak_ensures\\(xs: seq<real>\\)\\n  requires \\(\\|xs\\| > 0\\)\\n  ensures \\(peak\\(xs\\) == ${fnName}Real\\(xs\\)\\)`));
    const res = verifyDafny(gen);
    assert.equal(res.status, 0, res.output);
  }
});

test("user functions named perm, SetLiteral, Some, SetFromSeq, JSRem are not intercepted as built-ins", () => {
  // User function named `perm`: callable in code and in specs (does not become Perm).
  const permGen = compileDafny(String.raw`
export function perm(a: number[], b: number[]): boolean {
  return false;
}

//@ ensures perm(xs, xs)
export function callPerm(xs: number[]): boolean {
  return perm(xs, xs);
}
`);
  assert.match(permGen, /function perm\(a: seq<int>, b: seq<int>\): bool/);
  assert.match(permGen, /lemma callPerm_ensures\(xs: seq<int>\)\n  ensures perm\(xs, xs\)/);
  assert.doesNotMatch(permGen, /predicate Perm/);
  assert.notEqual(verifyDafny(permGen, "callPerm_ensures").status, 0);

  // User function named `SetLiteral`: does not collapse into a set literal `{x}`.
  const setLitGen = compileDafny(String.raw`
//@ ensures \result === x
export function SetLiteral(x: number): number {
  return x + 1;
}
`);
  assert.match(setLitGen, /lemma SetLiteral_ensures\(x: int\)\n  ensures \(SetLiteral\(x\) == x\)/);
  assert.notEqual(verifyDafny(setLitGen, "SetLiteral_ensures").status, 0);

  // User function named `Some` coexisting with Option<T> (and SeqFind, whose
  // preamble uses bare `Some`/`None`): user `Some` is freshened to `Some'`,
  // while `Option.Some` keeps its preamble meaning.
  const someGen = compileDafny(String.raw`
//@ ensures \result === x + 1
export function Some(x: number): number {
  return x + 1;
}

//@ ensures \result === x
export function bogusCall(x: number): number {
  return Some(x);
}

export function wrapOpt(x: number): number | undefined {
  return x > 0 ? Some(x) : undefined;
}

export function findPos(xs: number[]): number | undefined {
  return xs.find(v => v > 0);
}
`);
  assert.match(someGen, /function Some'\(x: int\): int/);
  assert.match(someGen, /Some\(Some'\(x\)\)/);
  assert.equal(verifyDafny(someGen, "Some_ensures").status, 0);
  assert.equal(verifyDafny(someGen, "findPos").status, 0);
  assert.notEqual(verifyDafny(someGen, "bogusCall_ensures").status, 0);

  // On Lean, user functions named SetFromSeq / JSRem / Perm / Some are not rewritten into Lean built-ins.
  const lean = compileLean(String.raw`
export function SetFromSeq(xs: number[]): number {
  return 0;
}
export function JSRem(a: number, b: number): number {
  return 0;
}
export function useBoth(xs: number[]): number {
  return SetFromSeq(xs) + JSRem(5, 2);
}
`);
  assert.match(lean.types ?? "", /def useBoth[\s\S]*?SetFromSeq xs \+ JSRem 5 2/);
  assert.doesNotMatch(lean.types ?? "", /Std\.HashSet\.ofList|Int\.tmod/);
});

test("shadowed local Object/Math objects are not intercepted as JS globals", () => {
  // Shadowed `Object`: `Object.fromEntries(x)` must NOT be silently erased to `x`.
  assert.throws(
    () => compileDafny(String.raw`
interface CustomObj {
  fromEntries: (x: number) => number;
}
export function useLocalObject(Object: CustomObj, x: number): number {
  return Object.fromEntries(x);
}
`),
    /Unsupported Dafny method call: \.fromEntries\(\)/,
  );

  // Shadowed `Math`: `Math.abs(x)` must NOT be silently lowered to `MathAbs(x)`.
  assert.throws(
    () => compileDafny(String.raw`
interface CustomMath {
  abs: (x: number) => number;
}
export function useLocalMath(Math: CustomMath, x: number): number {
  return Math.abs(x);
}
`),
    /Unsupported Dafny method call: \.abs\(\)/,
  );
});

test("record field named toNat is projected rather than erased in Dafny", () => {
  const gen = compileDafny(String.raw`
interface Box {
  toNat: number;
}
//@ ensures \result === b.toNat
export function readToNat(b: Box): number {
  return b.toNat;
}
`);
  assert.match(gen, /function readToNat\(b: Box\): int\n\{\n  b\.toNat\n\}/);
  const res = verifyDafny(gen);
  assert.equal(res.status, 0, res.output);
});

test("unused preamble helper names do not mangle user types, while active ones do", () => {
  const unusedGen = compileDafny(String.raw`
interface Perm {
  x: number;
}
//@ ensures \result.x === n
export function mkPerm(n: number): Perm {
  return { x: n };
}
`);
  assert.match(unusedGen, /datatype Perm = Perm\(x: int\)/);
  assert.doesNotMatch(unusedGen, /Perm'/);
  assert.equal(verifyDafny(unusedGen).status, 0);

  const activeGen = compileDafny(String.raw`
interface Perm {
  x: number;
}
//@ ensures \result.x === n
export function mkPerm(n: number): Perm {
  return { x: n };
}
//@ ensures perm(\result, xs)
export function idSeq(xs: number[]): number[] {
  return xs;
}
`);
  assert.match(activeGen, /predicate Perm<T\(==\)>/);
  assert.match(activeGen, /datatype Perm' = Perm'\(x: int\)/);
  assert.match(activeGen, /Perm'\(n\)/);
  const activeRes = verifyDafny(activeGen);
  assert.equal(activeRes.status, 0, activeRes.output);
});

test("imported Math/Number shadow global built-ins in ensures, including spec-only imports", () => {
  const compileMultiDafny = (files: Record<string, string>, entry: string): string => {
    const project = new Project({
      useInMemoryFileSystem: true,
      compilerOptions: {
        strict: true,
        target: ScriptTarget.ESNext,
        lib: ["lib.esnext.d.ts"],
        types: [],
        skipLibCheck: true,
      },
    });
    for (const [path, content] of Object.entries(files)) {
      project.createSourceFile(path, content);
    }
    const diagnostics = project.getPreEmitDiagnostics();
    assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
    const sf = project.getSourceFileOrThrow(entry);
    const typed = autoHavocModule(narrowModule(resolveModule(extractModule(sf))));
    const { typesFile, defFile } = transformModuleDafny(typed);
    const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
    return emitDafnyFile(mod, "main.ts");
  };

  const fakeMath = String.raw`
//@ ensures \result === 0
export function abs(x: number): number {
  return 0;
}
`;

  // Body and contract both refer to imported Math.abs: claiming 7 === Math.abs(-7) must fail.
  const badBoth = compileMultiDafny({
    "/fake-math.ts": fakeMath,
    "/main.ts": String.raw`
import * as Math from "./fake-math";

export function callInBody(): number {
  return Math.abs(-7);
}

//@ ensures \result === Math.abs(-7)
export function bogus(): number {
  return 7;
}

//@ ensures \result === Math.abs(-7)
export function honest(): number {
  return 0;
}
`,
  }, "/main.ts");
  assert.match(badBoth, /function {:axiom} Math_abs\(x: int\): int/);
  assert.doesNotMatch(badBoth, /function MathAbs\(/);
  assert.match(badBoth, /lemma bogus_ensures\(\)\n  ensures \(bogus\(\) == Math_abs\(-7\)\)/);
  assert.notEqual(verifyDafny(badBoth, "bogus_ensures").status, 0);
  assert.equal(verifyDafny(badBoth, "honest_ensures").status, 0);

  // Spec-only import `import * as Math from "./fake-math"` must never fall back to global MathAbs.
  assert.throws(
    () => compileMultiDafny({
      "/fake-math.ts": fakeMath,
      "/main.ts": String.raw`
import * as Math from "./fake-math";

//@ ensures \result === Math.abs(-7)
export function specOnly(): number {
  return 7;
}
`,
    }, "/main.ts"),
    /Unsupported Dafny method call: \.abs\(\)/,
  );

  // Spec-only import `import { Number } from "./fake-num"` must never erase Number(x) to x.
  const specOnlyNum = compileMultiDafny({
    "/fake-num.ts": String.raw`export function Number(x: number): number { return x + 1; }`,
    "/main.ts": String.raw`
import { Number } from "./fake-num";

//@ ensures \result === Number(x)
export function specOnlyNum(x: number): number {
  return x;
}
`,
  }, "/main.ts");
  assert.doesNotMatch(specOnlyNum, /ensures \(specOnlyNum\(x\) == x\)/);
  assert.match(specOnlyNum, /Number\(x\)/);
  assert.notEqual(verifyDafny(specOnlyNum).status, 0);
});

test("quantifier binders named like active Dafny helpers cannot capture helper calls (#522)", () => {
  const gen = compileDafny(String.raw`
type Combiner = (a: number, b: number) => number;

//@ ensures forall(MathMax: Combiner, Math.max(1, 2) === MathMax(1, 2))
export function bogusQuant(): number {
  return 0;
}

//@ ensures \result === MathMax(x, y)
export function honestOutside(x: number, y: number): number {
  return x >= y ? x : y;
}
`);
  assert.match(gen, /forall MathMax': Combiner :: \(MathMax\(1, 2\) == MathMax'\(1, 2\)\)/);
  assert.match(gen, /ensures \(honestOutside\(x, y\) == MathMax\(x, y\)\)/);
  assert.notEqual(verifyDafny(gen, "bogusQuant_ensures").status, 0);
  assert.equal(verifyDafny(gen, "honestOutside_ensures").status, 0);
});

test("unbound Dafny helper names in specs pull in their preambles when body omits them", () => {
  const gen = compileDafny(String.raw`
//@ ensures \result === MathMax(x, y)
export function bigger(x: number, y: number): number {
  return x >= y ? x : y;
}
`);
  assert.match(gen, /function MathMax\(a: int, b: int\): int/);
  const res = verifyDafny(gen);
  assert.equal(res.status, 0, res.output);
});

test("type parameters colliding with active preamble helpers escape consistently in declaration and uses", () => {
  const gen = compileDafny(String.raw`
//@ ensures \result === x
export function id<SetFromSeq>(x: SetFromSeq): SetFromSeq {
  return x;
}

export function mkSet(xs: number[]): Set<number> {
  return new Set(xs);
}
`);
  assert.match(gen, /function id<SetFromSeq'>\(x: SetFromSeq'\): SetFromSeq'/);
  assert.match(gen, /lemma id_ensures<SetFromSeq'>\(x: SetFromSeq'\)/);
  const res = verifyDafny(gen);
  assert.equal(res.status, 0, res.output);
});

test("parenthesized global built-in callees are recognized while parenthesized shadowed ones are not", () => {
  const gen = compileDafny(String.raw`
//@ ensures \result === 7
export function parenBuiltins(x: number): number {
  const a = (Math.abs)(-7);
  const b = ((Math).max)(a, 0);
  const c = (Number)((BigInt)(b));
  const s = new (Set)([c]);
  return s.size === 1 ? c : 0;
}
`);
  assert.match(gen, /MathAbs\(-7\)/);
  assert.match(gen, /MathMax\(a, 0\)/);
  assert.match(gen, /var s := \{c\};/);
  const res = verifyDafny(gen);
  assert.equal(res.status, 0, res.output);

  assert.throws(
    () => compileDafny(String.raw`
interface CustomMath { abs: (x: number) => number; }
export function shadowedParen(Math: CustomMath, x: number): number {
  return (Math.abs)(x);
}
`),
    /Unsupported Dafny method call: \.abs\(\)/,
  );
});

test("Lean built-ins cannot be captured by callback parameters named MathAbs or some", () => {
  const leanAbs = compileLean(String.raw`
//@ ensures \result === 7
export function absWithShadow(MathAbs: (x: number) => number): number {
  const ignored = MathAbs(-7);
  return Math.abs(-7);
}
`);
  // User callback calls MathAbs; Math.abs(-7) emits root-qualified Lean Int.natAbs.
  assert.match(leanAbs.types ?? "", /MathAbs \(-7\)/);
  assert.match(leanAbs.types ?? "", /_root_\.Int\.ofNat \(_root_\.Int\.natAbs \(-7\)\)/);
  assert.doesNotMatch(leanAbs.types ?? "", /return MathAbs/);

  const leanSome = compileLean(String.raw`
export function optWithShadow(some: (x: number) => number, x: number): number | undefined {
  const y = some(x);
  return y > 0 ? y : undefined;
}
export function strWithShadow(toString: (x: number) => string, n: number): string {
  const _ = toString(n);
  return ` + "`v=${n}`;" + String.raw`
}
`);
  assert.match(leanSome.types ?? "", /some x/);
  assert.match(leanSome.types ?? "", /(?:_root_\.)?Option\.some y/);
  assert.match(leanSome.types ?? "", /_root_\.toString n/);

  // Dafny-only built-ins fail closed on Lean instead of emitting an unguarded bare identifier.
  assert.throws(
    () => compileLean(String.raw`
export function ch(StringFromCharCode: (n: number) => string): string {
  const _ = StringFromCharCode(65);
  return String.fromCharCode(65);
}
`),
    /Unsupported Lean builtin: StringFromCharCode/,
  );

  // `return undefined` emits `_root_.Option.none` when a parameter is named `none`.
  const leanNone = compileLean(String.raw`
export function alwaysUndef(none: number | undefined): number | undefined {
  const _ = none;
  return undefined;
}
`);
  assert.match(leanNone.types ?? "", /_root_\.Option\.none/);
});

test("unrelated parameter named MathMax does not break another function's MathMax(x, x) contract", () => {
  const gen = compileDafny(String.raw`
//@ ensures \result === MathMax
export function takeParam(MathMax: number): number {
  return MathMax;
}

//@ ensures \result === MathMax(x, x)
export function useHelper(x: number): number {
  return x;
}
`);
  assert.match(gen, /function MathMax\(a: int, b: int\): int/);
  assert.match(gen, /function takeParam\(MathMax': int\): int/);
  assert.match(gen, /ensures \(useHelper\(x\) == MathMax\(x, x\)\)/);
  const res = verifyDafny(gen);
  assert.equal(res.status, 0, res.output);
});

test("lifted cross-file contracts preserve defining-file bindings or fail closed", () => {
  const compileMulti = (files: Record<string, string>, entry: string): string => {
    const project = new Project({
      useInMemoryFileSystem: true,
      compilerOptions: {
        strict: true,
        target: ScriptTarget.ESNext,
        lib: ["lib.esnext.d.ts"],
        types: [],
        skipLibCheck: true,
      },
    });
    for (const [path, content] of Object.entries(files)) {
      project.createSourceFile(path, content);
    }
    const diagnostics = project.getPreEmitDiagnostics();
    assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
    const sf = project.getSourceFileOrThrow(entry);
    const typed = autoHavocModule(narrowModule(resolveModule(extractModule(sf))));
    const { typesFile, defFile } = transformModuleDafny(typed);
    const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
    return emitDafnyFile(mod, "caller.ts");
  };

  const fakeMath0 = String.raw`
//@ ensures \result === 0
export function abs(x: number): number {
  return 0;
}
`;
  const fakeMath7 = String.raw`
//@ ensures \result === 7
export function abs(x: number): number {
  return 7;
}
`;

  // Defining file imports Math.abs (0) and uses it ONLY in external's ensures:
  // lifting must fail closed instead of rewriting to global MathAbs (-7 -> 7).
  assert.throws(
    () => compileMulti({
      "/fake-math.ts": fakeMath0,
      "/definer.ts": String.raw`
import * as Math from "./fake-math";
//@ ensures \result === Math.abs(-7)
export function external(): number {
  return 0;
}
`,
      "/caller.ts": String.raw`
import { external } from "./definer";
//@ ensures \result === 7
export function bogus(): number {
  return external();
}
`,
    }, "/caller.ts"),
    /cannot preserve defining-file binding 'Math\.abs' in lifted contract/,
  );

  // Defining file calls imported Math.abs (0) in external's body AND caller
  // independently imports a different Math.abs (7): both keep their own bindings
  // in BOTH declaration orders (caller first OR dependency first).
  for (const order of ["caller-first", "dep-first"] as const) {
    const depBlock = String.raw`
//@ ensures \result === 0
export function honestExternal(): number {
  return external();
}

//@ ensures \result === 7
export function bogusExternal(): number {
  return external();
}
`;
    const callerBlock = String.raw`
//@ ensures \result === Math.abs(-7)
export function honestCallerMath(): number {
  const _ = Math.abs(-7);
  return 7;
}

//@ ensures \result === Math.abs(-7)
export function bogusCallerMath(): number {
  const _ = Math.abs(-7);
  return 0;
}
`;
    const callerSrc = `import * as Math from "./fake-math-7";\nimport { external } from "./definer";\n` +
      (order === "caller-first" ? callerBlock + depBlock : depBlock + callerBlock);
    const preserved = compileMulti({
      "/fake-math-0.ts": fakeMath0,
      "/fake-math-7.ts": fakeMath7,
      "/definer.ts": String.raw`
import * as Math from "./fake-math-0";
//@ ensures \result === Math.abs(-7)
export function external(): number {
  return Math.abs(-7);
}
`,
      "/caller.ts": callerSrc,
    }, "/caller.ts");
    assert.doesNotMatch(preserved, /function MathAbs\(/);
    assert.equal(verifyDafny(preserved, "honestCallerMath_ensures").status, 0, `${order}: honestCallerMath`);
    assert.notEqual(verifyDafny(preserved, "bogusCallerMath_ensures").status, 0, `${order}: bogusCallerMath`);
    assert.equal(verifyDafny(preserved, "honestExternal_ensures").status, 0, `${order}: honestExternal`);
    assert.notEqual(verifyDafny(preserved, "bogusExternal_ensures").status, 0, `${order}: bogusExternal`);
  }
});

test("aliased imports (g and h) never rewrite h onto a parameter named g", () => {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  project.createSourceFile("/dep.ts", String.raw`
//@ ensures \result === 0
export function f(x: number): number {
  return 0;
}
`);
  const sf = project.createSourceFile("/main.ts", String.raw`
import { f as g, f as h } from "./dep";

export function touch(): number {
  return g(5);
}

//@ ensures \result === g(5)
export function choose(g: (x: number) => number): number {
  return h(5);
}

//@ ensures \result === 0
export function honestChoose(g: (x: number) => number): number {
  const _ = g(5);
  return h(5);
}
`);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(sf))));
  const { typesFile, defFile } = transformModuleDafny(typed);
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  const gen = emitDafnyFile(mod, "main.ts");
  assert.match(gen, /function {:axiom} h\(x: int\): int/);
  assert.match(gen, /function choose\(g: \(int\) -> int\): int\n\{\n  h\(5\)\n\}/);
  assert.notEqual(verifyDafny(gen, "choose_ensures").status, 0);
  assert.equal(verifyDafny(gen, "honestChoose_ensures").status, 0);
});

test("nested dependency bare import cannot collide with caller's same-named top-level function", () => {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  project.createSourceFile("/dep1.ts", String.raw`
//@ ensures \result === 0
export function f(x: number): number {
  return 0;
}
`);
  project.createSourceFile("/dep2.ts", String.raw`
import { f as g } from "./dep1";
//@ ensures \result === g(5)
export function ext2(): number {
  return g(5);
}
`);
  const sf = project.createSourceFile("/main.ts", String.raw`
import { ext2 } from "./dep2";

//@ ensures \result === 7
export function g(x: number): number {
  return 7;
}

//@ ensures \result === 0
export function honest(): number {
  return ext2();
}

//@ ensures \result === 7
export function bogus(): number {
  return ext2();
}
`);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(sf))));
  const { typesFile, defFile } = transformModuleDafny(typed);
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  const gen = emitDafnyFile(mod, "main.ts");
  assert.match(gen, /function {:axiom} g'\(x: int\): int/);
  assert.match(gen, /function g\(x: int\): int\n\{\n  7\n\}/);
  assert.equal(verifyDafny(gen, "honest_ensures").status, 0);
  assert.equal(verifyDafny(gen, "g_ensures").status, 0);
  assert.notEqual(verifyDafny(gen, "bogus_ensures").status, 0);
});

test("unrelated callback named BitAnd does not break BitAnd(3, 5) in another function's contract", () => {
  const gen = compileDafny(String.raw`
export function takeCb(BitAnd: (a: number, b: number) => number): number {
  return BitAnd(3, 5);
}

//@ ensures \result === BitAnd(3, 5)
export function mask(): number {
  return 3 & 5;
}
`);
  assert.match(gen, /function BitAnd\(x: int, y: int\): int/);
  assert.match(gen, /function takeCb\(BitAnd': \(int, int\) -> int\): int/);
  assert.match(gen, /ensures \(mask\(\) == BitAnd\(3, 5\)\)/);
  const res = verifyDafny(gen);
  assert.equal(res.status, 0, res.output);
});

test("local receiver parameter takes precedence over same-named namespace import", () => {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  project.createSourceFile("/fake-math.ts", String.raw`
//@ ensures \result === 0
export function abs(x: number): number {
  return 0;
}
`);
  const sf = project.createSourceFile("/main.ts", String.raw`
import * as Math from "./fake-math";

interface CustomMath {
  abs: (x: number) => number;
}

//@ ensures \result === 0
export function useImport(): number {
  return Math.abs(-7);
}

//@ ensures \result === 0
export function useParam(Math: CustomMath): number {
  return Math.abs(-7);
}
`);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(sf))));
  const { typesFile, defFile } = transformModuleDafny(typed);
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  // `useParam`'s `Math.abs(-7)` must stay a receiver call on parameter `Math`
  // (failing emission as unsupported method call) rather than resolving to
  // the imported `Math_abs` extern and falsely verifying `useParam === 0`.
  assert.throws(
    () => emitDafnyFile(mod, "main.ts"),
    /Unsupported Dafny method call: \.abs\(\)/,
  );
});
