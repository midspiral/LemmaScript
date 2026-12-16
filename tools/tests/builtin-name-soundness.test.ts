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
