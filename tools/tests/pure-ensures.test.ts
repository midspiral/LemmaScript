import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { DEFAULT_OPTIONS, parseFileOptions, resolveOptions, type ExplicitOptions } from "../src/config.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { autoHavocModule } from "../src/autohavoc.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { proofAdditionViolations } from "../src/dafny-proof-additions.ts";

const cli = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));
const loader = createRequire(import.meta.url).resolve("tsx");

function compileDafny(source: string, explicitConfig: ExplicitOptions = {}): string {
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
  const file = project.createSourceFile("/pureEnsures.ts", source);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  const fileOpts = parseFileOptions(source, "/pureEnsures.ts");
  const options = resolveOptions({ ...explicitConfig, ...fileOpts }, "/pureEnsures.ts");
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(file, options))));
  const { typesFile, defFile } = transformModuleDafny(typed);
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(mod, "pureEnsures.ts", options);
}

function compileLean(source: string, explicitConfig: ExplicitOptions = {}): { types: string | null; def: string } {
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
  const file = project.createSourceFile("/pureEnsures.ts", source);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  const fileOpts = parseFileOptions(source, "/pureEnsures.ts");
  const options = resolveOptions({ ...explicitConfig, ...fileOpts }, "/pureEnsures.ts");
  const typed = autoHavocModule(narrowModule(resolveModule(extractModule(file, options))));
  const { typesFile, defFile } = transformModuleLean(typed);
  resetLeanModule();
  const types = typesFile ? emitLeanFile(peepholeModule(typesFile, "lean")) : null;
  const def = emitLeanFile(peepholeModule(defFile, "lean"));
  return { types, def };
}

function verifyDafny(text: string, symbol?: string): { status: number | null; output: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-pure-ensures-"));
  try {
    const filePath = join(dir, "pureEnsures.dfy");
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

function runCli(files: Record<string, string>, args: string[]) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-pure-ensures-cli-")));
  try {
    for (const [name, source] of Object.entries(files)) {
      const target = join(dir, name);
      mkdirSync(dirname(target), { recursive: true });
      writeFileSync(target, source);
    }
    const result = spawnSync(process.execPath, ["--import", loader, cli, ...args], {
      cwd: dir, encoding: "utf8", timeout: 30_000,
    });
    assert.ifError(result.error);
    const gen = join(dir, "source.dfy.gen");
    return {
      ...result,
      generated: existsSync(gen) ? readFileSync(gen, "utf8") : null,
    };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const RECT_SHAPE_TS = String.raw`
//@ backend dafny

//@ verify
//@ inline-ensures
//@ decreases mat.length - r
//@ ensures 0 <= r && 0 <= cols ==> \result === forall(i: int, r <= i && i < mat.length ==> mat[i].length === cols)
export function hasRectShape(mat: number[][], cols: number, r: number): boolean {
  if (r < 0 || r >= mat.length) return true;
  if (mat[r].length !== cols) return false;
  return hasRectShape(mat, cols, r + 1);
}

//@ verify
//@ requires 0 <= r && r < mat.length && 0 <= c && c < cols && hasRectShape(mat, cols, 0)
export function readCell(mat: number[][], cols: number, r: number, c: number): number {
  return mat[r][c];
}
`;

test("issue #487 reproducer: inline ensures verifies hasRectShape, readCell, and downstreamSig", () => {
  const gen = compileDafny(RECT_SHAPE_TS);

  assert.match(
    gen,
    /function hasRectShape\(mat: seq<seq<int>>, cols: int, r: int\): \(res: bool\)\n  ensures \(\(0 <= r\) ==> \(0 <= cols\) ==> \(res == forall i: int :: \(\(r <= i\) ==> \(i < \|mat\|\) ==> \(\|mat\[i\]\| == cols\)\)\)\)\n  decreases \(\|mat\| - r\)\n\{/,
  );
  assert.doesNotMatch(gen, /lemma hasRectShape_ensures/);
  assert.doesNotMatch(gen, /\{:axiom\}/);

  // Acceptance criteria 1 & 2: hasRectShape and readCell verify with no manual proof body.
  const baseVerified = verifyDafny(gen);
  assert.equal(baseVerified.status, 0, baseVerified.output);

  // Acceptance criterion 3: downstreamSig indexing mat[r][c] in its ensures signature is well-formed and verifies.
  const proof = gen + `
lemma downstreamSig(mat: seq<seq<int>>, cols: int, r: int, c: int)
  requires 0 <= r < |mat| && 0 <= c < cols && hasRectShape(mat, cols, 0)
  ensures mat[r][c] == readCell(mat, cols, r, c)
{
}
`;
  assert.deepEqual(proofAdditionViolations(gen, proof, "pureEnsures.dfy"), []);
  const downstreamVerified = verifyDafny(proof);
  assert.equal(downstreamVerified.status, 0, downstreamVerified.output);
});

test("soundness negative test: inline ensures false fails Dafny verification even with no callers", () => {
  const gen = compileDafny(String.raw`
//@ verify
//@ inline-ensures
//@ ensures false
export function bogus(x: number): number {
  return x + 1;
}
`);
  assert.match(gen, /function bogus\(x: int\): \(res: int\)\n  ensures false\n\{/);
  assert.doesNotMatch(gen, /lemma bogus_ensures/);
  assert.doesNotMatch(gen, /\{:axiom\}/);

  const res = verifyDafny(gen);
  assert.notEqual(res.status, 0, res.output);
});

test("file-level //@ option pure-ensures inline with //@ lemma-ensures per-function opt-out", () => {
  const gen = compileDafny(String.raw`
//@ option pure-ensures inline

//@ ensures \result >= 0
export function absVal(x: number): number {
  return x < 0 ? -x : x;
}

//@ lemma-ensures
//@ ensures inc(x + 1) > \result
export function inc(x: number): number {
  return x + 1;
}
`);

  // absVal inherits file-level inline mode and omits absVal_ensures.
  assert.match(gen, /function absVal\(x: int\): \(res: int\)\n  ensures \(res >= 0\)\n\{/);
  assert.doesNotMatch(gen, /lemma absVal_ensures/);

  // inc opts out with //@ lemma-ensures (avoids self-call termination error on inc(x + 1)) and emits inc_ensures.
  assert.match(gen, /function inc\(x: int\): int\n\{\n  \(x \+ 1\)\n\}/);
  assert.match(gen, /lemma inc_ensures\(x: int\)\n  ensures \(inc\(\(x \+ 1\)\) > inc\(x\)\)\n\{\n\}/);

  const verified = verifyDafny(gen);
  assert.equal(verified.status, 0, verified.output);
});

test("precedence: per-function > //@ option > lemmascript.json > default (lemma)", () => {
  const source = String.raw`
//@ ensures \result >= 0
export function plain(x: number): number {
  return x < 0 ? -x : x;
}

//@ inline-ensures
//@ ensures \result >= 0
export function forcedInline(x: number): number {
  return x < 0 ? -x : x;
}

//@ lemma-ensures
//@ ensures \result >= 0
export function forcedLemma(x: number): number {
  return x < 0 ? -x : x;
}
`;

  // 1. Default (lemma): plain -> lemma, forcedInline -> inline, forcedLemma -> lemma
  const defRes = runCli({ "source.ts": source }, ["gen", "--backend=dafny", "source.ts"]);
  assert.equal(defRes.status, 0, defRes.stderr);
  assert.match(defRes.generated!, /lemma plain_ensures/);
  assert.doesNotMatch(defRes.generated!, /lemma forcedInline_ensures/);
  assert.match(defRes.generated!, /function forcedInline\(x: int\): \(res: int\)\n  ensures \(res >= 0\)/);
  assert.match(defRes.generated!, /lemma forcedLemma_ensures/);

  // 2. lemmascript.json inline: plain -> inline, forcedInline -> inline, forcedLemma -> lemma
  const cfgRes = runCli({
    "lemmascript.json": JSON.stringify({ "pure-ensures": "inline" }),
    "source.ts": source,
  }, ["gen", "--backend=dafny", "source.ts"]);
  assert.equal(cfgRes.status, 0, cfgRes.stderr);
  assert.doesNotMatch(cfgRes.generated!, /lemma plain_ensures/);
  assert.match(cfgRes.generated!, /function plain\(x: int\): \(res: int\)\n  ensures \(res >= 0\)/);
  assert.doesNotMatch(cfgRes.generated!, /lemma forcedInline_ensures/);
  assert.match(cfgRes.generated!, /lemma forcedLemma_ensures/);

  // 3. //@ option lemma overrides lemmascript.json inline: plain -> lemma, forcedInline -> inline, forcedLemma -> lemma
  const optRes = runCli({
    "lemmascript.json": JSON.stringify({ "pure-ensures": "inline" }),
    "source.ts": "//@ option pure-ensures lemma\n" + source,
  }, ["gen", "--backend=dafny", "source.ts"]);
  assert.equal(optRes.status, 0, optRes.stderr);
  assert.match(optRes.generated!, /lemma plain_ensures/);
  assert.doesNotMatch(optRes.generated!, /lemma forcedInline_ensures/);
  assert.match(optRes.generated!, /function forcedInline\(x: int\): \(res: int\)\n  ensures \(res >= 0\)/);
  assert.match(optRes.generated!, /lemma forcedLemma_ensures/);

  // lsc config reflects the effective option
  const showCfg = runCli({
    "lemmascript.json": JSON.stringify({ "pure-ensures": "inline" }),
    "source.ts": "//@ option pure-ensures lemma\n" + source,
  }, ["config", "source.ts"]);
  assert.equal(showCfg.status, 0, showCfg.stderr);
  assert.equal(JSON.parse(showCfg.stdout).options["pure-ensures"], "lemma");
});

test("def-by-method with //@ inline-ensures emits inline ensures on function <name>, omits _ensures, and checks soundness", () => {
  const ts = String.raw`
export function countPositive(xs: number[]): number {
  //@ verify
  //@ pure
  //@ inline-ensures
  //@ ensures \result >= 0
  //@ ensures \result <= xs.length
  let n = 0;
  for (const x of xs) {
    if (x > 0) n = n + 1;
  }
  return n;
}
`;
  const gen = compileDafny(ts);

  // _fun_spec stays contract-free (only requires); function countPositive carries named result + inline ensures; no _ensures lemma.
  assert.match(gen, /function countPositive_fun_spec\(xs: seq<int>\): int\n\nfunction countPositive\(xs: seq<int>\): \(res: int\)\n  ensures \(res >= 0\)\n  ensures \(res <= \|xs\|\)\n\{\n  countPositive_fun_spec\(xs\)\n\}\nby method \{/);
  assert.doesNotMatch(gen, /lemma countPositive_ensures/);

  // Bodyless _fun_spec must fail verification (inline ensures is checked, not assumed).
  const bodyless = verifyDafny(gen, "countPositive");
  assert.notEqual(bodyless.status, 0, bodyless.output);

  // Completing _fun_spec (with its own inline ensures as a proof addition) and the loop invariant verifies cleanly.
  const addPassingProof = (source: string) => source
    .replace(
      "function countPositive_fun_spec(xs: seq<int>): int\n",
      `function countPositive_fun_spec(xs: seq<int>): int
  ensures countPositive_fun_spec(xs) >= 0
  ensures countPositive_fun_spec(xs) <= |xs|
{
  if |xs| == 0 then 0
  else countPositive_fun_spec(xs[..|xs| - 1]) + (if xs[|xs| - 1] > 0 then 1 else 0)
}
`,
    )
    .replace(
      "    invariant (i_x_idx <= |xs|)\n",
      `    invariant (i_x_idx <= |xs|)
    invariant 0 <= i_x_idx
    invariant n == countPositive_fun_spec(xs[..i_x_idx])
`,
    )
    .replace(
      "    i_x_idx := i_x_idx + 1;\n",
      `    assert xs[..i_x_idx + 1][..i_x_idx] == xs[..i_x_idx];
    i_x_idx := i_x_idx + 1;
`,
    )
    .replace(
      "  return n;\n",
      `  assert xs[..|xs|] == xs;
  return n;
`,
    );

  const proof = addPassingProof(gen);
  assert.deepEqual(proofAdditionViolations(gen, proof, "pureEnsures.dfy"), []);
  const verified = verifyDafny(proof);
  assert.equal(verified.status, 0, verified.output);

  // Soundness negative test: start from the same passing proof and change only
  // the wrapper's upper-bound postcondition to `false`; Dafny must report
  // exactly one error at that postcondition (not in the loop proof).
  const badGen = compileDafny(ts.replace("\\result <= xs.length", "false"));
  const badProof = addPassingProof(badGen);
  assert.deepEqual(proofAdditionViolations(badGen, badProof, "pureEnsures.dfy"), []);
  const badRes = verifyDafny(badProof);
  assert.notEqual(badRes.status, 0, badRes.output);
  assert.match(badRes.output, /a postcondition could not be proved/);
  assert.match(badRes.output, /ensures false/);
  assert.match(badRes.output, /1 error/);
});

test("inline ensures on a function named Number uses a named result binder and rejects false postconditions", () => {
  const okGen = compileDafny(String.raw`
//@ inline-ensures
//@ ensures \result === x + 1
export function Number(x: number): number {
  return x + 1;
}
`);
  assert.match(okGen, /function Number\(x: int\): \(res: int\)\n  ensures \(res == \(x \+ 1\)\)\n\{\n  \(x \+ 1\)\n\}/);
  assert.doesNotMatch(okGen, /lemma Number_ensures/);
  const okRes = verifyDafny(okGen);
  assert.equal(okRes.status, 0, okRes.output);

  const badGen = compileDafny(String.raw`
//@ inline-ensures
//@ ensures \result === x
export function Number(x: number): number {
  return x + 1;
}
`);
  assert.match(badGen, /function Number\(x: int\): \(res: int\)\n  ensures \(res == x\)/);
  assert.doesNotMatch(badGen, /ensures \(x == x\)/);
  const badRes = verifyDafny(badGen);
  assert.notEqual(badRes.status, 0, badRes.output);
});

test("inline ensures chooses a fresh result binder when res collides with a parameter, quantifier variable, record type, or by-method local", () => {
  const paramCollision = compileDafny(String.raw`
//@ inline-ensures
//@ ensures \result === res + 1
export function bumpRes(res: number): number {
  return res + 1;
}
`);
  assert.match(paramCollision, /function bumpRes\(res: int\): \(res': int\)\n  ensures \(res' == \(res \+ 1\)\)/);
  assert.equal(verifyDafny(paramCollision).status, 0);

  const quantCollision = compileDafny(String.raw`
//@ inline-ensures
//@ ensures forall(res: int, 0 <= res && res < xs.length ==> (res < \result && xs[res] === xs[res]))
export function lenWithQuantRes(xs: number[]): number {
  return xs.length;
}
`);
  assert.match(
    quantCollision,
    /function lenWithQuantRes\(xs: seq<int>\): \(res': int\)\n  ensures forall res: int :: \(\(0 <= res\) ==> \(res < \|xs\|\) ==> \(\(res < res'\) && \(xs\[res\] == xs\[res\]\)\)\)/,
  );
  const quantVerified = verifyDafny(quantCollision);
  assert.equal(quantVerified.status, 0, quantVerified.output);

  const unusedQuantCollision = compileDafny(String.raw`
//@ inline-ensures
//@ ensures forall(res: int, \result === x + 1)
export function bumpUnusedQuant(x: number): number {
  return x + 1;
}
`);
  assert.match(unusedQuantCollision, /function bumpUnusedQuant\(x: int\): \(res': int\)\n  ensures forall res: int :: \(res' == \(x \+ 1\)\)/);

  const recordCollision = compileDafny(String.raw`
interface res {
  value: number;
}

//@ inline-ensures
//@ ensures \result === { value: x }
export function makeRes(x: number): res {
  return { value: x };
}

//@ ensures \result === { value: x }
export function makeResMethod(x: number): res {
  let y = x;
  return { value: y };
}

//@ inline-ensures
//@ ensures \result === x
export function idRes(x: res): res {
  return x;
}

//@ inline-ensures
//@ ensures \result === a + b
export function unrelatedAdd(a: number, b: number): number {
  return a + b;
}
`);
  assert.match(recordCollision, /function makeRes\(x: int\): \(res': res\)\n  ensures \(res' == res\(x\)\)/);
  assert.match(recordCollision, /method makeResMethod\(x: int\) returns \(res': res\)\n  ensures \(res' == res\(x\)\)/);
  // Declarations that do not invoke the `res(...)` constructor keep unprimed `res`.
  assert.match(recordCollision, /function idRes\(x: res\): \(res: res\)\n  ensures \(res == x\)/);
  assert.match(recordCollision, /function unrelatedAdd\(a: int, b: int\): \(res: int\)\n  ensures \(res == \(a \+ b\)\)/);
  const recordVerified = verifyDafny(recordCollision);
  assert.equal(recordVerified.status, 0, recordVerified.output);

  const unionVariantCollision = compileDafny(String.raw`
type Choice = { kind: "res"; value: number } | { kind: "absent" };

//@ inline-ensures
//@ ensures \result === { kind: "res", value: x }
export function make(x: number): Choice {
  return { kind: "res", value: x };
}

//@ ensures \result === { kind: "res", value: x }
export function makeMethod(x: number): Choice {
  let y = x;
  return { kind: "res", value: y };
}
`);
  assert.match(unionVariantCollision, /function make\(x: int\): \(res': Choice\)\n  ensures \(res' == res\(x\)\)/);
  assert.match(unionVariantCollision, /method makeMethod\(x: int\) returns \(res': Choice\)\n  ensures \(res' == res\(x\)\)/);
  const unionVerified = verifyDafny(unionVariantCollision);
  assert.equal(unionVerified.status, 0, unionVerified.output);

  const nonCollidingPure = compileDafny(String.raw`
//@ inline-ensures
//@ ensures \result === x + 1
export function bodyLocalRes(x: number): number {
  const res = x + 1;
  return res;
}

//@ inline-ensures
//@ ensures \result === x + 1
export function res(x: number): number {
  return x + 1;
}
`);
  assert.match(nonCollidingPure, /function bodyLocalRes\(x: int\): \(res: int\)\n  ensures \(res == \(x \+ 1\)\)/);
  assert.match(nonCollidingPure, /function res\(x: int\): \(res: int\)\n  ensures \(res == \(x \+ 1\)\)/);
  const nonCollidingVerified = verifyDafny(nonCollidingPure);
  assert.equal(nonCollidingVerified.status, 0, nonCollidingVerified.output);

  const byMethodLocalCollision = compileDafny(String.raw`
export function sumPos(xs: number[]): number {
  //@ verify
  //@ pure
  //@ inline-ensures
  //@ ensures \result >= 0
  let res = 0;
  for (const x of xs) {
    if (x > 0) res = res + x;
  }
  return res;
}
`);
  assert.match(byMethodLocalCollision, /function sumPos\(xs: seq<int>\): \(res': int\)\n  ensures \(res' >= 0\)/);
});

test("arrow functions support //@ inline-ensures and //@ lemma-ensures", () => {
  const gen = compileDafny(String.raw`
//@ inline-ensures
//@ ensures \result >= x
export const bump = (x: number): number => x + 1;

export const doubleVal = (x: number): number => {
  //@ inline-ensures
  //@ ensures \result === x + x
  return x + x;
};
`);
  assert.match(gen, /function bump\(x: int\): \(res: int\)\n  ensures \(res >= x\)\n\{/);
  assert.doesNotMatch(gen, /lemma bump_ensures/);
  assert.match(gen, /function doubleVal\(x: int\): \(res: int\)\n  ensures \(res == \(x \+ x\)\)\n\{/);
  assert.doesNotMatch(gen, /lemma doubleVal_ensures/);
  const verified = verifyDafny(gen);
  assert.equal(verified.status, 0, verified.output);
});

test("file-level pure-ensures inline leaves impure methods, class methods, and externs untouched", () => {
  const gen = compileDafny(String.raw`
//@ option pure-ensures inline

//@ extern
//@ ensures \result >= 0
export function ext(x: number): number {
  return x;
}

//@ verify
//@ ensures \result >= 0
export function loopSum(n: number): number {
  let acc = 0;
  let i = 0;
  while (i < n) {
    //@ invariant acc >= 0
    acc = acc + 1;
    i = i + 1;
  }
  return acc;
}

export class Box {
  value: number = 0;
  //@ verify
  //@ ensures \result === this.value
  get(): number {
    return this.value;
  }
}
`);
  assert.match(gen, /function \{:axiom\} ext\(x: int\): int\n  ensures \(ext\(x\) >= 0\)/);
  assert.match(gen, /method loopSum\(n: int\) returns \(res: int\)\n  ensures \(res >= 0\)/);
  assert.match(gen, /class Box \{[\s\S]*method get\(\) returns \(res: int\)\n    ensures \(res == this\.value\)/);
});

test("rejects conflicting //@ inline-ensures and //@ lemma-ensures on the same function", () => {
  assert.throws(
    () => compileDafny(String.raw`
//@ inline-ensures
//@ lemma-ensures
//@ ensures \result >= 0
export function f(x: number): number {
  return x < 0 ? -x : x;
}
`),
    /f: cannot be both \/\/@ inline-ensures and \/\/@ lemma-ensures/,
  );
});

for (const directive of ["inline-ensures", "lemma-ensures"] as const) {
  test(`rejects explicit //@ ${directive} on //@ extern`, () => {
    assert.throws(
      () => compileDafny(String.raw`
//@ extern
//@ ${directive}
//@ ensures \result >= 0
export function ext(x: number): number {
  return x;
}
`),
      new RegExp(`ext: //@ ${directive} is not allowed on //@ extern`),
    );
  });

  test(`rejects explicit //@ ${directive} on impure function (method)`, () => {
    assert.throws(
      () => compileDafny(String.raw`
//@ ${directive}
//@ ensures \result >= 0
export function loopFn(n: number): number {
  let acc = 0;
  let i = 0;
  while (i < n) {
    //@ invariant acc >= 0
    acc = acc + 1;
    i = i + 1;
  }
  return acc;
}
`),
      new RegExp(`loopFn: //@ ${directive} can only be used on pure functions`),
    );
  });

  test(`rejects explicit //@ ${directive} on syntactically pure function that lowers to a method`, () => {
    assert.throws(
      () => compileDafny(String.raw`
//@ ${directive}
//@ ensures \result >= 0
export function withAssert(x: number): number {
  //@ assert x >= 0 || x < 0
  return x < 0 ? -x : x;
}
`),
      new RegExp(`withAssert: //@ ${directive} can only be used on pure functions`),
    );
  });

  test(`rejects explicit //@ ${directive} on a class method`, () => {
    assert.throws(
      () => compileDafny(String.raw`
export class Counter {
  n: number = 0;
  //@ verify
  //@ ${directive}
  //@ ensures \result === this.n
  get(): number {
    return this.n;
  }
}
`),
      new RegExp(`Counter\\.get: //@ ${directive} can only be used on pure functions, not class methods`),
    );
  });

  test(`rejects explicit //@ ${directive} on a class method overload signature`, () => {
    assert.throws(
      () => compileDafny(String.raw`
export class Counter {
  n: number = 0;
  //@ ${directive}
  get(delta: number): number;
  //@ verify
  //@ ensures \result === this.n + delta
  get(delta: number): number {
    return this.n + delta;
  }
}
`),
      new RegExp(`Counter\\.get: //@ ${directive} can only be used on pure functions, not class methods`),
    );
  });
}

test("cross-file auto-extern of a verified pure function carrying //@ inline-ensures succeeds", () => {
  const res = runCli({
    "lib.ts": String.raw`
//@ inline-ensures
//@ ensures \result >= 0
export function absVal(x: number): number {
  return x < 0 ? -x : x;
}
`,
    "source.ts": String.raw`
import { absVal } from "./lib";
//@ ensures \result >= 0
export function useAbs(x: number): number {
  return absVal(x);
}
`,
  }, ["gen", "--backend=dafny", "source.ts"]);
  assert.equal(res.status, 0, res.stderr);
  assert.match(res.generated!, /function \{:axiom\} absVal\(x: int\): int\n  ensures \(absVal\(x\) >= 0\)/);
});

test("Lean backend ignores pure-ensures option and per-function directives (including on //@ extern)", () => {
  const source = String.raw`
//@ option pure-ensures inline

//@ extern
//@ inline-ensures
//@ ensures \result >= 0
export function ext(x: number): number {
  return x;
}

//@ inline-ensures
//@ ensures \result >= 0
export function absVal(x: number): number {
  return x < 0 ? -x : x;
}

//@ lemma-ensures
//@ ensures \result === x + 1
export function inc(x: number): number {
  return x + 1;
}
`;
  const { types, def } = compileLean(source);
  assert.ok(types && types.includes("def absVal"));
  assert.ok(def.includes("method absVal"));
  assert.ok(def.includes("method inc"));

  const cliRes = runCli({ "source.ts": source }, ["gen", "--backend=lean", "source.ts"]);
  assert.equal(cliRes.status, 0, cliRes.stderr);
});

test("unread-annotations: error accepts //@ inline-ensures and //@ lemma-ensures", () => {
  const gen = compileDafny(String.raw`
//@ option unread-annotations error
//@ inline-ensures
//@ ensures \result >= 0
export function f(x: number): number {
  return x < 0 ? -x : x;
}

//@ lemma-ensures
//@ ensures \result >= 0
export function g(x: number): number {
  return x < 0 ? -x : x;
}
`, { ...DEFAULT_OPTIONS, "unread-annotations": "error" });
  assert.match(gen, /function f\(x: int\): \(res: int\)\n  ensures \(res >= 0\)/);
  assert.match(gen, /lemma g_ensures/);
});
