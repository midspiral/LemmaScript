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
import { transformModuleDafny } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { proofAdditionViolations } from "../src/dafny-proof-additions.ts";

function emitDafny(source: string): string {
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
  const typed = narrowModule(resolveModule(extractModule(file)));
  const { typesFile, defFile } = transformModuleDafny(typed);
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(mod, "pureEnsures.ts");
}

function verifyDafny(text: string, symbol?: string): { status: number | null; output: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-pure-by-method-"));
  try {
    const path = join(dir, "pureEnsures.dfy");
    writeFileSync(path, text);
    const args = ["verify", "--verification-time-limit=10", "--unicode-char:true"];
    if (symbol) args.push(`--filter-symbol=${symbol}`);
    args.push(path);
    const result = spawnSync("dafny", args, { encoding: "utf8", timeout: 60_000 });
    assert.ifError(result.error);
    return { status: result.status, output: result.stdout + result.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const COUNT_POSITIVE_TS = String.raw`
export function countPositive(xs: number[]): number {
  //@ verify
  //@ pure
  //@ ensures \result >= 0
  //@ ensures \result <= xs.length
  let n = 0;
  for (const x of xs) {
    if (x > 0) n = n + 1;
  }
  return n;
}
`;

test("def-by-method emits companion _ensures lemma with \\result replaced by function call (#454)", () => {
  const dafny = emitDafny(COUNT_POSITIVE_TS);
  assert.match(dafny, /function countPositive_fun_spec\(xs: seq<int>\): int/);
  assert.match(dafny, /function countPositive\(xs: seq<int>\): int\n\{\n  countPositive_fun_spec\(xs\)\n\}\nby method \{/);
  assert.match(
    dafny,
    /lemma countPositive_ensures\(xs: seq<int>\)\n  ensures \(countPositive\(xs\) >= 0\)\n  ensures \(countPositive\(xs\) <= \|xs\|\)\n\{\n\}/,
  );
  assert.doesNotMatch(dafny, /\\result/);
});

test("def-by-method without ensures emits no companion lemma", () => {
  const dafny = emitDafny(`
export function countPositive(xs: number[]): number {
  //@ pure
  let n = 0;
  for (const x of xs) {
    if (x > 0) n = n + 1;
  }
  return n;
}
`);
  assert.match(dafny, /function countPositive_fun_spec/);
  assert.doesNotMatch(dafny, /countPositive_ensures/);
});

test("def-by-method carries requires onto companion _ensures lemma and handles res param + mangled names", () => {
  const dafny = emitDafny(String.raw`
export function _sumAbove(xs: number[], res: number): number {
  //@ pure
  //@ requires res >= 0
  //@ ensures \result >= res
  let total = res;
  for (const x of xs) {
    if (x > 0) total = total + x;
  }
  return total;
}
`);
  assert.match(dafny, /function i_sumAbove_fun_spec\(xs: seq<int>, res: int\): int\n  requires \(res >= 0\)/);
  assert.match(
    dafny,
    /lemma i_sumAbove_ensures\(xs: seq<int>, res: int\)\n  requires \(res >= 0\)\n  ensures \(i_sumAbove\(xs, res\) >= res\)\n\{\n\}/,
  );
});

test("def-by-method emits preambles required only by its ensures clauses", () => {
  const dafny = emitDafny(String.raw`
export function copyAll(xs: number[]): number[] {
  //@ pure
  //@ ensures perm(\result, xs)
  let out: number[] = [];
  for (const x of xs) {
    out = [...out, x];
  }
  return out;
}
`);
  assert.match(dafny, /predicate Perm<T\(==\)>/);
  assert.match(dafny, /lemma copyAll_ensures\(xs: seq<int>\)\n  ensures Perm\(copyAll\(xs\), xs\)/);
});

test("def-by-method verifies end-to-end in Dafny and catches false ensures (#454)", () => {
  const gen = emitDafny(COUNT_POSITIVE_TS);

  // With bodyless _fun_spec, countPositive_ensures must fail to verify.
  const bodyless = verifyDafny(gen, "countPositive_ensures");
  assert.notEqual(bodyless.status, 0, bodyless.output);

  // Supplying the _fun_spec body, loop invariant, and inductive lemma proof
  // must satisfy additions-only and verify completely.
  const proof = gen
    .replace(
      "function countPositive_fun_spec(xs: seq<int>): int\n",
      `function countPositive_fun_spec(xs: seq<int>): int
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
    )
    .replace(
      "lemma countPositive_ensures(xs: seq<int>)\n  ensures (countPositive(xs) >= 0)\n  ensures (countPositive(xs) <= |xs|)\n{\n}",
      `lemma countPositive_ensures(xs: seq<int>)
  ensures (countPositive(xs) >= 0)
  ensures (countPositive(xs) <= |xs|)
{
  if |xs| > 0 {
    countPositive_ensures(xs[..|xs| - 1]);
  }
}`,
    );

  assert.deepEqual(proofAdditionViolations(gen, proof, "pureEnsures.dfy"), []);
  const verified = verifyDafny(proof);
  assert.equal(verified.status, 0, verified.output);

  // A false postcondition must be rejected even when by-method matches _fun_spec.
  const badGen = emitDafny(COUNT_POSITIVE_TS.replace("\\result <= xs.length", "\\result > xs.length"));
  const badProof = badGen.replace(
    "function countPositive_fun_spec(xs: seq<int>): int\n",
    `function countPositive_fun_spec(xs: seq<int>): int
{
  if |xs| == 0 then 0
  else countPositive_fun_spec(xs[..|xs| - 1]) + (if xs[|xs| - 1] > 0 then 1 else 0)
}
`,
  );
  const badResult = verifyDafny(badProof, "countPositive_ensures");
  assert.notEqual(badResult.status, 0, badResult.output);
});

test("generic def-by-method with (==) constraint resolves and verifies in Dafny", () => {
  const gen = emitDafny(String.raw`
export function countMatches<T>(xs: T[], target: T): number {
  //@ pure
  //@ type T (==)
  //@ ensures \result >= 0
  //@ ensures \result <= xs.length
  let n = 0;
  for (const x of xs) {
    if (x === target) n = n + 1;
  }
  return n;
}
`);
  assert.match(gen, /function countMatches_fun_spec<T\(==\)>\(xs: seq<T>, target: T\): int/);
  assert.match(gen, /lemma countMatches_ensures<T>\(xs: seq<T>, target: T\)/);

  const proof = gen
    .replace(
      "function countMatches_fun_spec<T(==)>(xs: seq<T>, target: T): int\n",
      `function countMatches_fun_spec<T(==)>(xs: seq<T>, target: T): int
{
  if |xs| == 0 then 0
  else countMatches_fun_spec(xs[..|xs| - 1], target) + (if xs[|xs| - 1] == target then 1 else 0)
}
`,
    )
    .replace(
      "    invariant (i_x_idx <= |xs|)\n",
      `    invariant (i_x_idx <= |xs|)
    invariant 0 <= i_x_idx
    invariant n == countMatches_fun_spec(xs[..i_x_idx], target)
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
    )
    .replace(
      "lemma countMatches_ensures<T>(xs: seq<T>, target: T)\n  ensures (countMatches(xs, target) >= 0)\n  ensures (countMatches(xs, target) <= |xs|)\n{\n}",
      `lemma countMatches_ensures<T>(xs: seq<T>, target: T)
  ensures (countMatches(xs, target) >= 0)
  ensures (countMatches(xs, target) <= |xs|)
{
  if |xs| > 0 {
    countMatches_ensures(xs[..|xs| - 1], target);
  }
}`,
    );

  assert.deepEqual(proofAdditionViolations(gen, proof, "pureEnsures.dfy"), []);
  const verified = verifyDafny(proof);
  assert.equal(verified.status, 0, verified.output);
});
