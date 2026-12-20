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
import { transformModuleDafny } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

function compileDafny(tsText: string, autohavoc = false): string {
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
  const sf = project.createSourceFile("/traversal_boundaries.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  let mod = narrowModule(resolveModule(extractModule(sf)));
  if (autohavoc) mod = autoHavocModule(mod);
  const { typesFile, defFile } = transformModuleDafny(mod);
  return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
}

function verifyDafny(dfy: string): void {
  const dir = mkdtempSync(join(tmpdir(), "lsc-traversal-boundaries-"));
  try {
    const file = join(dir, "test.dfy");
    writeFileSync(file, dfy);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", file], {
      encoding: "utf8",
      timeout: 120_000,
    });
    assert.ifError(res.error);
    assert.equal(res.status, 0, `${res.stdout}${res.stderr}\n--- Dafny ---\n${dfy}`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("narrow: containsMethodCall does not descend into optChain call arguments", () => {
  const dfy = compileDafny(`
//@ impure
//@ extern
declare function idx(): number;
//@ requires n > 0
function fallback(n: number): number { return n; }
//@ requires (x !== undefined && xs !== undefined && xs !== null) || n > 0
export function pick(x: number | undefined, xs: number[] | null | undefined, n: number): number {
  const out = (x !== undefined && xs?.includes(idx()) !== undefined) ? x : fallback(n);
  return out;
}
`);
  verifyDafny(dfy);
});

test("autohavoc: rewriteExpr and forEachChildExpr do not descend into optChain chain steps", () => {
  const dfyNullish = compileDafny(`
//@ autohavoc
export function check(xs: number[] | null | undefined, x: number): boolean {
  return xs?.includes(Math.abs(x)) ?? false;
}
`, true);
  assert.match(dfyNullish, /MathAbs\(x\)/);
  verifyDafny(dfyNullish);

  const dfyGuard = compileDafny(`
//@ autohavoc
//@ ensures \\result === 1
export function checkIf(xs: number[] | null | undefined, x: number): number {
  if (xs === null) return 1;
  if (xs?.includes(Math.abs(x))) return 1;
  return 1;
}
`, true);
  assert.doesNotMatch(dfyGuard, /:= \*/);
  assert.match(dfyGuard, /MathAbs\(x\)/);
  verifyDafny(dfyGuard);
});

test("resolve: isSyntacticallyPure ignores mutable let inside nested lambda defaults", () => {
  const dfy = compileDafny(`
//@ ensures \\result.length === xs.length
export function mapDef(xs: number[]): number[] {
  return xs.map((x: number = (() => { let y = 0; y = y + 1; return y; })()) => x);
}
//@ ensures \\result === mapDef(xs).length
export function caller(xs: number[]): number {
  return mapDef(xs).length;
}
`);
  assert.match(dfy, /\bfunction mapDef\b/);
  verifyDafny(dfy);
});

test("resolve: collectCallsStmts skips emptyCollection initElems (Set initializer)", () => {
  const dfy = compileDafny(`
export function f(x: number): number { let y = x; y = y + 1; return y; }
//@ ensures \\result.size === 1
export function singleton(f: (x: number) => number): Set<number> {
  return new Set([f(0)]);
}
//@ ensures \\result === singleton(g).size
export function caller(g: (x: number) => number): number {
  return singleton(g).size;
}
`);
  assert.match(dfy, /\bfunction singleton\b/);
  verifyDafny(dfy);
});
