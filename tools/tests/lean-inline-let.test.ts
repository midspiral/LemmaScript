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

function compileLean(source: string): { types: string; def: string } {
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
  const sf = project.createSourceFile("inline-let.ts", source, { overwrite: true });
  assert.deepEqual(project.getPreEmitDiagnostics().map(d => d.getMessageText()), [], "test source must be valid TypeScript");
  const mod = narrowModule(resolveModule(extractModule(sf)));
  const { typesFile, defFile } = transformModuleLean(mod);
  resetLeanModule();
  const types = typesFile ? emitLeanFile(peepholeModule(typesFile, "lean")) : "";
  const def = emitLeanFile(peepholeModule(defFile, "lean"));
  return { types, def };
}

test("Lean always parenthesizes inline let expressions regardless of binder name", () => {
  const { types, def } = compileLean(`
type Item = { id: number; active: boolean };

//@ pure
export function idb(b: boolean): boolean { return b; }

// _safeIntegerArg previously missed the name-prefix allowlist in emitExpr.
//@ pure
//@ requires b !== 0n
//@ ensures \\result === (flag && Number.isSafeInteger(a / b))
export function safeIntAnd(flag: boolean, a: bigint, b: bigint): boolean {
  return flag && Number.isSafeInteger(a / b);
}

//@ pure
//@ requires b !== 0n
export function safeIntCallArg(a: bigint, b: bigint): boolean {
  return idb(Number.isSafeInteger(a / b));
}

// Destructured lambda parameter binds user-named inline lets.
//@ pure
export function activeIds(items: Item[]): Item[] {
  return items.filter(({ id, active }) => id > 0 && active);
}

// Block-level pure-def lets still use indented multiline layout via emitPureExpr.
//@ pure
export function topLevelLet(x: number): number {
  const y = x + 1;
  return y;
}

export function hit(xs: number[]): number {
  let n = 0;
  if (xs.some((x, i) => x === i)) n = 1;
  return n;
}
`);

  // In a do block, Lean parses bare `if let` as a pattern match and rejects
  // the type annotation on the indexed callback's source binding.
  assert.match(def, /method hit\b[\s\S]*?\n    if \(let /, def);

  // Inline _safeIntegerArg emits single-line parenthesized form in both def and spec,
  // without redundant double parens from wrapOperand or app argument wrapping.
  assert.match(types, /def safeIntAnd[\s\S]*?flag ∧ \(let _safeIntegerArg\d* : Int := Int\.tdiv a b; false\)/, types);
  assert.match(types, /def safeIntCallArg[\s\S]*?idb \(let _safeIntegerArg\d* : Int := Int\.tdiv a b; false\)/, types);
  assert.match(def, /method safeIntAnd[\s\S]*?ensures ensures_1: \(res = \(flag ∧ \(let _safeIntegerArg\d* : Int := Int\.tdiv a b; false\)\) : Prop\)/, def);

  // User-named inline lets inside lambdas stay single-line and parenthesized.
  assert.match(types, /def activeIds[\s\S]*?\(let id := _lambdaParam0\.id; \(let active := _lambdaParam0\.active; id > 0 ∧ active\)\)/, types);
  assert.doesNotMatch(types, /\(\(let /, types);

  // Top-level pure-def let remains multiline block-indented.
  assert.match(types, /def topLevelLet \(x : Int\) : Int :=\n  let y := x \+ 1\n  y\n/, types);

  // When Lean is available, confirm every emitted pure def typechecks cleanly.
  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const dir = mkdtempSync(join(tmpdir(), "lsc-inline-let-"));
    try {
      const checkFile = join(dir, "CheckInlineLet.lean");
      writeFileSync(checkFile, types.replace(/import LemmaScript(?:\.\w+)?\n/g, "") + "\n");
      const res = spawnSync("lean", [checkFile], { encoding: "utf8", timeout: 60_000 });
      assert.equal(res.status, 0, res.stdout + res.stderr);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});
