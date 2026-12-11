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
import { checkNarrowedModule } from "../src/narrow-checks.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileAndCheck(tsSource: string) {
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
  const sf = project.createSourceFile("test.ts", tsSource, { overwrite: true });
  assert.deepEqual(project.getPreEmitDiagnostics().map(d => d.getMessageText()), [], "test source must be valid TypeScript");
  const raw = extractModule(sf);
  const narrowed = narrowModule(resolveModule(raw));
  const violations = checkNarrowedModule(narrowed, new Set());
  assert.deepEqual(violations, [], `narrow-checks violations: ${JSON.stringify(violations)}`);
  const dafnyMod = transformModuleDafny(narrowed);
  const dafny = emitDafnyFile({
    ...dafnyMod.defFile,
    decls: [...(dafnyMod.typesFile?.decls ?? []), ...dafnyMod.defFile.decls],
  });
  resetLeanModule();
  const leanMod = transformModuleLean(narrowed);
  const lean = [leanMod.typesFile, leanMod.defFile].filter(Boolean).map(f => emitLeanFile(f!)).join("\n");
  return { narrowed, dafny, lean };
}

function verifyDafny(tsSource: string) {
  const { dafny, lean } = compileAndCheck(tsSource);
  const dir = mkdtempSync(join(tmpdir(), "lsc-idx-narrow-"));
  try {
    const proof = join(dir, "test.dfy");
    writeFileSync(proof, dafny);
    const result = spawnSync("dafny", ["verify", "--verification-time-limit", "20", proof], {
      encoding: "utf8",
      timeout: 120_000,
    });
    assert.ifError(result.error);
    return { status: result.status, output: result.stdout + result.stderr, dafny, lean };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("#483 reproduction: indexed field path in ensures (direct and recursive) verifies in Dafny and emits dependent Lean", () => {
  const src = `
export type R = { version: string | undefined };

export function firstVersion(rs: readonly R[]): string[] {
  //@ ensures rs.length > 0 && rs[0].version !== undefined ==> \\result === [rs[0].version]
  //@ ensures rs.length === 0 || rs[0].version === undefined ==> \\result.length === 0
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [v];
  }
  return [];
}

export function versions(rs: readonly R[]): string[] {
  //@ decreases rs.length
  //@ ensures rs.length === 0 ==> \\result.length === 0
  //@ ensures rs.length > 0 && rs[0].version !== undefined ==> \\result === [rs[0].version].concat(versions(rs.slice(1)))
  //@ ensures rs.length > 0 && rs[0].version === undefined ==> \\result === versions(rs.slice(1))
  if (rs.length === 0) return [];
  const rest = versions(rs.slice(1));
  const v = rs[0].version;
  if (v !== undefined) return [v].concat(rest);
  return rest;
}
`;
  const res = verifyDafny(src);
  assert.equal(res.status, 0, `${res.dafny}\n${res.output}`);
  assert.match(res.dafny, /rs\[0\]\.version\.value/);
  assert.match(res.lean, /∀ \(_h\d+ : rs\.size > 0\), ∀ \(_h\d+ : .*\), res = #\[\(\(\(rs\[0\]!\)\.version\)\.get \(by grind\)\)\]/);
});

test("#483: indexed paths across direct optional arrays, variable/computed indices, quantifiers, chaining, nullish, truthiness, maps, tuples, requires, \\result, and aliased arrays", () => {
  const src = `
export type R = { version: string | undefined };
export type RList = readonly R[];
export type NullishR = { version: string | null | undefined };
export type Deep = { meta: R | undefined };

// Direct array of optionals: xs[0] !== undefined ==> [xs[0]]
export function headDefined(xs: readonly (string | undefined)[]): string[] {
  //@ ensures xs.length > 0 && xs[0] !== undefined ==> \\result === [xs[0]]
  //@ ensures xs.length === 0 || xs[0] === undefined ==> \\result.length === 0
  if (xs.length > 0) {
    const x = xs[0];
    if (x !== undefined) return [x];
  }
  return [];
}

// Variable and computed indices + forall quantifier + negated presence
export function versionAt(rs: readonly R[], i: number): string[] {
  //@ ensures 0 <= i && i < rs.length && rs[i].version !== undefined ==> \\result === [rs[i].version]
  //@ ensures 0 <= i && i < rs.length && !(rs[i].version === undefined) ==> \\result === [rs[i].version]
  if (0 <= i && i < rs.length) {
    const v = rs[i].version;
    if (v !== undefined) return [v];
  }
  return [];
}

export function lastVersion(rs: readonly R[]): string[] {
  //@ ensures rs.length > 0 && rs[rs.length - 1].version !== undefined ==> \\result === [rs[rs.length - 1].version]
  if (rs.length > 0) {
    const v = rs[rs.length - 1].version;
    if (v !== undefined) return [v];
  }
  return [];
}

export function allNonEmpty(rs: readonly R[]): boolean {
  //@ ensures \\result ==> forall(i, 0 <= i && i < rs.length && rs[i].version !== undefined ==> rs[i].version.length > 0)
  for (let i = 0; i < rs.length; i++) {
    //@ invariant 0 <= i && i <= rs.length
    //@ invariant forall(j, 0 <= j && j < i && rs[j].version !== undefined ==> rs[j].version.length > 0)
    //@ decreases rs.length - i
    //@ done_with true
    const v = rs[i].version;
    if (v !== undefined && v.length === 0) return false;
  }
  return true;
}

// Chained indexed optional -> field optional, plus nested 2D grid
export function chainedAndGrid(
  rs: readonly (R | undefined)[],
  grid: readonly (readonly Deep[])[],
): string[] {
  //@ ensures rs.length > 0 && rs[0] !== undefined && rs[0].version !== undefined ==> \\result === [rs[0].version]
  if (rs.length > 0) {
    const r = rs[0];
    if (r !== undefined && r.version !== undefined) return [r.version];
  }
  return [];
}

export function gridVersion(grid: readonly (readonly Deep[])[]): string[] {
  //@ ensures grid.length > 0 && grid[0].length > 0 && grid[0][0].meta !== undefined && grid[0][0].meta.version !== undefined ==> \\result === [grid[0][0].meta.version]
  if (grid.length > 0 && grid[0].length > 0) {
    const m = grid[0][0].meta;
    if (m !== undefined && m.version !== undefined) return [m.version];
  }
  return [];
}

// Mixed non-indexed optional (including optional array) + indexed optional
export function optArrayAndPrefix(opt: string | undefined, rs: readonly R[] | undefined): string[] {
  //@ ensures opt !== undefined && rs !== undefined && rs.length > 0 && rs[0].version !== undefined ==> \\result === [opt, rs[0].version]
  if (opt !== undefined && rs !== undefined && rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [opt, v];
  }
  return [];
}

// Nullish indexed field (loose != null and two-step strict !== null && !== undefined)
export function nullishIndexed(rs: readonly NullishR[]): string[] {
  //@ ensures rs.length > 0 && rs[0].version != null ==> \\result === [rs[0].version]
  //@ ensures rs.length > 0 && rs[0].version !== null && rs[0].version !== undefined ==> \\result === [rs[0].version]
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v != null) return [v];
  }
  return [];
}

// Bare truthiness, || narrowing, and ternary in spec
export function truthyAndTernary(rs: readonly R[]): string[] {
  //@ ensures rs.length > 0 && rs[0].version ==> \\result === [rs[0].version]
  //@ ensures rs.length > 0 ==> (rs[0].version === undefined || rs[0].version.length >= 0)
  //@ ensures \\result === (rs.length > 0 && rs[0].version !== undefined ? [rs[0].version] : [])
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [v];
  }
  return [];
}

// Map/Record, tuple, and generic record indexed paths
export function mapIndexed(m: Record<string, R>, k: string): string[] {
  //@ ensures k in m && m[k].version !== undefined ==> \\result === [m[k].version]
  if (k in m) {
    const v = m[k].version;
    if (v !== undefined) return [v];
  }
  return [];
}

export function mapDirectOptional(m: Record<string, string>, k: string): string[] {
  //@ ensures m[k] !== undefined ==> \\result === [m[k]]
  if (k in m) return [m[k]];
  return [];
}

export function tupleIndexed(t: [string | undefined, number]): string[] {
  //@ ensures t[0] !== undefined ==> \\result === [t[0]]
  const v = t[0];
  if (v !== undefined) return [v];
  return [];
}

export function aliasedArrayIndexed(rs: RList): string[] {
  //@ ensures rs.length > 0 && rs[0].version !== undefined ==> \\result === [rs[0].version]
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [v];
  }
  return [];
}

// Requires threading across indexed paths and \\result indexed paths
export function requiresAndResultIndexed(rs: readonly R[]): R[] {
  //@ requires rs.length > 0 && rs[0].version !== undefined
  //@ requires rs[0].version.length > 0
  //@ ensures \\result.length > 0 && \\result[0].version !== undefined ==> \\result[0].version.length > 0
  return [rs[0]];
}
`;
  const res = verifyDafny(src);
  assert.equal(res.status, 0, `${res.dafny}\n${res.output}`);
});

test("#483: executable indexed-path narrowing (valid TS tuple/record indexing) and mutation invalidation", () => {
  const src = `
export type R = { version: string | undefined };

export function execTupleIf(t: [string | undefined, number]): string[] {
  //@ ensures t[0] !== undefined ==> \\result === [t[0]]
  if (t[0] !== undefined) {
    return [t[0]];
  }
  return [];
}

export function execTupleEarlyReturn(t: [string | undefined, number]): string[] {
  //@ ensures t[0] !== undefined ==> \\result === [t[0]]
  if (t[0] === undefined) return [];
  return [t[0]];
}

export function invalidateOnIndexMut(rs: readonly R[], start: number): string {
  //@ requires 0 <= start && start + 1 < rs.length
  //@ ensures \\result === (rs[start + 1].version !== undefined ? rs[start + 1].version : "")
  let i = start;
  if (rs[i].version !== undefined) {
    i = i + 1;
    const next = rs[i].version;
    return next !== undefined ? next : "";
  }
  const next = rs[start + 1].version;
  return next !== undefined ? next : "";
}

export function invalidateOnElemAssign(rs: R[]): string {
  //@ ensures \\result === ""
  if (rs.length > 0 && rs[0].version !== undefined) {
    rs[0] = { version: undefined };
    const v = rs[0].version;
    return v !== undefined ? v : "";
  }
  return "";
}

export function invalidateOnShift(rs: R[]): string {
  //@ ensures rs.length >= 2 && rs[0].version !== undefined ==> \\result === (rs[1].version !== undefined ? rs[1].version : "")
  if (rs.length > 0 && rs[0].version !== undefined) {
    rs.shift();
    if (rs.length > 0) {
      const v = rs[0].version;
      return v !== undefined ? v : "";
    }
  }
  return "";
}
`;
  const res = verifyDafny(src);
  assert.equal(res.status, 0, `${res.dafny}\n${res.output}`);
  // Post-mutation reads must NOT use a stale `.value` unwrap.
  const bodyOf = (name: string) => {
    const start = res.dafny.search(new RegExp(`(?:function|method) ${name}\\b`));
    assert.ok(start >= 0, `expected declaration for ${name} in:\n${res.dafny}`);
    const next = res.dafny.indexOf("\n\n", start);
    return next >= 0 ? res.dafny.slice(start, next) : res.dafny.slice(start);
  };
  assert.doesNotMatch(bodyOf("invalidateOnIndexMut"), /rs\[i\]\.version\.value/);
  assert.doesNotMatch(bodyOf("invalidateOnElemAssign"), /rs\[0\]\.version\.value/);
  assert.doesNotMatch(bodyOf("invalidateOnShift"), /rs\[0\]\.version\.value/);
});

test("#483 negative: false spec and unguarded out-of-bounds spec are rejected by Dafny", () => {
  const falseSpec = `
export type R = { version: string | undefined };
export function firstVersion(rs: readonly R[]): string[] {
  //@ ensures rs.length > 0 && rs[0].version !== undefined ==> \\result === ["wrong"]
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [v];
  }
  return [];
}
`;
  const badRes = verifyDafny(falseSpec);
  assert.notEqual(badRes.status, 0, "false ensures must be rejected by Dafny");

  const unguardedOob = `
export type R = { version: string | undefined };
export function firstVersion(rs: readonly R[]): string[] {
  //@ ensures rs[0].version !== undefined ==> \\result === [rs[0].version]
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [v];
  }
  return [];
}
`;
  const oobRes = verifyDafny(unguardedOob);
  assert.notEqual(oobRes.status, 0, "unguarded rs[0] must be rejected by Dafny");
});
