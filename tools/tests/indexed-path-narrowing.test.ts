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

// Requires threading across indexed paths, map membership conjunctions, and \\result indexed paths
export function requiresAndResultIndexed(rs: readonly R[]): R[] {
  //@ requires rs.length > 0 && rs[0].version !== undefined
  //@ requires rs[0].version.length > 0
  //@ ensures \\result.length > 0 && \\result[0].version !== undefined ==> \\result[0].version.length > 0
  return [rs[0]];
}

export function requiresMapAndField(m: Record<string, R>, k: string): string[] {
  //@ requires k in m && m[k].version !== undefined
  //@ requires m[k].version.length > 0
  //@ ensures m[k].version !== undefined ==> \\result === [m[k].version]
  const v = m[k].version;
  if (v !== undefined) return [v];
  return [];
}
`;
  const res = verifyDafny(src);
  assert.equal(res.status, 0, `${res.dafny}\n${res.output}`);
});

test("#483: spec negated ternary and quantifier shadowing on indexed paths", () => {
  const src = `
export type R = { version: string | undefined };

export function negatedTernarySpec(rs: readonly R[]): string[] {
  //@ ensures \\result === (rs.length === 0 || rs[0].version === undefined ? [] : [rs[0].version])
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [v];
  }
  return [];
}

export function quantShadowing(rs: readonly R[], i: number): boolean {
  //@ requires 0 <= i && i < rs.length && rs[i].version !== undefined
  //@ ensures \\result ==> forall(i, 0 <= i && i < rs.length ==> rs[i].version === undefined || rs[i].version.length >= 0)
  return true;
}
`;
  const res = verifyDafny(src);
  assert.equal(res.status, 0, `${res.dafny}\n${res.output}`);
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

test("folded sentinel comparisons preserve the operand's obligations", () => {
  // The property access needs an element even if a bare xs[0] can observe a miss.
  for (const src of [
    "export function f(xs: string[]): boolean { return xs[0].length === undefined; }",
    "type Box = { n: number | null };\nexport function f(xs: Box[]): boolean { return undefined === xs[0].n; }",
    "//@ ensures xs[0].length !== undefined\nexport function f(xs: string[]): number { return xs.length; }",
  ]) {
    const res = verifyDafny(src);
    assert.notEqual(res.status, 0, src);
    assert.match(res.output, /index out of range/, src + "\n" + res.output);
  }

  const call = verifyDafny(`
    //@ requires x > 0
    export function positive(x: number): number { return x; }
    export function f(): boolean { return positive(0) != null; }
  `);
  assert.notEqual(call.status, 0, call.output);
  assert.match(call.output, /precondition could not be proved/, call.output);

  const guarded = verifyDafny(`
    //@ ensures \\result === false
    export function f(xs: string[]): boolean {
      return xs.length > 0 && xs[0].length === undefined;
    }
  `);
  assert.equal(guarded.status, 0, guarded.output);
});

test("null-typed ?? and ?. preserve obligations and reject arbitrary void", () => {
  const nullBox = "type NullBox = { n: null };\n";
  for (const src of [
    `${nullBox}export function f(xs: readonly NullBox[]): number {\n  //@ ensures \\result === 42\n  return xs[0].n ?? 42;\n}`,
    `${nullBox}export function f(xs: readonly NullBox[]): string {\n  //@ ensures \\result === "ok"\n  return xs[0].n?.[0] ?? "ok";\n}`,
    `${nullBox}export function f(xs: readonly NullBox[]): string | undefined {\n  return xs[0].n?.[0];\n}`,
    `${nullBox}export function f(xs: readonly NullBox[]): string | null | undefined {\n  return xs[0].n?.[0];\n}`,
    `${nullBox}export function f(xs: readonly NullBox[]): boolean {\n  //@ ensures \\result === false\n  if (xs[0].n?.[0]) return true;\n  return false;\n}`,
    `${nullBox}export function f(xs: readonly NullBox[]): boolean {\n  //@ ensures \\result === true\n  return xs[0].n?.[0] === undefined;\n}`,
    `${nullBox}export function f(xs: readonly NullBox[]): boolean {\n  //@ ensures \\result === true\n  return xs[0].n === null;\n}`,
    `${nullBox}export function f(xs: readonly NullBox[]): boolean {\n  //@ ensures \\result === false\n  return xs[0].n === undefined;\n}`,
    `export function f(xs: readonly null[]): number {\n  //@ ensures \\result === 42\n  return xs[0] ?? 42;\n}`,
  ]) {
    const res = verifyDafny(src);
    assert.notEqual(res.status, 0, src);
    assert.match(res.output, /index out of range/, src + "\n" + res.output);
  }

  const div0 = verifyDafny(`
    type NullBox = { n: null };
    export function f(xs: readonly NullBox[], d: number): number {
      //@ requires xs.length > 2 && d >= 0
      return xs[Math.trunc(1 / d)].n ?? 42;
    }
  `);
  assert.notEqual(div0.status, 0, div0.output);
  assert.match(div0.output, /requires b != 0/, div0.output);

  for (const [ret, body] of [
    ["number", "return posNull(0, b) ?? 42;"],
    ["string", 'return posNull(0, b)?.[0] ?? "ok";'],
  ] as const) {
    const req = verifyDafny(`
      type NullBox = { n: null };
      //@ requires x > 0
      export function posNull(x: number, b: NullBox): null { return b.n; }
      export function f(b: NullBox): ${ret} {
        ${body}
      }
    `);
    assert.notEqual(req.status, 0, body + "\n" + req.output);
    assert.match(req.output, /precondition could not be proved/, body + "\n" + req.output);
  }

  // Arbitrary void expressions must fail closed (TS allows () => T to inhabit () => void).
  for (const [ret, body] of [
    ["number", "return check(0) ?? 42;"],
    ["string", 'return check(0)?.[0] ?? "ok";'],
  ] as const) {
    assert.throws(
      () => compileAndCheck(`
        //@ requires x > 0
        export function check(x: number): void {}
        export function f(): ${ret} { ${body} }
      `),
      /nullish|optChain/,
      body,
    );
  }

  const guarded = verifyDafny(`
    type NullBox = { n: null };
    export function helper(xs: number[]): number {
      xs.push(1);
      return xs.length;
    }
    export function nullishOk(xs: readonly NullBox[]): number {
      //@ requires xs.length > 0
      //@ ensures \\result === 42
      return xs[0].n ?? 42;
    }
    export function optChainNullishOk(xs: readonly NullBox[]): string {
      //@ requires xs.length > 0
      //@ ensures \\result === "ok"
      return xs[0].n?.[0] ?? "ok";
    }
    export function optChainTernaryOpt(flag: boolean, xs: readonly NullBox[]): string | undefined {
      //@ requires xs.length > 0
      //@ ensures !flag ==> \\result === undefined
      return flag ? "hi" : xs[0].n?.[0];
    }
    export function optChainTernaryNullish(flag: boolean, xs: readonly NullBox[]): string | null | undefined {
      //@ requires xs.length > 0
      //@ ensures !flag ==> \\result === undefined
      return flag ? "hi" : xs[0].n?.[0];
    }
    export function optChainCondOk(xs: readonly NullBox[]): boolean {
      //@ requires xs.length > 0
      //@ ensures \\result === false
      if (xs[0].n?.[0]) return true;
      return false;
    }
    export function nullishImpureOrder(ns: readonly NullBox[], xs: number[]): number {
      //@ requires ns.length > 0
      return ns[0].n ?? helper(xs);
    }
  `);
  assert.equal(guarded.status, 0, guarded.output);
  // In imperative bodies, the LHS check must run before lifting the RHS call.
  assert.match(guarded.dafny, /var i_truthy\d+ := ns\[0\]\.n;\n  var i_t\d+ := helper\(xs\);/, guarded.dafny);
  assert.match(guarded.lean, /let _truthy\d+ := \(ns\[0\]!\)\.n\n    let _t\d+ ← helper xs/, guarded.lean);
  assert.match(guarded.lean, /if \(let _truthy\d+ := \(xs\[0\]!\)\.n; false\) then/, guarded.lean);
});

test("opposite-sentinel Option comparisons and 2-arg array.includes preserve RHS/operand obligations", () => {
  for (const op of ["===", "!=="]) {
    const oob = verifyDafny(`
      export function f(x: number | null, xs: readonly (number | undefined)[]): boolean {
        //@ requires x === null
        //@ ensures \\result === ${op === "!==" ? "true" : "false"}
        return x ${op} xs[0];
      }
    `);
    assert.notEqual(oob.status, 0, op + "\n" + oob.output);
    assert.match(oob.output, /index out of range/, op + "\n" + oob.output);
  }

  const req = verifyDafny(`
    //@ requires n > 0
    export function posOpt(n: number): number | undefined { return n; }
    export function f(x: number | null): boolean {
      //@ requires x === null
      //@ ensures \\result === false
      return x === posOpt(0);
    }
  `);
  assert.notEqual(req.status, 0, req.output);
  assert.match(req.output, /precondition could not be proved/, req.output);

  const guardedOpp = verifyDafny(`
    export function eqGuarded(x: number | null, xs: readonly (number | undefined)[]): boolean {
      //@ requires x === null && xs.length > 0
      //@ ensures \\result === false
      return x === xs[0];
    }
    export function neqGuarded(x: number | null, xs: readonly (number | undefined)[]): boolean {
      //@ requires x === null && xs.length > 0
      //@ ensures \\result === true
      return x !== xs[0];
    }
  `);
  assert.equal(guardedOpp.status, 0, guardedOpp.output);
  assert.match(guardedOpp.lean, /let _cmp\d+ := xs\[0\]!\n  match x with/, guardedOpp.lean);

  const includes2Arg = verifyDafny(`
    export function f(xs: readonly number[]): boolean {
      //@ ensures \\result === false
      return xs.includes(1, -1) === undefined;
    }
  `);
  assert.notEqual(includes2Arg.status, 0, includes2Arg.output);
  assert.match(includes2Arg.output, /lower bound|index out of range|range/, includes2Arg.output);

  const includes2ArgGuarded = verifyDafny(`
    export function f(xs: readonly number[]): boolean {
      //@ requires xs.length > 1
      //@ ensures \\result === false
      return xs.includes(1, 1) === undefined;
    }
  `);
  assert.equal(includes2ArgGuarded.status, 0, includes2ArgGuarded.output);
});
