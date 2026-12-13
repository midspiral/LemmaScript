import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
const compiledCli = path.join(repoRoot, "tools/dist/lsc.js");

function runLscDafny(workDir: string, name: string, src: string) {
  const f = path.join(workDir, name);
  writeFileSync(f, src);
  const res = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", f], {
    cwd: repoRoot,
    encoding: "utf8",
    env: { ...process.env, LSC_RUN_LOG: "false" },
    timeout: 120_000,
  });
  const dfyPath = path.join(workDir, name.replace(/\.ts$/, ".dfy"));
  let dfy = "";
  try {
    dfy = readFileSync(dfyPath, "utf8");
  } catch {
    // Failed before emitting Dafny (expected for resolve-time rejections)
  }
  return { res, dfy, output: `${res.stdout}\n${res.stderr}` };
}

test("issue #498: Set literal mixing null and undefined rejects false ensures and verifies exact size", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-fix-498-lit-"));
  try {
    // 1. Exact repro from #498 MUST fail at the postcondition (not resolve/typecheck).
    const bad = runLscDafny(workDir, "repro_false.ts", [
      "//@ backend dafny",
      "export function f(x: string | undefined): boolean {",
      "  //@ verify",
      "  //@ ensures \\result === true",
      "  return new Set([x, null, undefined]).size <= 2;",
      "}",
    ].join("\n"));
    assert.notEqual(bad.res.status, 0, `false ensures unexpectedly passed:\n${bad.output}`);
    assert.match(bad.output, /a postcondition could not be proved/,
      `expected Dafny postcondition failure, got:\n${bad.output}`);
    assert.match(bad.dfy, /Nullish\.Null/, `expected Nullish.Null in emitted Set literal:\n${bad.dfy}`);
    assert.match(bad.dfy, /Nullish\.Undefined/, `expected Nullish.Undefined in emitted Set literal:\n${bad.dfy}`);

    // 2. Positive suite: exact Set size (2 when x === undefined, 3 when x is a string),
    //    mixed Option<T> / bare T / partial Nullish / type aliases, and valid Nullish setFromArray.
    const good = runLscDafny(workDir, "set_nullish_good.ts", [
      "//@ backend dafny",
      "type MaybeStr = string | null | undefined;",
      "type N = null;",
      "type U = undefined;",
      "type IndirectNullish = string | N | U;",
      "type Maybe<T> = T | undefined;",
      "type Row = { a: number; b: number };",
      "",
      "export function exactSize(x: string | undefined): number {",
      "  //@ verify",
      "  //@ ensures x === undefined ==> \\result === 2",
      "  //@ ensures x !== undefined ==> \\result === 3",
      "  return new Set([x, null, undefined]).size;",
      "}",
      "",
      "export function exactSizeNullOpt(y: string | null): number {",
      "  //@ verify",
      "  //@ ensures y === null ==> \\result === 2",
      "  //@ ensures y !== null ==> \\result === 3",
      "  return new Set([y, null, undefined]).size;",
      "}",
      "",
      "export function aliasElemType(x: string | undefined): number {",
      "  //@ verify",
      "  //@ ensures x === undefined ==> \\result === 2",
      "  //@ ensures x !== undefined ==> \\result === 3",
      "  return new Set<MaybeStr>([x, null, undefined]).size;",
      "}",
      "",
      "export function indirectAliasElemType(x: string | undefined): number {",
      "  //@ verify",
      "  //@ ensures x === undefined ==> \\result === 2",
      "  //@ ensures x !== undefined ==> \\result === 3",
      "  return new Set<IndirectNullish>([x, null, undefined]).size;",
      "}",
      "",
      "export function genericAliasSet(x: string | undefined): number {",
      "  //@ verify",
      "  //@ ensures x === undefined ==> \\result === 1",
      "  //@ ensures x !== undefined ==> \\result === 2",
      "  const s: Set<Maybe<string>> = new Set<Maybe<string>>([x, undefined]);",
      "  return s.size;",
      "}",
      "",
      "export function cloneNullishSet(s: Set<string | null | undefined>): boolean {",
      "  //@ verify",
      "  //@ requires s.has(undefined) && !s.has(null)",
      "  //@ ensures \\result === false",
      "  return new Set(s).has(null);",
      "}",
      "",
      "export function keyofRowSet(): number {",
      "  //@ verify",
      "  //@ ensures \\result === 1",
      "  return new Set<keyof Row>([\"a\", \"a\"]).size;",
      "}",
      "",
      "export function keyofRowNullishSet(k: \"a\" | \"b\" | undefined): number {",
      "  //@ verify",
      "  //@ ensures k === undefined ==> \\result === 2",
      "  //@ ensures k !== undefined ==> \\result === 3",
      "  return new Set<keyof Row | null | undefined>([k, null, undefined]).size;",
      "}",
      "",
      "export function mixedOptAndBare(x: string | undefined, y: string | null): number {",
      "  //@ verify",
      "  //@ requires x === undefined && y === null",
      "  //@ ensures \\result === 3",
      "  return new Set([x, y, \"a\", null, undefined]).size;",
      "}",
      "",
      "export function partialNullishElem(z: string | null | undefined): number {",
      "  //@ verify",
      "  //@ ensures z === null ==> \\result === 0",
      "  //@ ensures z === undefined ==> \\result === 2",
      "  //@ ensures z !== null && z !== undefined ==> \\result === 3",
      "  if (z === null) return 0;",
      "  return new Set([z, null, undefined]).size;",
      "}",
      "",
      "export function fromNullishArray(xs: (string | null | undefined)[]): boolean {",
      "  //@ verify",
      "  //@ requires xs.length === 1 && xs[0] === undefined",
      "  //@ ensures \\result === false",
      "  return new Set(xs).has(null);",
      "}",
    ].join("\n"));
    assert.equal(good.res.status, 0, `valid Nullish Set suite failed:\n${good.output}`);

    // 3. Single-sentinel Set<string | undefined> stays on Option<string> (no Nullish emitted).
    const optOnly = runLscDafny(workDir, "set_opt_only.ts", [
      "//@ backend dafny",
      "export function optSetSize(x: string | undefined): number {",
      "  //@ verify",
      "  //@ ensures x === undefined ==> \\result === 2",
      "  //@ ensures x === \"a\" ==> \\result === 2",
      "  //@ ensures x !== undefined && x !== \"a\" ==> \\result === 3",
      "  return new Set([x, \"a\", undefined]).size;",
      "}",
    ].join("\n"));
    assert.equal(optOnly.res.status, 0, `single-sentinel Option Set failed:\n${optOnly.output}`);
    assert.doesNotMatch(optOnly.dfy, /datatype Nullish/,
      `single-sentinel Set<T | undefined> should not emit Nullish:\n${optOnly.dfy}`);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("issue #498: setFromArray rejects whole-array widening into Nullish Set", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-fix-498-widen-"));
  try {
    const cases: Array<[string, string, RegExp]> = [
      [
        "explicit_undef_to_nullish.ts",
        [
          "//@ backend dafny",
          "export function f(xs: (string | undefined)[]): boolean {",
          "  //@ verify",
          "  //@ requires xs.length === 1 && xs[0] === undefined",
          "  //@ ensures \\result === true",
          "  return new Set<string | null | undefined>(xs).has(null);",
          "}",
        ].join("\n"),
        /Cannot widen array into new Set.*conflates null and undefined/,
      ],
      [
        "explicit_null_to_nullish.ts",
        [
          "//@ backend dafny",
          "export function f(xs: (string | null)[]): boolean {",
          "  //@ verify",
          "  //@ requires xs.length === 1 && xs[0] === null",
          "  //@ ensures \\result === true",
          "  return new Set<string | null | undefined>(xs).has(undefined);",
          "}",
        ].join("\n"),
        /Cannot widen array into new Set.*conflates null and undefined/,
      ],
      [
        "alias_undef_to_nullish.ts",
        [
          "//@ backend dafny",
          "type MaybeStr = string | null | undefined;",
          "export function f(xs: (string | undefined)[]): boolean {",
          "  //@ verify",
          "  //@ requires xs.length === 1 && xs[0] === undefined",
          "  //@ ensures \\result === true",
          "  return new Set<MaybeStr>(xs).has(null);",
          "}",
        ].join("\n"),
        /Cannot widen array into new Set.*conflates null and undefined/,
      ],
      [
        "plain_array_to_nullish.ts",
        [
          "//@ backend dafny",
          "export function f(xs: string[]): Set<string | null | undefined> {",
          "  //@ verify",
          "  return new Set<string | null | undefined>(xs);",
          "}",
        ].join("\n"),
        /Cannot widen .* into Set<.*> without converting elements to Nullish/,
      ],
      [
        "contextual_readonly_to_nullish.ts",
        [
          "//@ backend dafny",
          "export function f(xs: (string | undefined)[]): boolean {",
          "  //@ verify",
          "  //@ requires xs.length === 1 && xs[0] === undefined",
          "  //@ ensures \\result === true",
          "  const s: ReadonlySet<string | null | undefined> = new Set(xs);",
          "  return s.has(null);",
          "}",
        ].join("\n"),
        /expecting element type to be assignable/,
      ],
    ];

    for (const [name, src, pattern] of cases) {
      const { res, output } = runLscDafny(workDir, name, src);
      assert.notEqual(res.status, 0, `${name} unexpectedly succeeded:\n${output}`);
      assert.match(output, pattern, `${name}: expected ${pattern}, got:\n${output}`);
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("issue #498: null/void coercion to Nullish preserves evaluation and call preconditions", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-fix-498-eval-"));
  try {
    // 1. Null-returning call with precondition x > 0 MUST fail when caller has unrestricted x.
    const badNull = runLscDafny(workDir, "call_precond_null_bad.ts", [
      "//@ backend dafny",
      "export function needsPositive(x: number, n: null): null {",
      "  //@ verify",
      "  //@ requires x > 0",
      "  return n;",
      "}",
      "export function callerBad(x: number, s: string | undefined, n: null): number {",
      "  //@ verify",
      "  return new Set([s, needsPositive(x, n), undefined]).size;",
      "}",
    ].join("\n"));
    assert.notEqual(badNull.res.status, 0, `unrestricted caller unexpectedly verified:\n${badNull.output}`);
    assert.match(badNull.output, /function precondition could not be proved/,
      `expected precondition failure for needsPositive, got:\n${badNull.output}`);

    // 2. Same call inside a conditional arm MUST still discharge its precondition.
    const badCond = runLscDafny(workDir, "call_precond_cond_bad.ts", [
      "//@ backend dafny",
      "export function needsPositive(x: number, n: null): null {",
      "  //@ verify",
      "  //@ requires x > 0",
      "  return n;",
      "}",
      "export function callerBad(flag: boolean, x: number, s: string | undefined, n: null): number {",
      "  //@ verify",
      "  return new Set([s, flag ? needsPositive(x, n) : null, undefined]).size;",
      "}",
    ].join("\n"));
    assert.notEqual(badCond.res.status, 0, `unrestricted conditional caller unexpectedly verified:\n${badCond.output}`);
    assert.match(badCond.output, /function precondition could not be proved/,
      `expected precondition failure in conditional arm, got:\n${badCond.output}`);

    // 3. Void/undefined-returning call with precondition MUST also fail when unrestricted.
    const badUndef = runLscDafny(workDir, "call_precond_undef_bad.ts", [
      "//@ backend dafny",
      "export function needsPositiveUndef(x: number, u: undefined): undefined {",
      "  //@ verify",
      "  //@ requires x > 0",
      "  return u;",
      "}",
      "export function callerBad(x: number, s: string | null, u: undefined): number {",
      "  //@ verify",
      "  return new Set([s, null, needsPositiveUndef(x, u)]).size;",
      "}",
    ].join("\n"));
    assert.notEqual(badUndef.res.status, 0, `unrestricted undef caller unexpectedly verified:\n${badUndef.output}`);
    assert.match(badUndef.output, /function precondition could not be proved/,
      `expected precondition failure for needsPositiveUndef, got:\n${badUndef.output}`);

    // 4. With the precondition discharged, both null- and undefined-returning calls verify exact sizes.
    const good = runLscDafny(workDir, "call_precond_good.ts", [
      "//@ backend dafny",
      "export function needsPositive(x: number, n: null): null {",
      "  //@ verify",
      "  //@ requires x > 0",
      "  return n;",
      "}",
      "export function needsPositiveUndef(x: number, u: undefined): undefined {",
      "  //@ verify",
      "  //@ requires x > 0",
      "  return u;",
      "}",
      "export function callerGoodNull(x: number, s: string | undefined, n: null): number {",
      "  //@ verify",
      "  //@ requires x > 0",
      "  //@ ensures s === undefined ==> \\result === 2",
      "  //@ ensures s !== undefined ==> \\result === 3",
      "  return new Set([s, needsPositive(x, n), undefined]).size;",
      "}",
      "export function callerGoodUndef(x: number, s: string | null, u: undefined): number {",
      "  //@ verify",
      "  //@ requires x > 0",
      "  //@ ensures s === null ==> \\result === 2",
      "  //@ ensures s !== null ==> \\result === 3",
      "  return new Set([s, null, needsPositiveUndef(x, u)]).size;",
      "}",
    ].join("\n"));
    assert.equal(good.res.status, 0, `precondition-discharged callers failed:\n${good.output}`);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("issue #498: supported new Map(arr.map(...)) path does not conflate Option and Nullish keys", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-fix-498-map-"));
  try {
    // Widening Option<string> key into Map<Nullish<string>, int> via new Map(arr.map(...))
    // is rejected by Dafny's type checker rather than proving a false contract.
    const bad = runLscDafny(workDir, "map_arr_map_widen.ts", [
      "//@ backend dafny",
      "type Item = { k: string | undefined; v: number };",
      "export function f(arr: Item[]): boolean {",
      "  //@ verify",
      "  //@ requires arr.length === 1 && arr[0].k === undefined",
      "  //@ ensures \\result === true",
      "  let m: Map<string | null | undefined, number> = new Map(arr.map(n => [n.k, n.v]));",
      "  m.set(\"extra\", 0);",
      "  return m.has(null);",
      "}",
    ].join("\n"));
    assert.equal(bad.res.status !== 0, true, `Map arr.map widening unexpectedly verified:\n${bad.output}`);
    assert.match(bad.output, /map update requires domain element to be of type Nullish<string>/,
      `expected Dafny type rejection on Map<Nullish<string>, int>, got:\n${bad.output}`);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("issue #498 review regressions: user __nullToNullish/__voidToNullish, object/unknown Sets, indirect aliases, and Set clone widening", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-fix-498-review-"));
  try {
    // 1. User-defined __nullToNullish / __voidToNullish must NOT be hijacked into Nullish.Null/Undefined.
    const userFnBad = runLscDafny(workDir, "user_null_to_nullish_bad.ts", [
      "//@ backend dafny",
      "export function __nullToNullish(x: string): string | null | undefined {",
      "  //@ verify",
      "  return x;",
      "}",
      "export function caller(x: string): string | null | undefined {",
      "  //@ verify",
      "  //@ ensures \\result === null",
      "  return __nullToNullish(x);",
      "}",
    ].join("\n"));
    assert.notEqual(userFnBad.res.status, 0, `user __nullToNullish falsely verified null:\n${userFnBad.output}`);
    assert.match(userFnBad.output, /a postcondition could not be proved/,
      `expected postcondition failure on user __nullToNullish, got:\n${userFnBad.output}`);

    const userFnGood = runLscDafny(workDir, "user_null_to_nullish_good.ts", [
      "//@ backend dafny",
      "export function __nullToNullish(x: string): string | null | undefined {",
      "  //@ verify",
      "  return x;",
      "}",
      "export function __voidToNullish(x: string): string | null | undefined {",
      "  //@ verify",
      "  return x;",
      "}",
      "export function caller(x: string): boolean {",
      "  //@ verify",
      "  //@ ensures \\result === true",
      "  return __nullToNullish(x) === x && __voidToNullish(x) === x;",
      "}",
    ].join("\n"));
    assert.equal(userFnGood.res.status, 0, `user __nullToNullish/__voidToNullish valid contract failed:\n${userFnGood.output}`);

    // 2. Indirect sentinel aliases (type N = null; type U = undefined; type M = string | N | U)
    //    must reject the false size <= 2 postcondition.
    const indirectBad = runLscDafny(workDir, "indirect_alias_false.ts", [
      "//@ backend dafny",
      "type N = null;",
      "type U = undefined;",
      "type M = string | N | U;",
      "export function f(x: string | undefined): boolean {",
      "  //@ verify",
      "  //@ ensures \\result === true",
      "  return new Set<M>([x, null, undefined]).size <= 2;",
      "}",
    ].join("\n"));
    assert.notEqual(indirectBad.res.status, 0, `indirect alias false ensures unexpectedly verified:\n${indirectBad.output}`);
    assert.match(indirectBad.output, /a postcondition could not be proved/,
      `expected postcondition failure on indirect alias Set, got:\n${indirectBad.output}`);

    // 3. Reject reference-compared objects, unknown Sets, and Set clone widening.
    const rejected: Array<[string, string, RegExp]> = [
      [
        "object_literal_set.ts",
        [
          "//@ backend dafny",
          "export function f(): number {",
          "  //@ verify",
          "  //@ ensures \\result === 3",
          "  return new Set([{ key: 1 }, { key: 1 }, null, undefined]).size;",
          "}",
        ].join("\n"),
        /new Set\(\.\.\.\) requires value-equality elements/,
      ],
      [
        "unknown_set_literal.ts",
        [
          "//@ backend dafny",
          "export function f(x: string | undefined): boolean {",
          "  //@ verify",
          "  //@ ensures \\result === true",
          "  return new Set<unknown>([x, null, undefined]).size <= 2;",
          "}",
        ].join("\n"),
        /new Set\(\.\.\.\) requires value-equality elements/,
      ],
      [
        "set_clone_widen_literal.ts",
        [
          "//@ backend dafny",
          "export function f(x: string | undefined): boolean {",
          "  //@ verify",
          "  //@ ensures \\result === true",
          "  return new Set<string | null | undefined>(new Set([x, undefined])).has(null);",
          "}",
        ].join("\n"),
        /Cannot widen Set into new Set.*conflates null and undefined/,
      ],
      [
        "set_clone_widen_param.ts",
        [
          "//@ backend dafny",
          "export function f(s: Set<string | undefined>): boolean {",
          "  //@ verify",
          "  //@ requires s.has(undefined)",
          "  //@ ensures \\result === true",
          "  return new Set<string | null | undefined>(s).has(null);",
          "}",
        ].join("\n"),
        /Cannot widen Set into new Set.*conflates null and undefined/,
      ],
      [
        "set_clone_unknown.ts",
        [
          "//@ backend dafny",
          "export function f(x: string | undefined): boolean {",
          "  //@ verify",
          "  return new Set<unknown>(new Set([x, undefined])).has(null);",
          "}",
        ].join("\n"),
        /new Set\(\.\.\.\) requires value-equality elements/,
      ],
    ];

    for (const [name, src, pattern] of rejected) {
      const { res, output } = runLscDafny(workDir, name, src);
      assert.notEqual(res.status, 0, `${name} unexpectedly succeeded:\n${output}`);
      assert.match(output, pattern, `${name}: expected ${pattern}, got:\n${output}`);
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("issue #498: strictNullChecks: false rejects conflated inferred Set literal while allowing explicit Nullish Set", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-fix-498-nonstrict-"));
  try {
    writeFileSync(path.join(workDir, "tsconfig.json"), JSON.stringify({
      compilerOptions: {
        strictNullChecks: false,
        target: "ES2022",
      },
    }));

    const bad = runLscDafny(workDir, "repro_nonstrict.ts", [
      "//@ backend dafny",
      "export function f(x: string | undefined): boolean {",
      "  //@ verify",
      "  //@ ensures \\result === true",
      "  return new Set([x, null, undefined]).size <= 2;",
      "}",
    ].join("\n"));
    assert.notEqual(bad.res.status, 0, `strictNullChecks:false repro unexpectedly verified:\n${bad.output}`);
    assert.match(bad.output, /Cannot construct new Set\(\.\.\.\):.*conflates null and undefined/,
      `expected Set conflation rejection under strictNullChecks:false, got:\n${bad.output}`);

    const good = runLscDafny(workDir, "explicit_nullish_nonstrict.ts", [
      "//@ backend dafny",
      "export function exactSize(x: string | undefined): number {",
      "  //@ verify",
      "  //@ ensures x === undefined ==> \\result === 2",
      "  //@ ensures x !== undefined ==> \\result === 3",
      "  return new Set<string | null | undefined>([x, null, undefined]).size;",
      "}",
    ].join("\n"));
    assert.equal(good.res.status, 0, `explicit Nullish Set under strictNullChecks:false failed:\n${good.output}`);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});
