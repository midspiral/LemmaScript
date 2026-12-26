import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import type { Stmt } from "../src/ir.ts";

const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
const compiledCli = path.join(repoRoot, "tools/dist/lsc.js");

function parse(source: string) {
  const project = new Project({
    compilerOptions: {
      strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
    },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile("nullish_short_circuit.ts", source, { overwrite: true });
  assert.deepEqual(project.getPreEmitDiagnostics().map(d => d.getMessageText()), [], "valid TypeScript");
  return narrowModule(resolveModule(extractModule(sf)));
}

function compileLeanParts(source: string): { types: string; def: string } {
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(parse(source));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return {
    types: optTypes ? emitLeanFile(optTypes) : "",
    def: emitLeanFile(optDef),
  };
}

function compileLean(source: string): string {
  const { types, def } = compileLeanParts(source);
  return [types, def].filter(Boolean).join("\n\n");
}

function compileDafny(source: string): string {
  const { defFile } = transformModuleDafny(parse(source));
  return emitDafnyFile(peepholeModule(defFile, "dafny"));
}

function callDepths(stmts: Stmt[], fnName: string, depth = 0): number[] {
  return stmts.flatMap(s => {
    if (s.kind === "let-bind" && s.value.kind === "doBlock") {
      return callDepths(s.value.body, fnName, depth);
    }
    if ((s.kind === "let-bind" || s.kind === "bind") && s.value.kind === "app" && s.value.fn === fnName) {
      return [depth];
    }
    if (s.kind === "if") {
      return [...callDepths(s.then, fnName, depth + 1), ...callDepths(s.else, fnName, depth + 1)];
    }
    if (s.kind === "match") {
      return s.arms.flatMap(a => callDepths(a.body, fnName, depth + 1));
    }
    return [];
  });
}

const SHARED_SOURCE = `
type Shape = { kind: "a" } | { kind: "b" };
type Box = { shape: Shape };

export function check(v: Shape): Shape {
  //@ requires v.kind === "a"
  let r = v;
  r = v;
  return r;
}

export function checkNullish(v: Shape | null | undefined): Shape | null | undefined {
  let r = v;
  r = v;
  return r;
}

export function checkNum(x: number): number {
  //@ requires x > 0
  let r = x;
  r = x;
  return r;
}

export function checkStr(s: string): string {
  //@ requires s.length > 0
  let r = s;
  r = s;
  return r;
}

export function switchNullishEmpty(v: Shape | null | undefined, backup: Shape): number {
  //@ requires v !== null && v !== undefined
  switch ((v ?? check(backup)).kind) {
    case "a": break;
    case "b": break;
  }
  return 0;
}

export function switchNullishNonEmpty(v: Shape | null | undefined, backup: Shape): number {
  let out = 0;
  switch ((v ?? check(backup)).kind) {
    case "a": out = 1; break;
    case "b": out = 2; break;
  }
  return out;
}

export function assignNullish(v: Shape | null | undefined, backup: Shape): Shape {
  //@ requires v !== null && v !== undefined
  const s = v ?? check(backup);
  return s;
}

export function nestedNullishLeft(a: Shape | null | undefined, b: Shape | null | undefined, backup: Shape): Shape {
  return (a ?? b) ?? check(backup);
}

export function nestedNullishRight(a: Shape | null | undefined, b: Shape | null | undefined, backup: Shape): Shape {
  return a ?? (b ?? check(backup));
}

export function nestedNullishBoth(a: Shape | null | undefined, b: Shape | null | undefined, c: Shape): Shape {
  return (a ?? checkNullish(b)) ?? check(c);
}

export function optChainCoalesce(b: Box | null | undefined, backup: Shape): Shape {
  return b?.shape ?? check(backup);
}

export function nullishOr(v: Shape | null | undefined, backup: Shape): Shape {
  return v || check(backup);
}

export function optOr(v: Shape | undefined, backup: Shape): Shape {
  return v || check(backup);
}

export function nullishNumOr(n: number | null | undefined, backup: number): number {
  return n || checkNum(backup);
}

export function optNumOr(n: number | undefined, backup: number): number {
  return n || checkNum(backup);
}

export function numOr(n: number, backup: number): number {
  return n || checkNum(backup);
}

export function strOr(s: string, backup: string): string {
  return s || checkStr(backup);
}

export function mapOr(m: Map<string, number>, k: string, backup: number): number {
  return m.get(k) || checkNum(backup);
}
`;

for (const [backend, transform] of [["Dafny", transformModuleDafny], ["Lean", transformModuleLean]] as const) {
  test(`${backend} keeps lifted calls guarded once inside ??, ?., and non-boolean ||`, () => {
    const { defFile } = transform(parse(SHARED_SOURCE));
    const opt = peepholeModule(defFile, backend === "Lean" ? "lean" : "dafny");
    const expected: [string, string, number[]][] = [
      ...(backend === "Lean" ? [
        ["switchNullishEmpty", "check", [1]] as [string, string, number[]],
        ["switchNullishNonEmpty", "check", [1]] as [string, string, number[]],
      ] : []),
      ["assignNullish", "check", [1]],
      ["nestedNullishLeft", "check", [1]],
      ["nestedNullishRight", "check", [2]],
      ["nestedNullishBoth", "checkNullish", [1]],
      ["nestedNullishBoth", "check", [1]],
      ["optChainCoalesce", "check", [1]],
      ["nullishOr", "check", [1]],
      ["optOr", "check", [1]],
      ["nullishNumOr", "checkNum", [1]],
      ["optNumOr", "checkNum", [1]],
      ["numOr", "checkNum", [1]],
      ["strOr", "checkStr", [1]],
      ["mapOr", "checkNum", [1]],
    ];
    for (const [methodName, callee, depths] of expected) {
      const method = opt.decls.find(d => d.kind === "method" && d.name === methodName);
      assert.ok(method?.kind === "method", `${backend}: missing method ${methodName}`);
      assert.deepEqual(callDepths(method.body, callee), depths, `${backend}: ${methodName} -> ${callee}`);
    }
  });
}

test("Lean lowers guarded Nullish ?? to Nullish.isValue/get if-branch (no monadic statement match) and imports Nullish", () => {
  const lean = compileLean(`
type Shape = { kind: "a" } | { kind: "b" };

export function check(v: Shape): Shape {
  //@ requires v.kind === "a"
  return v;
}

export function validate(v: Shape | null | undefined, backup: Shape): number {
  //@ requires v !== null && v !== undefined
  switch ((v ?? check(backup)).kind) {
    case "a": break;
    case "b": break;
  }
  return 0;
}
`);
  assert.match(lean, /import LemmaScript\.Nullish/, lean);
  assert.match(
    lean,
    /method validate[\s\S]*?if h_v : \(v\)\.isValue = true then\n      let _nul\d+_val := \(v\)\.get h_v\n      _branch\d+ := _nul\d+_val\n    else\n      let _t\d+ ← check backup\n      _branch\d+ := _t\d+\n    return 0/,
    lean,
  );
  assert.doesNotMatch(lean, /\n\s+match v with\n/, lean);
});

test("Lean binds complex ?? and ?.?? scrutinees once and guards lifted calls inside nullish optChain", () => {
  const lean = compileLean(`
type Shape = { kind: "a" } | { kind: "b" };
type Box = { shape: Shape; items: Shape[] };

export function check(v: Shape): Shape {
  //@ requires v.kind === "a"
  let r = v;
  r = v;
  return r;
}

export function optChainCoalesce(b: Box | null | undefined, backup: Shape): Shape {
  return b?.shape ?? check(backup);
}

export function optChainMap(b: Box | null | undefined): Shape[] | undefined {
  let k = 0;
  k = 1;
  return b?.items.map(x => check(x));
}
`);
  // Scrutinee of `b?.shape ?? check(backup)` is bound once before `if h__scrut...`.
  assert.match(lean, /let _scrut\d+ : Option Shape := \(match b with/, lean);
  assert.match(lean, /if h__scrut\d+ : \(_scrut\d+\)\.isSome = true then/, lean);
  // Lifted `mapM` inside `b?.items.map(...)` stays under `if h_b : (b).isValue = true` with binder in scope.
  assert.match(
    lean,
    /if h_b : \(b\)\.isValue = true then\n      let (_nul\d+_val) := \(b\)\.get h_b\n      let _t\d+ ← \1\.items\.mapM/,
    lean,
  );
});

test("pure nullish ?? without lifted calls keeps expression-level match (no branch temp)", () => {
  const lean = compileLean(`
type Shape = { kind: "a" } | { kind: "b" };

export function fallback(v: Shape | null | undefined, backup: Shape): Shape {
  let k = 0;
  k = 1;
  return v ?? backup;
}
`);
  assert.doesNotMatch(lean, /_branch/, lean);
  assert.match(lean, /return \(match v with \| \.value/, lean);

  const dfy = compileDafny(`
type Shape = { kind: "a" } | { kind: "b" };

export function fallback(v: Shape | null | undefined, backup: Shape): Shape {
  let k = 0;
  k = 1;
  return v ?? backup;
}
`);
  assert.doesNotMatch(dfy, /_branch/, dfy);
});

test("signed int || nat-typed or optional-nat fallback widens branch temp to Int/int on both backends", () => {
  const src = `
export function choose(b: boolean): boolean {
  let r = b;
  r = b;
  return r;
}

export function signedOr(x: number, b: boolean): number {
  return x || (choose(b) ? 1 : 2);
}

export function signedOrOpt(x: number, b: boolean): number | undefined {
  return x || (choose(b) ? 1 : undefined);
}

export function signedOrNestedOpt(x: number, b: boolean): number | undefined {
  return x || (b ? (choose(b) ? 1 : 2) : undefined);
}

export function signedOrOptLen(x: number, b: boolean, xs: number[]): number | undefined {
  return x || (choose(b) ? xs.length : undefined);
}
`;
  const lean = compileLean(src);
  assert.match(lean, /let mut _branch\d+ : Int := \(default : Int\)/, lean);
  assert.match(lean, /let mut _branch\d+ : Option Int := \(default : Option Int\)/, lean);
  assert.doesNotMatch(lean, /let mut _branch\d+ : (?:Option )?Nat\b/, lean);

  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const workDir = mkdtempSync(path.join(tmpdir(), "lsc-signed-or-lean-"));
    try {
      const defBody = lean
        .replace(/^\/-[\s\S]*?-\/\n?/gm, "")
        .replace(/^import .*\n/gm, "")
        .replace(/^set_option velvet.*\n/gm, "")
        .replace(/^method (\w+)(.*?) returns \([^:]+ : ([^\n]+)\)\n  do$/gm, "def $1$2 : Id ($3) := do");
      const leanCheck = path.join(workDir, "SignedOrCheck.lean");
      writeFileSync(leanCheck, defBody);
      const res = spawnSync("lean", [leanCheck], { encoding: "utf8", timeout: 60_000 });
      assert.equal(res.status, 0, `Lean signed || optional-nat check failed:\n${defBody}\n${res.stdout}\n${res.stderr}`);
    } finally {
      rmSync(workDir, { recursive: true, force: true });
    }
  }

  const dfy = compileDafny(src);
  assert.match(dfy, /var i_branch\d+: int := \*/, dfy);
  assert.match(dfy, /var i_branch\d+: Option<int> := \*/, dfy);
  assert.doesNotMatch(dfy, /var i_branch\d+: (?:Option<)?nat/, dfy);
});

test("numeric join rejects mixing number and bigint across ||, ??, and ?:", () => {
  const mixedCases = [
    `export function isSafe(x: number, b: boolean): boolean {
      //@ requires x === 0
      //@ ensures \\result === true
      return Number.isSafeInteger((x || (b ? 1n : undefined)) ?? 2n);
    }`,
    `export function orMixed(x: number): number | bigint { return x || 1n; }`,
    `export function nullishMixed(x: number | undefined): number | bigint { return x ?? 2n; }`,
    `export function condMixed(b: boolean): number | bigint { return b ? 1 : 2n; }`,
  ];
  for (const src of mixedCases) {
    assert.throws(() => parse(src), /conflates number and bigint/, src);
  }
  // Pure bigint fallback still resolves and keeps bigint semantics for Number.isSafeInteger.
  const pureBigIntSrc = `
export function isSafeBig(x: bigint, b: boolean): boolean {
  return Number.isSafeInteger((x || (b ? 1n : undefined)) ?? 2n);
}
`;
  const { typesFile, defFile } = transformModuleDafny(parse(pureBigIntSrc));
  const pureBigIntDafny = emitDafnyFile(peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny"));
  assert.match(pureBigIntDafny, /function isSafeBig[\s\S]*?false/, pureBigIntDafny);
  assert.doesNotMatch(pureBigIntDafny, /9007199254740991/, pureBigIntDafny);
  const pureBigIntLean = compileLean(pureBigIntSrc);
  assert.match(pureBigIntLean, /def isSafeBig[\s\S]*?false/, pureBigIntLean);
  assert.doesNotMatch(pureBigIntLean, /9007199254740991/, pureBigIntLean);
});

test("Dafny switch on Array.isArray ternary keeps destructor inside ArrayBranch arm", () => {
  const dfy = compileDafny(`
export function label(xs: number[]): string {
  return xs.length > 0 ? "arr" : "empty";
}

export function dispatch(x: number[] | string): number {
  switch (Array.isArray(x) ? label(x) : "text") {
    case "arr": return 1;
    default: return 0;
  }
}
`);
  assert.doesNotMatch(dfy, /label_\(x\.arr\)/, dfy);
  assert.match(dfy, /case ArrayBranch\(i_x_arr\) => label_\(i_x_arr\)/, dfy);
});

test("Lean opaque payload in nullish ?? binds locally with let ← (do …) without adding Inhabited", () => {
  const { types, def } = compileLeanParts(`
export function check(t: Date): Date {
  let r = t;
  r = t;
  return r;
}

export function fallback(x: Date | null | undefined, t: Date): Date {
  return x ?? check(t);
}

export function nested(a: Date | null | undefined, b: Date | null | undefined, t: Date): Date {
  return a ?? (b ?? check(t));
}
`);
  assert.match(types, /^opaque Date : Type$/m, types);
  assert.doesNotMatch(types, /Inhabited Date/, types);
  assert.doesNotMatch(def, /\(default : Date\)/, def);
  assert.match(def, /let _branch\d+ ← \(do\n\s+if h_x : \(x\)\.isValue = true then/, def);
  assert.match(def, /method nested[\s\S]*?let _branch\d+ ← \(do[\s\S]*?let _branch\d+ ← \(do/, def);

  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const workDir = mkdtempSync(path.join(tmpdir(), "lsc-nullish-opaque-lean-"));
    try {
      mkdirSync(path.join(workDir, "LemmaScript"), { recursive: true });
      writeFileSync(
        path.join(workDir, "LemmaScript", "Nullish.lean"),
        readFileSync(new URL("../../LemmaScript/Nullish.lean", import.meta.url)),
      );
      const env = { ...process.env, LEAN_PATH: workDir };
      const helper = spawnSync(
        "lean",
        ["--root", workDir, "-o", path.join(workDir, "LemmaScript", "Nullish.olean"), path.join(workDir, "LemmaScript", "Nullish.lean")],
        { env, encoding: "utf8", timeout: 60_000 },
      );
      assert.equal(helper.status, 0, `Nullish.lean failed:\n${helper.stdout}\n${helper.stderr}`);

      const typesBody = types
        .replace(/^\/-[\s\S]*?-\/\n?/gm, "")
        .replace(/^import .*\n/gm, "");
      const defBody = def
        .replace(/^\/-[\s\S]*?-\/\n?/gm, "")
        .replace(/^import .*\n/gm, "")
        .replace(/^set_option velvet.*\n/gm, "")
        .replace(/^method (\w+)(.*?) returns \([^:]+ : ([^\n]+)\)\n  do$/gm, "def $1$2 : Id ($3) := do");
      const leanCheck = path.join(workDir, "OpaqueCheck.lean");
      writeFileSync(
        leanCheck,
        `import LemmaScript.Nullish\n\n${typesBody}\n\n${defBody}\n`,
      );
      const res = spawnSync("lean", ["--root", workDir, leanCheck], { env, encoding: "utf8", timeout: 60_000 });
      assert.equal(res.status, 0, `Lean opaque Date do-block check failed:\n${defBody}\n${res.stdout}\n${res.stderr}`);

      // Confirm the model did NOT gain a spurious Inhabited Date instance.
      const inhabCheck = path.join(workDir, "NoInhabitedCheck.lean");
      writeFileSync(
        inhabCheck,
        `import LemmaScript.Nullish\n\n${typesBody}\n\n#check (inferInstance : Inhabited Date)\n`,
      );
      const inhabRes = spawnSync("lean", ["--root", workDir, inhabCheck], { env, encoding: "utf8", timeout: 60_000 });
      assert.notEqual(inhabRes.status, 0, `opaque Date must NOT have an Inhabited instance:\n${inhabRes.stdout}\n${inhabRes.stderr}`);
    } finally {
      rmSync(workDir, { recursive: true, force: true });
    }
  }
});

test("Dafny verifies guarded nullish ??, ||, signed || nat/opt, and Array.isArray switch; rejects unguarded ?? and binder-capture false postconditions", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-nullish-sc-dafny-"));
  try {
    const goodFile = path.join(workDir, "good.ts");
    writeFileSync(goodFile, `
//@ backend dafny
type Shape = { kind: "a" } | { kind: "b" };

export function checkPure(v: Shape): Shape {
  //@ verify
  //@ requires v.kind === "a"
  return v;
}

export function check(v: Shape): Shape {
  //@ verify
  //@ requires v.kind === "a"
  let r = v;
  r = v;
  return r;
}

export function checkNum(x: number): number {
  //@ verify
  //@ requires x > 0
  let r = x;
  r = x;
  return r;
}

export function choose(b: boolean): boolean {
  //@ verify
  let r = b;
  r = b;
  return r;
}

export function size(n: number): number {
  //@ verify
  //@ ensures \\result === n
  let r = n;
  r = n;
  return r;
}

export function label(xs: number[]): string {
  //@ verify
  return xs.length > 0 ? "arr" : "empty";
}

export function guardedSwitch(v: Shape | null | undefined, backup: Shape): number {
  //@ verify
  //@ requires v !== null && v !== undefined
  switch ((v ?? checkPure(backup)).kind) {
    case "a": break;
    case "b": break;
  }
  return 0;
}

export function guardedAssign(v: Shape | null | undefined, backup: Shape): Shape {
  //@ verify
  //@ requires v !== null && v !== undefined
  const s = v ?? check(backup);
  return s;
}

export function guardedFallback(v: Shape | null | undefined, backup: Shape): Shape {
  //@ verify
  //@ requires v == null ==> backup.kind === "a"
  return v ?? check(backup);
}

export function guardedNullishOr(n: number | null | undefined, backup: number): number {
  //@ verify
  //@ requires n !== null && n !== undefined && n !== 0
  return n || checkNum(backup);
}

export function signedOrNat(x: number, b: boolean): number {
  //@ verify
  //@ ensures x < 0 ==> \\result === x
  return x || (choose(b) ? 1 : 2);
}

export function signedOrOptNat(x: number, b: boolean): number | undefined {
  //@ verify
  //@ ensures x < 0 ==> \\result === x
  return x || (choose(b) ? 1 : undefined);
}

export function signedOrNestedOptNat(x: number, b: boolean): number | undefined {
  //@ verify
  //@ ensures x < 0 ==> \\result === x
  return x || (b ? (choose(b) ? 1 : 2) : undefined);
}

export function dispatchArraySwitch(x: number[] | string): number {
  //@ verify
  switch (Array.isArray(x) ? label(x) : "text") {
    case "arr": return 1;
    default: return 0;
  }
}

export function nestedOptChainTrue(a: number[] | undefined, b: number[] | null | undefined): boolean | undefined {
  //@ verify
  //@ requires a !== undefined && a.length === 2 && a[0] === 1 && a[1] === 1
  //@ requires b !== null && b !== undefined && b.length === 1 && b[0] === 1
  //@ ensures \\result === false
  let k = 1;
  k = 1;
  return a?.includes(b?.includes(size(a.length)) ? k : 0);
}

export function nul0NarrowTrue(nul0: number[] | undefined, b: number[] | null | undefined): boolean | undefined {
  //@ verify
  //@ requires nul0 !== undefined && nul0.length === 1 && nul0[0] === 1
  //@ requires b !== null && b !== undefined && b.length === 2 && b[0] === 2 && b[1] === 3
  //@ ensures \\result === false
  let result: boolean | undefined = undefined;
  if (nul0 !== undefined) {
    result = b?.includes(size(nul0.length));
  }
  return result;
}
`);
    const goodRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", goodFile], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 120_000,
    });
    assert.equal(goodRes.status, 0, `guarded Dafny verification failed:\n${goodRes.stdout}\n${goodRes.stderr}`);

    const badSwitch = path.join(workDir, "bad_switch.ts");
    writeFileSync(badSwitch, `
//@ backend dafny
type Shape = { kind: "a" } | { kind: "b" };

export function check(v: Shape): Shape {
  //@ verify
  //@ requires v.kind === "a"
  let r = v;
  r = v;
  return r;
}

export function unguardedAssign(v: Shape | null | undefined, backup: Shape): Shape {
  //@ verify
  const s = v ?? check(backup);
  return s;
}
`);
    const badRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", badSwitch], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 120_000,
    });
    assert.notEqual(badRes.status, 0, `unguarded Dafny ?? must fail verification:\n${badRes.stdout}\n${badRes.stderr}`);
    assert.doesNotMatch(`${badRes.stdout}\n${badRes.stderr}`, /resolution\/type errors|unresolved identifier|timed out/);

    // P1 soundness regression: nested optional chain binder must NOT shadow outer receiver.
    const badNested = path.join(workDir, "bad_nested.ts");
    writeFileSync(badNested, `
//@ backend dafny
export function size(n: number): number {
  //@ verify
  //@ ensures \\result === n
  let r = n;
  r = n;
  return r;
}

export function nestedOptChainFalse(a: number[] | undefined, b: number[] | null | undefined): boolean | undefined {
  //@ verify
  //@ requires a !== undefined && a.length === 2 && a[0] === 1 && a[1] === 1
  //@ requires b !== null && b !== undefined && b.length === 1 && b[0] === 1
  //@ ensures \\result === true
  let k = 1;
  k = 1;
  return a?.includes(b?.includes(size(a.length)) ? k : 0);
}
`);
    const badNestedRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", badNested], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 120_000,
    });
    assert.notEqual(badNestedRes.status, 0, `false nested optChain postcondition MUST be rejected:\n${badNestedRes.stdout}\n${badNestedRes.stderr}`);
    assert.doesNotMatch(`${badNestedRes.stdout}\n${badNestedRes.stderr}`, /resolution\/type errors|unresolved identifier|timed out/);

    // P1 soundness regression: variable named `nul0` narrowed to `_nul0_val` must NOT be shadowed.
    const badNul0 = path.join(workDir, "bad_nul0.ts");
    writeFileSync(badNul0, `
//@ backend dafny
export function size(n: number): number {
  //@ verify
  //@ ensures \\result === n
  let r = n;
  r = n;
  return r;
}

export function nul0NarrowFalse(nul0: number[] | undefined, b: number[] | null | undefined): boolean | undefined {
  //@ verify
  //@ requires nul0 !== undefined && nul0.length === 1 && nul0[0] === 1
  //@ requires b !== null && b !== undefined && b.length === 2 && b[0] === 2 && b[1] === 3
  //@ ensures \\result === true
  let result: boolean | undefined = undefined;
  if (nul0 !== undefined) {
    result = b?.includes(size(nul0.length));
  }
  return result;
}
`);
    const badNul0Res = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", badNul0], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 120_000,
    });
    assert.notEqual(badNul0Res.status, 0, `false nul0 narrowed optChain postcondition MUST be rejected:\n${badNul0Res.stdout}\n${badNul0Res.stderr}`);
    assert.doesNotMatch(`${badNul0Res.stdout}\n${badNul0Res.stderr}`, /resolution\/type errors|unresolved identifier|timed out/);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});
