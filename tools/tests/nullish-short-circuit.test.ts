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
import { callDepths } from "./branch-calls.ts";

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

function leanMethodDefsAsId(lean: string): string {
  return lean
    .replace(/^\/-[\s\S]*?-\/\n?/gm, "")
    .replace(/^import .*\n/gm, "")
    .replace(/^set_option velvet.*\n/gm, "")
    .replace(/^method (\w+)(.*?) returns \([^:]+ : ([^\n]+)\)\n  do$/gm, "def $1$2 : Id ($3) := do");
}

function runDafnyCheck(workDir: string, fileName: string, source: string) {
  const filePath = path.join(workDir, fileName);
  writeFileSync(filePath, source);
  return spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", filePath], {
    cwd: repoRoot,
    encoding: "utf8",
    env: { ...process.env, LSC_RUN_LOG: "false" },
    timeout: 120_000,
  });
}

const shapes = (verify = false) => `
type Shape = { kind: "a" } | { kind: "b" };
export function check(v: Shape): Shape {
  ${verify ? "//@ verify" : ""}
  //@ requires v.kind === "a"
  let r = v;
  r = v;
  return r;
}
`;

const SHARED_SOURCE = `
${shapes()}
type Box = { shape: Shape };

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
    /method validate[\s\S]*?if h_v : \(v\)\.isValue = true then\n\s+let (_oc\d+_val) := \(v\)\.get h_v\n\s+return \1\n\s+else\n\s+let (_t\d+) ← check backup\n\s+return \2\)\n\s+return 0/,
    lean,
  );
  assert.doesNotMatch(lean, /\n\s+match v with\n/, lean);
});

test("Lean binds complex ?? and ?.?? scrutinees once and guards lifted calls inside nullish optChain", () => {
  const lean = compileLean(`
${shapes()}
type Box = { shape: Shape; items: Shape[] };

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
    /if h_b : \(b\)\.isValue = true then\n\s+let (_oc\d+_val) := \(b\)\.get h_b\n\s+let _t\d+ ← \1\.items\.mapM/,
    lean,
  );
});

test("pure nullish ?? without lifted calls keeps expression-level match (no branch temp)", () => {
  const src = `
type Shape = { kind: "a" } | { kind: "b" };

export function fallback(v: Shape | null | undefined, backup: Shape): Shape {
  let k = 0;
  k = 1;
  return v ?? backup;
}
`;
  const lean = compileLean(src);
  assert.doesNotMatch(lean, /_branch/, lean);
  assert.match(lean, /return \(match v with \| \.value/, lean);
  const dfy = compileDafny(src);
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

export function signedOrCoalesceNat(x: number, b: boolean): number | undefined {
  return x || ((b ? 1 : undefined) ?? (choose(b) ? 2 : undefined));
}

export function signedCoalesceNestedNat(x: number | undefined, b: boolean): number | undefined {
  return x ?? ((b ? 1 : undefined) ?? (choose(b) ? 2 : undefined));
}

export function condNestedOptNat(b: boolean, c: boolean, d: boolean): number | undefined {
  return c ? (d ? (choose(b) ? 1 : 2) : undefined) : -1;
}
`;
  const lean = compileLean(src);
  assert.match(lean, /let _branch\d+ : Int ← \(do/, lean);
  assert.match(lean, /let _branch\d+ : Option Int ← \(do/, lean);
  assert.match(lean, /Option\.some \(-1\)/, lean);
  assert.doesNotMatch(lean, /Option\.some -1\b/, lean);
  assert.doesNotMatch(lean, /let (?:mut )?_branch\d+ : (?:Option )?Nat\b/, lean);

  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const workDir = mkdtempSync(path.join(tmpdir(), "lsc-signed-or-lean-"));
    try {
      const defBody = leanMethodDefsAsId(lean);
      const leanCheck = path.join(workDir, "SignedOrCheck.lean");
      writeFileSync(leanCheck, defBody);
      const res = spawnSync("lean", [leanCheck], { encoding: "utf8", timeout: 60_000 });
      assert.equal(res.status, 0, `Lean signed || optional-nat check failed:\n${defBody}\n${res.stdout}\n${res.stderr}`);
    } finally {
      rmSync(workDir, { recursive: true, force: true });
    }
  }

  const dfy = compileDafny(src);
  assert.match(dfy, /var i_branch\d+: int;/, dfy);
  assert.match(dfy, /var i_branch\d+: Option<int>;/, dfy);
  assert.doesNotMatch(dfy, /var i_branch\d+:.*:= \*/, dfy);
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

test("Lean handles optional-bool || bool in condition, negated always-truthy call, and earlier call before presence", () => {
  const src = `
export function firstPure(rows: number[][]): number[] {
  //@ requires rows.length > 0
  return rows[0];
}

export function firstImpure(rows: number[][]): number[] {
  //@ requires rows.length > 0
  let r = rows[0];
  r = rows[0];
  return r;
}

export function positivePure(x: number): boolean {
  //@ requires x > 0
  return x > 0;
}

export function positiveImpure(x: number): boolean {
  //@ requires x > 0
  let r = x > 0;
  r = !r;
  return !r;
}

export function condOptBoolOrBoolPure(a: boolean | undefined, b: boolean): number {
  return (a || b) ? 1 : 0;
}

export function condOptBoolOrBoolImpure(a: boolean | undefined, b: boolean): number {
  let k = 0;
  k = 1;
  return (a || b) ? 1 : 0;
}

export function condNestedOptBool(flag: boolean, a: boolean | undefined, b: boolean, c: boolean): number {
  return (flag ? (a || b) : c) ? 1 : 0;
}

export function negOrPure(a: number[] | undefined, rows: number[][]): boolean {
  //@ requires a !== undefined || rows.length > 0
  return !(a || firstPure(rows));
}

export function negOrImpure(a: number[] | undefined, rows: number[][]): boolean {
  //@ requires a !== undefined || rows.length > 0
  return !(a || firstImpure(rows));
}

export function earlierPure(x: number, a: number | undefined): number {
  //@ requires x > 0
  return positivePure(x) && a !== undefined ? a : 0;
}

export function earlierImpure(x: number, a: number | undefined): number {
  //@ requires x > 0
  return positiveImpure(x) && a !== undefined ? a : 0;
}

export function runDirectVoidCb(flag: boolean): boolean {
  //@ requires !flag
  const cb: () => void = () => true;
  return !(flag || cb());
}

export function runStoredVoidCb(flag: boolean): boolean {
  //@ requires !flag
  const cb: () => void = () => true;
  const v = cb();
  return !(flag || v);
}

export function negFlagOrUndef(flag: boolean): boolean {
  return !(flag || undefined);
}

export function doubleNegOptBools(a: boolean | undefined, b: boolean | undefined): boolean {
  return !!(a || b);
}

export function doubleNegOptBoolsImpure(a: boolean | undefined, b: boolean | undefined): boolean {
  let k = 0;
  k = 1;
  return !!(a || b);
}

export function doubleNegFlagAndArr(flag: boolean, xs: number[]): boolean {
  return !!(flag && xs);
}
`;
  const { types, def } = compileLeanParts(src);
  // `(a || b) ? 1 : 0` unwraps `a : Option Bool` and uses computational `||` (not `a || b` or `∨`).
  assert.match(types, /def condOptBoolOrBoolPure[\s\S]*?if \(match a with \| \.some _value => _value \| \.none => false\) \|\| b then/, types);
  assert.match(def, /method condOptBoolOrBoolImpure[\s\S]*?if \(match a with \| \.some _value => _value \| \.none => false\) \|\| b then/, def);
  assert.doesNotMatch(types + def, /\ba\s*(?:\|\||∨)\s*b\b/, types + def);
  // `!!(a || b)` with two optional booleans unwraps both operands with `||`.
  assert.match(types, /def doubleNegOptBools[\s\S]*?\(match a with \| \.some _value => _value \| \.none => false\) \|\| \(match b with \| \.some _value => _value \| \.none => false\)/, types);
  assert.match(def, /method doubleNegOptBoolsImpure[\s\S]*?\(match a with \| \.some _value => _value \| \.none => false\) \|\| \(match b with \| \.some _value => _value \| \.none => false\)/, def);
  // `!!(flag && xs)` preserves `flag` instead of constant-folding to `true`.
  assert.match(types, /def doubleNegFlagAndArr[\s\S]*?flag ∧ true/, types);
  // `() => void` callbacks returning truthy values are never folded to `false`.
  assert.match(types, /def runDirectVoidCb[\s\S]*?¬\(flag ∨ cb \(\)\)/, types);
  assert.match(types, /def runStoredVoidCb[\s\S]*?let v := cb \(\)\n\s*¬\(flag ∨ v\)/, types);
  // Literal `undefined` still folds to `false`.
  assert.match(types, /def negFlagOrUndef[\s\S]*?¬\(flag ∨ false\)/, types);
  // `!(a || firstPure(rows))` preserves `firstPure rows` in a parenthesized inline `let`.
  assert.match(types, /def negOrPure[\s\S]*?\(let _truthy\d+ := firstPure rows; true\)/, types);
  // `!(a || firstImpure(rows))` lifts `firstImpure rows` inside the false branch only.
  assert.match(def, /method negOrImpure[\s\S]*?if !?\(_branch\d+\) then\n\s+let _t\d+ ← firstImpure rows/, def);
  // `positive(x) && a !== undefined ? a : 0` evaluates `positive` before checking `a`.
  assert.match(types, /def earlierPure[\s\S]*?if _h\d+ : positivePure x && \(match a with \| \.some _ => true \| \.none => false\) then/, types);
  assert.match(def, /method earlierImpure[\s\S]*?let (_t\d+) ← positiveImpure x\n\s+return \(if _h\d+ : \1 && \(match a with \| \.some _ => true \| \.none => false\) then/, def);

  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const workDir = mkdtempSync(path.join(tmpdir(), "lsc-cond-optbool-lean-"));
    try {
      const pureBody = types
        .replace(/^\/-[\s\S]*?-\/\n?/gm, "")
        .replace(/^import .*\n/gm, "") +
        `\nnamespace LS.nullish_short_circuit\n` +
        `example : Pure.runDirectVoidCb false = false := by decide\n` +
        `example : Pure.runStoredVoidCb false = false := by decide\n` +
        `end LS.nullish_short_circuit\n`;
      const leanCheck = path.join(workDir, "CondOptBoolCheck.lean");
      writeFileSync(leanCheck, pureBody);
      const res = spawnSync("lean", [leanCheck], { encoding: "utf8", timeout: 60_000 });
      assert.equal(res.status, 0, `Lean pure check failed:\n${pureBody}\n${res.stdout}\n${res.stderr}`);
    } finally {
      rmSync(workDir, { recursive: true, force: true });
    }
  }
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
  assert.match(def, /let _branch\d+ : Date ← \(do\n\s+if h_x : \(x\)\.isValue = true then/, def);
  assert.match(def, /method nested[\s\S]*?let _branch\d+ : Date ← \(do[\s\S]*?let _branch\d+ : Date ← \(do/, def);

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

      const typesBody = leanMethodDefsAsId(types);
      const defBody = leanMethodDefsAsId(def);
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
        `import LemmaScript.Nullish\n\n${typesBody}\n\nnamespace LS.nullish_short_circuit\n#check (inferInstance : Inhabited Date)\nend LS.nullish_short_circuit\n`,
      );
      const inhabRes = spawnSync("lean", ["--root", workDir, inhabCheck], { env, encoding: "utf8", timeout: 60_000 });
      assert.notEqual(inhabRes.status, 0, `opaque Date must NOT have an Inhabited instance:\n${inhabRes.stdout}\n${inhabRes.stderr}`);
      assert.match(inhabRes.stdout + inhabRes.stderr, /failed to synthesize/, inhabRes.stdout + inhabRes.stderr);
    } finally {
      rmSync(workDir, { recursive: true, force: true });
    }
  }
});

test("Dafny lifted branches declare uninitialized locals without := * or (0) auto-init on opaque/generic types", () => {
  const { typesFile, defFile } = transformModuleDafny(parse(`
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

export function checkGen<T>(t: T): T {
  let r = t;
  r = t;
  return r;
}

export function fallbackGen<T>(x: T | null | undefined, t: T): T {
  return x ?? checkGen(t);
}
`));
  const optTypes = typesFile ? peepholeModule(typesFile, "dafny") : null;
  const optDef = peepholeModule(defFile, "dafny");
  const dfy = emitDafnyFile({ ...optDef, decls: [...(optTypes?.decls ?? []), ...optDef.decls] });
  assert.match(dfy, /^type Date\(==\)$/m, dfy);
  assert.doesNotMatch(dfy, /^type Date\(==,\s*0\)$/m, dfy);
  assert.match(dfy, /var i_branch\d+: Date;/, dfy);
  assert.match(dfy, /var i_branch\d+: T;/, dfy);
  assert.doesNotMatch(dfy, /var i_branch\d+:.*:= \*/, dfy);

  const dafnyProbe = spawnSync("dafny", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (dafnyProbe.status === 0) {
    const workDir = mkdtempSync(path.join(tmpdir(), "lsc-nullish-opaque-dafny-"));
    try {
      const okFile = path.join(workDir, "opaque.dfy");
      writeFileSync(okFile, dfy);
      const okRes = spawnSync("dafny", ["verify", okFile], { encoding: "utf8", timeout: 60_000 });
      assert.equal(okRes.status, 0, `Dafny opaque/generic lifted branch failed:\n${dfy}\n${okRes.stdout}\n${okRes.stderr}`);

      // Confirm Date did NOT gain `(0)` (auto-init / nonempty) in the Dafny model.
      const inhabFile = path.join(workDir, "no_inhab.dfy");
      writeFileSync(
        inhabFile,
        `${dfy}\npredicate P(z: Date) { true }\nlemma bad() ensures exists z: Date :: P(z) { var u: Date :| true; assert P(u); }\n`,
      );
      const inhabRes = spawnSync("dafny", ["verify", inhabFile], { encoding: "utf8", timeout: 60_000 });
      assert.notEqual(inhabRes.status, 0, `opaque Date must NOT be provably inhabited in Dafny:\n${inhabRes.stdout}\n${inhabRes.stderr}`);
    } finally {
      rmSync(workDir, { recursive: true, force: true });
    }
  }
});

test("Dafny verifies guarded nullish ??, ||, signed || nat/opt, and Array.isArray switch; rejects unguarded ?? and binder-capture false postconditions", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-nullish-sc-dafny-"));
  try {
    const size = `
export function size(n: number): number {
  //@ verify
  //@ ensures \\result === n
  let r = n;
  r = n;
  return r;
}
`;
    // Change only the claimed result between each proof and its negative control.
    const nested = (expected: boolean) => `
export function nestedOptChain(a: number[] | undefined, b: number[] | null | undefined): boolean | undefined {
  //@ verify
  //@ requires a !== undefined && a.length === 2 && a[0] === 1 && a[1] === 1
  //@ requires b !== null && b !== undefined && b.length === 1 && b[0] === 1
  //@ ensures \\result === ${expected}
  let k = 1;
  k = 1;
  return a?.includes(b?.includes(size(a.length)) ? k : 0);
}
`;
    const narrowed = (name: string, expected: boolean) => `
export function narrowed_${name}(${name}: number[] | undefined, b: number[] | null | undefined): boolean | undefined {
  //@ verify
  //@ requires ${name} !== undefined && ${name}.length === 1 && ${name}[0] === 1
  //@ requires b !== null && b !== undefined && b.length === 2 && b[0] === 2 && b[1] === 3
  //@ ensures \\result === ${expected}
  let result: boolean | undefined = undefined;
  if (${name} !== undefined) {
    result = b?.includes(size(${name}.length));
  }
  return result;
}
`;
    const names = ["nul0", "nullish0", "oc0"];
    const goodRes = runDafnyCheck(workDir, "good.ts", `
//@ backend dafny
${shapes(true)}
${size}
${nested(false)}
${names.map(name => narrowed(name, false)).join("\n")}
export function checkPure(v: Shape): Shape {
  //@ verify
  //@ requires v.kind === "a"
  return v;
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

export function nullableOr(n: number | null | undefined): number {
  //@ verify
  //@ ensures n == null ==> \\result === 7
  //@ ensures n === 0 ==> \\result === 7
  //@ ensures n != null && n !== 0 ==> \\result === n
  return n || size(7);
}

export function chainArgument(x: string | null | undefined): boolean | undefined {
  //@ verify
  //@ ensures x == null ==> \\result === undefined
  return x?.includes(x ?? "");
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

export function condArrOrFlag(arr: number[] | undefined, flag: boolean): number {
  //@ verify
  //@ requires arr === undefined && flag === false
  //@ ensures \\result === 0
  if (arr || flag) return 1;
  return 0;
}

export function condNotArrOrFlag(arr: number[] | undefined, flag: boolean): number {
  //@ verify
  //@ requires arr === undefined && flag === false
  //@ ensures \\result === 1
  if (!(arr || flag)) return 1;
  return 0;
}

export function condHeterogeneousOr(
  s: string | undefined,
  n: number | null | undefined,
  flag: boolean,
): number {
  //@ verify
  //@ requires s || flag
  //@ ensures s === undefined && n == null && !flag ==> \\result === 0
  if (s || flag) return (s || n) ? 1 : 0;
  if (n || flag) return 1;
  return 0;
}

export function condOptBoolOrBool(flag: boolean, a: boolean | undefined, b: boolean, c: boolean): number {
  //@ verify
  //@ ensures a === undefined && !b ==> \\result === 0
  //@ ensures b ==> \\result === 1
  if (!((a || b) || c)) return 0;
  const nested = (flag ? (a || b) : c) ? 1 : 0;
  return nested * 0 + ((a || b) ? 1 : 0);
}

export function firstPure(rows: number[][]): number[] {
  //@ verify
  //@ requires rows.length > 0
  return rows[0];
}

export function firstImpure(rows: number[][]): number[] {
  //@ verify
  //@ requires rows.length > 0
  let r = rows[0];
  r = rows[0];
  return r;
}

export function guardedNegOrAlwaysTruthyCall(a: number[] | undefined, rows: number[][]): boolean {
  //@ verify
  //@ requires a !== undefined || rows.length > 0
  //@ ensures \\result === false
  return !(a || firstPure(rows)) || !(a || firstImpure(rows));
}

export function positivePure(x: number): boolean {
  //@ verify
  //@ requires x > 0
  return x > 0;
}

export function guardedEarlierCallBeforePresence(x: number, a: number | undefined): number {
  //@ verify
  //@ requires x > 0
  //@ ensures a === undefined ==> \\result === 0
  const p = positivePure(x) && a !== undefined ? a : 0;
  const q = checkBoolPos(x) && a !== undefined ? a : 0;
  return p * 0 + q;
}

export function checkBoolPos(x: number): boolean {
  //@ verify
  //@ requires x > 0
  let r = x > 0;
  r = !r;
  return !r;
}

export function guardedArrOrCall(arr: number[] | undefined, x: number): number {
  //@ verify
  //@ requires arr !== undefined || x > 0
  if (arr || checkBoolPos(x)) return 1;
  return 0;
}

export function helperOptNum(a: number | undefined): number {
  //@ verify
  return a ?? 0;
}

export function condAndOptionalElseReadsPath(a: number | undefined, b: boolean): number {
  //@ verify
  //@ ensures a === undefined ==> \\result === 0
  const x = (a !== undefined && checkBoolPos(a > 0 ? a : 1)) ? a : (a ?? 0);
  const y = (a !== undefined && checkBoolPos(a > 0 ? a : 1)) ? a : helperOptNum(a);
  const z = (a !== undefined && checkBoolPos(a > 0 ? a : 1)) ? a : (a !== undefined ? size(a) : 0);
  const w = (a && checkBoolPos(a > 0 ? a : 1)) ? a : (a ?? 0);
  const u = a ? a : (a ?? 0);
  const opt = (a !== undefined && checkBoolPos(a > 0 ? a : 1)) ? (b ? a : undefined) : a;
  return (x + y + z + w + u) * 0 + (opt ?? 0);
}

type OptBox = { x: number | undefined };
export function chainedCondAndElseReadsPath(box: OptBox | undefined): number {
  //@ verify
  const v = (box !== undefined && box.x !== undefined && checkBoolPos(box.x > 0 ? box.x : 1))
    ? box.x : (box?.x ?? 0);
  return v;
}

export function negFlagOrNullishLiteral(flag: boolean): boolean {
  //@ verify
  //@ ensures \\result === !flag
  return !(flag || undefined) && !(flag || null);
}

export function voidCallbackDirectAndStored(flag: boolean): boolean {
  //@ verify
  //@ requires !flag
  //@ ensures \\result === false
  const cb: () => void = () => true;
  const v = cb();
  return !(flag || cb()) || !(flag || v);
}

export function doubleNegOptBools(a: boolean | undefined, b: boolean | undefined): boolean {
  //@ verify
  //@ ensures a === undefined && b === undefined ==> \\result === false
  //@ ensures a === true || b === true ==> \\result === true
  return !!(a || b);
}

export function doubleNegFlagAndArr(flag: boolean, xs: number[]): boolean {
  //@ verify
  //@ ensures \\result === flag
  return !!(flag && xs);
}
`);
    assert.equal(goodRes.status, 0, `guarded Dafny verification failed:\n${goodRes.stdout}\n${goodRes.stderr}`);

    const unguarded = runDafnyCheck(workDir, "unguarded.ts", `
${shapes(true)}
export function unguardedAssign(v: Shape | null | undefined, backup: Shape): Shape {
  //@ verify
  const s = v ?? check(backup);
  return s;
}
`);
    assert.notEqual(unguarded.status, 0);
    assert.match(unguarded.stdout + unguarded.stderr, /precondition.*could not be proved|precondition.*might not hold/);

    const unguardedCondCall = runDafnyCheck(workDir, "unguarded_cond_call.ts", `
export function checkBoolPos(x: number): boolean {
  //@ verify
  //@ requires x > 0
  let r = x > 0;
  r = !r;
  return !r;
}
export function f(arr: number[] | undefined, x: number): number {
  //@ verify
  if (arr || checkBoolPos(x)) return 1;
  return 0;
}
`);
    assert.notEqual(unguardedCondCall.status, 0);
    assert.match(unguardedCondCall.stdout + unguardedCondCall.stderr, /precondition.*could not be proved|precondition.*might not hold/);

    const unguardedNegTruthyCases = [
      `export function first(rows: number[][]): number[] {
        //@ verify
        //@ requires rows.length > 0
        return rows[0];
      }
      export function f(a: number[] | undefined, rows: number[][]): boolean {
        //@ verify
        //@ ensures \\result === false
        return !(a || first(rows));
      }`,
      `export function first(rows: number[][]): number[] {
        //@ verify
        //@ requires rows.length > 0
        let r = rows[0];
        r = rows[0];
        return r;
      }
      export function f(a: number[] | undefined, rows: number[][]): boolean {
        //@ verify
        //@ ensures \\result === false
        return !(a || first(rows));
      }`,
      `export function positive(x: number): boolean {
        //@ verify
        //@ requires x > 0
        let r = x > 0;
        r = !r;
        return !r;
      }
      export function f(x: number, a: number | undefined): number {
        //@ verify
        //@ requires a === undefined
        return positive(x) && a !== undefined ? a : 0;
      }`,
      `export function positive(x: number): boolean {
        //@ verify
        //@ requires x > 0
        return x > 0;
      }
      export function f(x: number, a: number | undefined): number {
        //@ verify
        //@ requires a === undefined
        return positive(x) && a !== undefined ? a : 0;
      }`,
    ];
    for (const [i, body] of unguardedNegTruthyCases.entries()) {
      const res = runDafnyCheck(workDir, `unguarded_p1_${i}.ts`, body);
      assert.notEqual(res.status, 0, body);
      assert.match(res.stdout + res.stderr, /precondition.*could not be proved|precondition.*might not hold/, body + res.stdout + res.stderr);
    }

    const rejectedVoidCases = [
      `export function need(x: number): void {
        //@ verify
        //@ requires x > 0
        let y = x;
        y = x;
      }
      export function f(flag: boolean, x: number): boolean {
        //@ verify
        return !(flag || need(x));
      }`,
      `//@ extern
      //@ requires x > 0
      declare function need(x: number): void;
      export function f(flag: boolean, x: number): boolean {
        //@ verify
        return !(flag || need(x));
      }`,
      `//@ extern
      //@ impure
      //@ requires x > 0
      declare function need(x: number): void;
      export function f(flag: boolean, x: number): boolean {
        //@ verify
        return !(flag || need(x));
      }`,
      `export function run(flag: boolean): boolean {
        //@ verify
        //@ requires !flag
        //@ ensures \\result === true
        const cb: () => void = () => true;
        return !(flag || cb());
      }`,
      `export function run(flag: boolean): boolean {
        //@ verify
        //@ requires !flag
        //@ ensures \\result === true
        const cb: () => void = () => true;
        const v = cb();
        return !(flag || v);
      }`,
      `export function run(flag: boolean, cb: () => void): boolean {
        //@ verify
        //@ requires !flag
        //@ ensures \\result === true
        return !(flag || cb());
      }`,
      `export function run(flag: boolean, v: void): boolean {
        //@ verify
        //@ requires !flag
        //@ ensures \\result === true
        return !(flag || v);
      }`,
    ];
    for (const [i, body] of rejectedVoidCases.entries()) {
      const res = runDafnyCheck(workDir, `rejected_void_${i}.ts`, body);
      assert.notEqual(res.status, 0, body);
    }

    const falseCondCases = [
      `export function f(arr: number[] | undefined, flag: boolean): number {
        //@ verify
        //@ requires arr === undefined && flag === false
        //@ ensures \\result === 1
        if (arr || flag) return 1;
        return 0;
      }`,
      `${shapes(true)}
      export function f(s: Shape | null | undefined, flag: boolean): number {
        //@ verify
        //@ requires s === null && flag === false
        //@ ensures \\result === 1
        if (s || flag) return 1;
        return 0;
      }`,
      `export function f(arr: number[] | undefined, flag: boolean): number {
        //@ verify
        //@ requires arr === undefined && flag === false
        //@ ensures \\result === 0
        if (!(arr || flag)) return 1;
        return 0;
      }`,
      `${shapes(true)}
      export function f(s: Shape | null | undefined, flag: boolean): number {
        //@ verify
        //@ requires s === null && flag === false
        //@ ensures \\result === 1
        if (s ?? flag) return 1;
        return 0;
      }`,
      `export function f(flag: boolean, xs: number[]): boolean {
        //@ verify
        //@ requires !flag
        //@ ensures \\result === true
        return !!(flag && xs);
      }`,
      `export function f(a: boolean | undefined, b: boolean | undefined): boolean {
        //@ verify
        //@ requires a === undefined && b === undefined
        //@ ensures \\result === true
        return !!(a || b);
      }`,
    ];
    for (const [i, body] of falseCondCases.entries()) {
      const res = runDafnyCheck(workDir, `false_cond_${i}.ts`, body);
      assert.notEqual(res.status, 0, body);
    }

    for (const [i, body] of [nested(true), ...names.map(name => narrowed(name, true))].entries()) {
      const res = runDafnyCheck(workDir, `false_${i}.ts`, size + body);
      assert.notEqual(res.status, 0, body);
      assert.match(res.stdout + res.stderr, /postcondition could not be proved|postcondition.*might not hold/, body + res.stdout + res.stderr);
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});
