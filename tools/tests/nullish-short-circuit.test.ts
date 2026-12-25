import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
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

function compileLean(source: string): string {
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(parse(source));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function compileDafny(source: string): string {
  const { defFile } = transformModuleDafny(parse(source));
  return emitDafnyFile(peepholeModule(defFile, "dafny"));
}

function callDepths(stmts: Stmt[], fnName: string, depth = 0): number[] {
  return stmts.flatMap(s => {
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
      ["switchNullishEmpty", "check", [1]],
      ["switchNullishNonEmpty", "check", [1]],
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
    /method validate[\s\S]*?if h_v : \(v\)\.isValue = true then\n      let _oc\d+_val := \(v\)\.get h_v\n      _branch\d+ := _oc\d+_val\n    else\n      let _t\d+ ← check backup\n      _branch\d+ := _t\d+\n    return 0/,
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
    /if h_b : \(b\)\.isValue = true then\n      let (_oc\d+_val) := \(b\)\.get h_b\n      let _t\d+ ← \1\.items\.mapM/,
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

test("Dafny verifies guarded nullish ?? and || calls and rejects unguarded ones", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-nullish-sc-dafny-"));
  try {
    const goodFile = path.join(workDir, "good.ts");
    writeFileSync(goodFile, `
//@ backend dafny
type Shape = { kind: "a" } | { kind: "b" };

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

export function guardedSwitch(v: Shape | null | undefined, backup: Shape): number {
  //@ verify
  //@ requires v !== null && v !== undefined
  switch ((v ?? check(backup)).kind) {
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
`);
    const goodRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", goodFile], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 120_000,
    });
    assert.equal(goodRes.status, 0, `guarded Dafny verification failed:\n${goodRes.stdout}\n${goodRes.stderr}`);

    const badFile = path.join(workDir, "bad.ts");
    writeFileSync(badFile, `
//@ backend dafny
type Shape = { kind: "a" } | { kind: "b" };

export function check(v: Shape): Shape {
  //@ verify
  //@ requires v.kind === "a"
  let r = v;
  r = v;
  return r;
}

export function unguardedSwitch(v: Shape | null | undefined, backup: Shape): number {
  //@ verify
  switch ((v ?? check(backup)).kind) {
    case "a": break;
    case "b": break;
  }
  return 0;
}
`);
    const badRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", badFile], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 120_000,
    });
    assert.notEqual(badRes.status, 0, `unguarded Dafny switch must fail verification:\n${badRes.stdout}\n${badRes.stderr}`);
    assert.doesNotMatch(`${badRes.stdout}\n${badRes.stderr}`, /resolution\/type errors|unresolved identifier|timed out/);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});
