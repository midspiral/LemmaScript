import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import {
  createImperativeCounts,
  evaluateImperativeProgram,
  type ImperativeProgram,
} from "../fuzz/imperative-oracle.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean } from "../src/transform.ts";
import { emitLeanFile } from "../src/lean-emit.ts";

const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
const compiledCli = path.join(repoRoot, "tools/dist/lsc.js");

function makeProject() {
  return new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [] },
    useInMemoryFileSystem: true,
  });
}

test("unified Place write-back verifies #350, optional arr[i]=v, nested Box.items.push, union switch push, nested field assign, and opt pop (#49)", () => {
  const project = makeProject();
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-m3a-places-"));
  const programs: ImperativeProgram[] = [
    {
      family: "mutation",
      label: "issue-350-opt-array-push",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export function target(arr?: number[]): number {",
        "  if (arr !== undefined) {",
        "    arr.push(9);",
        "  }",
        "  return arr !== undefined ? arr.length : 0;",
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "opt-int-array", value: [1, 2] }] },
        { args: [{ kind: "opt-int-array", value: undefined }] },
      ],
    },
    {
      family: "mutation",
      label: "opt-array-index-assign-post-branch",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export function target(arr?: number[]): number {",
        "  if (arr !== undefined && arr.length > 0) {",
        "    arr[0] = 10;",
        "  }",
        "  return arr !== undefined && arr.length > 0 ? arr[0] : -1;",
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "opt-int-array", value: [1, 2] }] },
        { args: [{ kind: "opt-int-array", value: undefined }] },
      ],
    },
    {
      family: "mutation",
      label: "nested-opt-box-push",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export interface Box { items?: number[]; count?: number }",
        "export function target(b?: Box): number {",
        "  if (b !== undefined && b.items !== undefined) {",
        "    b.items.push(7);",
        "  }",
        "  return b !== undefined && b.items !== undefined ? b.items.length : -1;",
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "opt-box", value: { items: [1, 2], count: 1 } }] },
        { args: [{ kind: "opt-box", value: { items: undefined, count: 1 } }] },
      ],
    },
    {
      family: "union",
      label: "union-switch-mutate-post-branch",
      fnName: "target",
      returnKind: "number",
      tsText: [
        'export type Item = { kind: "a"; v: number } | { kind: "b"; items: number[] };',
        "export function target(u: Item): number {",
        "  switch (u.kind) {",
        '    case "a": return u.v;',
        '    case "b": u.items.push(5); break;',
        "  }",
        '  return u.kind === "b" ? u.items.length : -1;',
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "union-ab", value: { kind: "b", items: [1, 2] } }] },
        { args: [{ kind: "union-ab", value: { kind: "a", v: 3 } }] },
      ],
    },
    {
      family: "reassign",
      label: "nested-opt-field-assign",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export interface Box { items?: number[]; count?: number }",
        "export function target(b?: Box): number {",
        "  if (b !== undefined && b.count !== undefined) {",
        "    b.count = b.count + 4;",
        "  }",
        "  return b !== undefined && b.count !== undefined ? b.count : -1;",
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "opt-box", value: { items: [1], count: 3 } }] },
        { args: [{ kind: "opt-box", value: undefined }] },
      ],
    },
    {
      family: "mutation",
      label: "opt-array-pop-post-branch",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export function target(arr?: number[]): number {",
        "  let popped = 0;",
        "  if (arr !== undefined && arr.length > 0) {",
        "    const last = arr.pop();",
        "    popped = last !== undefined ? last : 0;",
        "  }",
        "  return (arr !== undefined ? arr.length : 0) + popped;",
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "opt-int-array", value: [3, 7] }] },
        { args: [{ kind: "opt-int-array", value: undefined }] },
      ],
    },
  ];

  try {
    for (const prog of programs) {
      const out = evaluateImperativeProgram(prog, {
        project,
        workDir,
        counts: createImperativeCounts(),
        timeoutSec: 15,
        stages: ["pre", "opt"],
      });
      assert.equal(out.ok, true, `${prog.label} failed (${out.oracle}): ${out.detail}`);
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("non-Place mutating collection call fails closed with clear diagnostic (#49)", () => {
  const project = makeProject();
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-m3a-nonplace-"));
  try {
    const nonPlace: ImperativeProgram = {
      family: "mutation",
      label: "non-place-push",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export function getArr(): number[] { return [1, 2]; }",
        "export function target(): number {",
        "  getArr().push(3);",
        "  return 0;",
        "}",
      ].join("\n"),
      inputs: [{ args: [] }],
    };
    const out = evaluateImperativeProgram(nonPlace, {
      project,
      workDir,
      counts: createImperativeCounts(),
      timeoutSec: 15,
    });
    assert.equal(out.ok, false);
    assert.equal(out.oracle, "rejected");
    assert.match(out.detail, /not a writable Place rooted at a variable/);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("review regressions (#49): union variant field/index assign, optional field assign/clear, Array.isArray synth-union push, narrowed m.get(k)?.push, and Lean let-mut shadowing", () => {
  const project = makeProject();
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-m3a-rev-"));
  const programs: ImperativeProgram[] = [
    // Issue 1a: union variant field assignment + same-arm read (was soundness-refuted!)
    {
      family: "union",
      label: "union-switch-field-assign-same-arm",
      fnName: "target",
      returnKind: "number",
      tsText: [
        'export type Item = { kind: "a"; v: number } | { kind: "b"; items: number[] };',
        "export function target(u: Item): number {",
        "  switch (u.kind) {",
        '    case "a":',
        "      u.v = 99;",
        "      return u.v;",
        '    case "b":',
        "      return u.items.length;",
        "  }",
        "}",
      ].join("\n"),
      inputs: [{ args: [{ kind: "union-ab", value: { kind: "a", v: 3 } }] }],
    },
    // Issue 1b: union variant array index assignment + same-arm read
    {
      family: "union",
      label: "union-if-index-assign-same-arm",
      fnName: "target",
      returnKind: "number",
      tsText: [
        'export type Item = { kind: "a"; v: number } | { kind: "b"; items: number[] };',
        "export function target(u: Item): number {",
        '  if (u.kind === "b" && u.items.length > 0) {',
        "    u.items[0] = 10;",
        "    return u.items[0];",
        "  }",
        "  return -1;",
        "}",
      ].join("\n"),
      inputs: [{ args: [{ kind: "union-ab", value: { kind: "b", items: [1, 2] } }] }],
    },
    // Issue 2a: optional field assignment without narrowing the field itself (`b.count = 5`)
    {
      family: "reassign",
      label: "opt-field-assign-unwrapped-container",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export interface Box { items?: number[]; count?: number }",
        "export function target(b?: Box): number {",
        "  if (b !== undefined) {",
        "    b.count = 5;",
        "  }",
        "  return b !== undefined && b.count !== undefined ? b.count : -1;",
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "opt-box", value: { items: [1], count: undefined } }] },
        { args: [{ kind: "opt-box", value: undefined }] },
      ],
    },
    // Issue 2b: clearing a narrowed optional field (`b.count = undefined`)
    {
      family: "reassign",
      label: "opt-field-assign-undefined",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export interface Box { items?: number[]; count?: number }",
        "export function target(b?: Box): number {",
        "  if (b !== undefined && b.count !== undefined) {",
        "    b.count = undefined;",
        "  }",
        "  return b !== undefined && b.count !== undefined ? b.count : -1;",
        "}",
      ].join("\n"),
      inputs: [{ args: [{ kind: "opt-box", value: { items: [1], count: 7 } }] }],
    },
    // Issue 2c: assigning an optional variable to a narrowed optional field (`b.count = x`)
    {
      family: "reassign",
      label: "opt-field-assign-optional-var",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export interface Box { items?: number[]; count?: number }",
        "export function target(b?: Box, x?: number): number {",
        "  if (b !== undefined && b.count !== undefined) {",
        "    b.count = x;",
        "  }",
        "  return b !== undefined && b.count !== undefined ? b.count : -1;",
        "}",
      ].join("\n"),
      inputs: [
        { args: [{ kind: "opt-box", value: { items: [1], count: 7 } }, { kind: "opt-int", value: 42 }] },
        { args: [{ kind: "opt-box", value: { items: [1], count: 7 } }, { kind: "opt-int", value: undefined }] },
      ],
    },
    // Issue 4: statement-level `m.get(k)?.push(v)` inside `someMatch` on optional map
    {
      family: "mutation",
      label: "opt-map-optchain-push-post-branch",
      fnName: "target",
      returnKind: "number",
      tsText: [
        "export function target(m?: Map<string, number[]>): number {",
        "  if (m !== undefined) {",
        '    m.get("a")?.push(1);',
        "  }",
        '  const got = m !== undefined ? m.get("a") : undefined;',
        "  return got !== undefined ? got.length : 0;",
        "}",
      ].join("\n"),
      inputs: [{ args: [{ kind: "arr-map", value: [["a", [5, 6]]] }] }],
    },
  ];

  // Note: `m?: Map<string, number[]>` needs Option.Some(map[...]); test Issue 3 (`Array.isArray`)
  // and Issue 4 directly via Dafny `lsc check` too so their exact false-proof contracts fail/pass.
  try {
    for (const prog of programs.slice(0, 5)) {
      const out = evaluateImperativeProgram(prog, {
        project,
        workDir,
        counts: createImperativeCounts(),
        timeoutSec: 15,
        stages: ["pre", "opt"],
      });
      assert.equal(out.ok, true, `${prog.label} failed (${out.oracle}): ${out.detail}`);
    }

    // Issue 3 (`Array.isArray(x)` synth-union push): prove `after - before === 1` in Dafny!
    const synthSrc = [
      "export function target(x: number[] | string): number {",
      "  //@ ensures Array.isArray(x) ==> \\result === 1",
      "  const before = Array.isArray(x) ? x.length : 0;",
      "  if (Array.isArray(x)) {",
      "    x.push(99);",
      "  }",
      "  const after = Array.isArray(x) ? x.length : 0;",
      "  return after - before;",
      "}",
    ].join("\n");
    const synthFile = path.join(workDir, "synth_push.ts");
    writeFileSync(synthFile, synthSrc);
    const synthRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", synthFile], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 60_000,
    });
    assert.equal(synthRes.status, 0, `${synthRes.stdout}\n${synthRes.stderr}`);

    // Issue 4 (`if (m !== undefined) { m.get("a")?.push(1); }`): prove length increments by 1!
    const optMapSrc = [
      "export function target(m?: Map<string, number[]>): number {",
      '  //@ ensures m !== undefined && m.has("a") ==> \\result === 1',
      '  const before = m !== undefined ? (m.get("a")?.length ?? 0) : 0;',
      "  if (m !== undefined) {",
      '    m.get("a")?.push(1);',
      "  }",
      '  const after = m !== undefined ? (m.get("a")?.length ?? 0) : 0;',
      "  return after - before;",
      "}",
    ].join("\n");
    const optMapFile = path.join(workDir, "opt_map_push.ts");
    writeFileSync(optMapFile, optMapSrc);
    const optMapRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", optMapFile], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 60_000,
    });
    assert.equal(optMapRes.status, 0, `${optMapRes.stdout}\n${optMapRes.stderr}`);

    // Option B (#530): mutating optional arms lower to `if` + `checkedUnwrap` on live
    // storage in both backends — no `someMatch` binder mutation and no Lean `let mut` shadow.
    const leanTs = [
      'import type { Token } from "./token";',
      'export type Item = { kind: "a"; v: number } | { kind: "b"; items: number[] };',
      "export interface PairOpt { other?: number; items?: number[] }",
      "export function pushOpt(arr?: number[]): number {",
      "  if (arr !== undefined) { arr.push(1); }",
      "  return arr !== undefined ? arr.length : 0;",
      "}",
      "export function pushOptJoin(arr: number[] | undefined, c: boolean): number {",
      "  //@ ensures arr === undefined ==> \\result === 0",
      "  //@ ensures arr !== undefined ==> \\result === arr.length + (c ? 2 : 1)",
      "  if (arr !== undefined) {",
      "    if (c) arr.push(1);",
      "    arr.push(2);",
      "  }",
      "  return arr !== undefined ? arr.length : 0;",
      "}",
      "export function pushThenCheck(a?: number[]): boolean {",
      "  //@ ensures a === undefined ==> \\result === false",
      "  //@ ensures a !== undefined ==> \\result === true",
      "  if (a !== undefined) a.push(1);",
      "  return a !== undefined && a.length > 0;",
      "}",
      "export function tailIfReturn(arr: number[] | undefined, c: boolean): number {",
      "  //@ ensures arr === undefined ==> \\result === -1",
      "  //@ ensures arr !== undefined && (c || arr.length > 0) ==> \\result === 1",
      "  if (arr !== undefined) {",
      "    if (c) arr.push(1);",
      "    if (arr.length > 0) { return 1; } else { return 0; }",
      "  } else {",
      "    return -1;",
      "  }",
      "}",
      "export function flagTernaryAfterJoin(arr: number[] | undefined, c: boolean, flag: boolean): number {",
      "  //@ ensures arr !== undefined && flag ==> \\result === arr.length + (c ? 1 : 0)",
      "  //@ ensures arr === undefined || !flag ==> \\result === 0",
      "  if (arr !== undefined) {",
      "    if (c) arr.push(1);",
      "    return flag ? arr.length : 0;",
      "  }",
      "  return 0;",
      "}",
      "export function boolAndAfterJoin(arr: number[] | undefined, c: boolean, flag: boolean): boolean {",
      "  //@ ensures arr !== undefined && c && flag ==> \\result === true",
      "  //@ ensures arr === undefined || !flag ==> \\result === false",
      "  if (arr !== undefined) {",
      "    if (c) arr.push(1);",
      "    return flag && arr.length > 0;",
      "  }",
      "  return false;",
      "}",
      "export function pushInWhile(arr: number[] | undefined, n: number): number {",
      "  //@ requires n >= 0",
      "  //@ ensures arr !== undefined ==> \\result === n",
      "  const before = arr !== undefined ? arr.length : 0;",
      "  if (arr !== undefined) {",
      "    let i = 0;",
      "    while (i < n) {",
      "      //@ invariant 0 <= i && i <= n",
      "      //@ invariant arr !== undefined && arr.length === before + i",
      "      //@ decreases n - i",
      "      arr.push(i);",
      "      i = i + 1;",
      "    }",
      "  }",
      "  const after = arr !== undefined ? arr.length : 0;",
      "  return after - before;",
      "}",
      "export function drainWhile(arr?: number[]): number {",
      "  //@ ensures arr !== undefined ==> \\result === 0",
      "  //@ ensures arr === undefined ==> \\result === -1",
      "  if (arr !== undefined) {",
      "    while (arr.length > 0) {",
      "      //@ invariant arr !== undefined",
      "      //@ decreases arr.length",
      "      arr.pop();",
      "    }",
      "    return arr.length;",
      "  }",
      "  return -1;",
      "}",
      "export function first(arr?: number[]): number {",
      "  //@ ensures \\result === 1",
      "  let n = 0;",
      "  while (n === 0 || arr!.length > 0) {",
      "    //@ invariant n === 0 || (n === 1 && arr !== undefined && arr.length === 0)",
      "    //@ decreases 1 - n",
      "    n = 1;",
      "    arr = [];",
      "  }",
      "  return n;",
      "}",
      "export function firstUndefined(): number {",
      "  //@ ensures \\result === 1",
      "  return first(undefined);",
      "}",
      "export function truthyOptAndPush(a?: number[]): number {",
      "  //@ ensures a !== undefined && a.length > 0 ==> \\result === a.length + 1",
      "  //@ ensures a === undefined || a.length === 0 ==> \\result === 0",
      "  if (a && a.length > 0) {",
      "    a.push(9);",
      "    return a.length;",
      "  }",
      "  return 0;",
      "}",
      "export function getKey(k: string): string {",
      "  //@ ensures \\result === k",
      "  let out = k;",
      "  return out;",
      "}",
      "export function pushMapMonadicKey(m: Map<string, number[]>, k: string): number {",
      "  //@ ensures m.has(k) ==> \\result === 1",
      "  const before = m.get(k)?.length ?? 0;",
      "  m.get(getKey(k))?.push(1);",
      "  const after = m.get(k)?.length ?? 0;",
      "  return after - before;",
      "}",
      "export function siblingFieldCondAfterJoin(b: PairOpt, c: boolean): number {",
      "  //@ ensures b.items !== undefined && b.other !== undefined ==> \\result === b.items.length + (c ? 1 : 0)",
      "  //@ ensures b.items === undefined || b.other === undefined ==> \\result === 0",
      "  if (b.items !== undefined) {",
      "    if (c) b.items.push(1);",
      "    return b.other !== undefined ? b.items.length : 0;",
      "  }",
      "  return 0;",
      "}",
      "export function pushAllPos(arr: number[] | undefined, n: number): number {",
      "  //@ requires n >= 0",
      "  //@ requires arr !== undefined ==> forall(k: nat, k < arr.length ==> arr[k] >= 0)",
      "  //@ ensures arr !== undefined && n > 0 ==> \\result === 1",
      "  if (arr !== undefined) {",
      "    let i = 0;",
      "    while (i < n) {",
      "      //@ invariant 0 <= i && i <= n",
      "      //@ invariant arr !== undefined && arr.length >= i",
      "      //@ invariant forall(k: nat, k < arr.length ==> arr[k] >= 0)",
      "      //@ decreases n - i",
      "      arr.push(i);",
      "      i = i + 1;",
      "    }",
      "    if (n > 0) return arr[0] >= 0 ? 1 : 0;",
      "  }",
      "  return 0;",
      "}",
      "export function shortCircuitAfterAssign(arr: number[] | undefined, c: boolean): boolean {",
      "  //@ ensures c ==> \\result === true",
      "  if (c) {",
      "    arr = undefined;",
      "  } else {",
      "    arr = [1];",
      "  }",
      "  return c || arr!.length > 0;",
      "}",
      "export function makeSome(): number[] | undefined {",
      "  //@ ensures \\result !== undefined",
      "  let out: number[] | undefined = [1];",
      "  return out;",
      "}",
      "export function bindReassignPush(arr?: number[]): number {",
      "  //@ ensures \\result >= 1",
      "  arr = makeSome();",
      "  arr!.push(2);",
      "  return arr!.length;",
      "}",
      "export function orShortCircuit(items?: number[]): number {",
      "  //@ ensures \\result === 1",
      "  let n = 1;",
      "  return n || items!.length;",
      "}",
      "export function orShortCircuitAbsent(): number {",
      "  //@ ensures \\result === 1",
      "  return orShortCircuit(undefined);",
      "}",
      "export function hasPosOpt(xs: (number | undefined)[]): boolean {",
      "  return xs.some(x => x !== undefined && x > 0);",
      "}",
      "export function pickOpaque(flag: boolean, a: Token | undefined, b: Token): Token {",
      "  //@ requires flag ==> a !== undefined",
      "  //@ ensures !flag ==> \\result === b",
      "  let p: Token | undefined = a;",
      "  return flag ? p! : b;",
      "}",
      "export function loopOpaqueGuard(a: Token | undefined, pred: (x: Token) => boolean): number {",
      "  //@ requires a !== undefined",
      "  //@ ensures \\result === 1",
      "  let p: Token | undefined = a;",
      "  let i = 0;",
      "  while (i < 1 && pred(p!)) {",
      "    //@ invariant 0 <= i && i <= 1 && p !== undefined",
      "    //@ decreases 1 - i",
      "    i = 1;",
      "  }",
      "  return 1;",
      "}",
      "export function branchLoop(flag: boolean): number {",
      "  //@ ensures \\result === 1",
      "  let xs: number[] | undefined = flag ? [1] : undefined;",
      "  let ys: number[] | undefined = flag ? undefined : [1];",
      "  let n = 0;",
      "  while ((flag ? xs!.length : ys!.length) > 0) {",
      "    //@ invariant (flag ? xs !== undefined : ys !== undefined)",
      "    //@ invariant 0 <= n && n <= 1",
      "    //@ invariant (n === 0 ==> (flag ? (xs !== undefined && xs.length === 1) : (ys !== undefined && ys.length === 1)))",
      "    //@ invariant (n === 1 ==> (flag ? (xs !== undefined && xs.length === 0) : (ys !== undefined && ys.length === 0)))",
      "    //@ decreases (flag ? (xs !== undefined ? xs.length : 0) : (ys !== undefined ? ys.length : 0))",
      "    n = 1;",
      "    if (flag) xs = []; else ys = [];",
      "  }",
      "  return n;",
      "}",
      "export function lambdaInLoop(xs: (number | undefined)[], arr?: number[]): number {",
      "  //@ requires arr !== undefined",
      "  //@ ensures \\result >= 0",
      "  let n = 0;",
      "  while (xs.some(x => x !== undefined && x > 0) && arr!.length > 0) {",
      "    //@ invariant arr !== undefined && n >= 0",
      "    //@ decreases arr !== undefined ? arr.length : 0",
      "    arr!.pop();",
      "    n = n + 1;",
      "  }",
      "  return n;",
      "}",
      "export function mapWithOffsetImpure(xs: number[]): number[] {",
      "  //@ ensures \\result.length === xs.length",
      "  const offset: number | undefined = 1;",
      "  let tag = 0;",
      "  tag = 1;",
      "  const add = (x: number) => x + offset!;",
      "  return xs.map(add);",
      "}",
      "export function nullishLoopInv(arr: number[] | null | undefined, n: number): number {",
      "  //@ requires n >= 0 && arr !== null && arr !== undefined",
      "  //@ ensures \\result === n",
      "  if (arr !== null && arr !== undefined) {",
      "    let i = 0;",
      "    while (i < n) {",
      "      //@ invariant 0 <= i && i <= n && arr !== null && arr !== undefined && arr.length >= i",
      "      //@ decreases n - i",
      "      arr.push(i);",
      "      i = i + 1;",
      "    }",
      "    return i;",
      "  }",
      "  return 0;",
      "}",
      "export function pushUnion(u: Item): number {",
      "  switch (u.kind) {",
      '    case "a": return u.v;',
      '    case "b": u.items.push(1); break;',
      "  }",
      '  return u.kind === "b" ? u.items.length : 0;',
      "}",
      "export function pickGeneric<T>(flag: boolean, a: T | undefined, b: T): T {",
      "  //@ requires flag ==> a !== undefined",
      "  //@ ensures !flag ==> \\result === b",
      "  let p: T | undefined = a;",
      "  return flag ? p! : b;",
      "}",
      "export function loopGenericGuard<T>(a: T | undefined, pred: (x: T) => boolean): number {",
      "  //@ requires a !== undefined",
      "  //@ ensures \\result === 1",
      "  let p: T | undefined = a;",
      "  let i = 0;",
      "  while (i < 1 && pred(p!)) {",
      "    //@ invariant 0 <= i && i <= 1 && p !== undefined",
      "    //@ decreases 1 - i",
      "    i = 1;",
      "  }",
      "  return 1;",
      "}",
    ].join("\n");
    const sf = project.createSourceFile("lean_wb.ts", leanTs, { overwrite: true });
    const { typesFile, defFile } = transformModuleLean(narrowModule(resolveModule(extractModule(sf))));
    const leanTypes = typesFile ? emitLeanFile(typesFile) : "";
    const leanDef = emitLeanFile(defFile);
    assert.doesNotMatch(leanDef, /let mut _arr_val/, "Lean should not emit someMatch binder let-mut shadow");
    assert.match(leanDef, /let _u\d+ ← LemmaScript\.unwrapOption arr\n\s+arr := some \(Array\.push _u\d+ 1\)/, "Lean should lift checkedUnwrap via Velvet unwrapOption");
    const pushOptJoinBody = leanDef.slice(leanDef.indexOf("method pushOptJoin"), leanDef.indexOf("method pushThenCheck"));
    assert.doesNotMatch(pushOptJoinBody, /\(by grind\)/, "method do-block should discharge checkedUnwrap in Velvet WP rather than (by grind)");
    const pushThenCheckBody = leanDef.slice(leanDef.indexOf("method pushThenCheck"), leanDef.indexOf("method tailIfReturn"));
    assert.doesNotMatch(pushThenCheckBody, /assertGadget/, "pushThenCheck must keep its unwrap inside the short-circuiting branch");
    const drainWhileBody = leanDef.slice(leanDef.indexOf("method drainWhile"), leanDef.indexOf("method first"));
    assert.match(drainWhileBody, /assertGadget \(\(arr\)\.isSome = true\)\n\s+while \(match arr with \| \.some _lu\d+ => decide \(\(_lu\d+\)\.size > 0\) \| \.none => false\)/, "while condition over optional must emit presence WF + Inhabited-free total match");
    const firstBody = leanDef.slice(leanDef.indexOf("method first"), leanDef.indexOf("method firstUndefined"));
    assert.match(firstBody, /assertGadget \(\(n = 0\) ∨ \(\(arr\)\.isSome = true\)\)/, "while condition with short-circuiting unwrap must check short-circuit presence WF");
    assert.match(firstBody, /while \(n = 0\) \|\| \(\(match arr with \| \.some _lu\d+ => decide \(\(_lu\d+\)\.size > 0\) \| \.none => false\)\)/, "while condition must preserve short-circuiting without Inhabited");
    const orShortCircuitBody = leanDef.slice(leanDef.indexOf("method orShortCircuit "), leanDef.indexOf("method orShortCircuitAbsent"));
    assert.match(orShortCircuitBody, /if !\(n ≠ 0\) then\n\s+let _u\d+ ← LemmaScript\.unwrapOption items/, "value-producing || must keep RHS unwrapOption inside the fallback branch");
    assert.match(leanTypes, /def hasPosOpt \(xs : Array \(Option Int\)\) : Bool :=\n\s+xs\.any /, "pure callback inside pure function must stay pure (xs.any, not xs.anyM)");
    assert.doesNotMatch(leanTypes, /anyM/, "pure callback must not emit monadic anyM");
    assert.match(leanTypes, /opaque Token : Type/, "imported opaque type must emit opaque Token : Type without Inhabited");
    const pickOpaqueBody = leanDef.slice(leanDef.indexOf("method pickOpaque"), leanDef.indexOf("method loopOpaqueGuard"));
    assert.doesNotMatch(pickOpaqueBody, /\(default :/, "opaque branch bind must not emit (default : Token)");
    const loopOpaqueBody = leanDef.slice(leanDef.indexOf("method loopOpaqueGuard"), leanDef.indexOf("method branchLoop"));
    assert.doesNotMatch(loopOpaqueBody, /optionGet!|Inhabited/, "opaque loop guard must not require Inhabited via optionGet!");
    const branchLoopBody = leanDef.slice(leanDef.indexOf("method branchLoop"), leanDef.indexOf("method lambdaInLoop"));
    assert.match(branchLoopBody, /while \(if flag then \(\(match xs with .*else \(\(match ys with /, "conditional loop guard must keep each unwrap inside its branch");
    const lambdaInLoopBody = leanDef.slice(leanDef.indexOf("method lambdaInLoop"), leanDef.indexOf("method mapWithOffsetImpure"));
    assert.match(lambdaInLoopBody, /while \(xs\.any \(fun x =>/, "lambda inside loop guard must not hoist lambda-bound x outside fun x");
    const mapOffsetBody = leanDef.slice(leanDef.indexOf("method mapWithOffsetImpure"), leanDef.indexOf("method nullishLoopInv"));
    assert.match(mapOffsetBody, /let add := \(fun x => x \+ \(\(offset\)\.get \(by grind\)\)\)/, "imperative local callback must stay pure (no unwrapOption / Option return)");
    const nullishLoopBody = leanDef.slice(leanDef.indexOf("method nullishLoopInv"), leanDef.indexOf("method pushUnion"));
    assert.match(nullishLoopBody, /arr = Nullish\.value _lu\d+/, "nullish loop invariant must use Nullish.value (not LemmaScript.Nullish.value)");
    assert.doesNotMatch(nullishLoopBody, /LemmaScript\.Nullish\.value/, "must not prefix Nullish.value with LemmaScript.");
    const pickGenericBody = leanDef.slice(leanDef.indexOf("method pickGeneric"), leanDef.indexOf("method loopGenericGuard"));
    assert.doesNotMatch(pickGenericBody, /\(default :/, "generic branch bind must not emit (default : T)");
    const loopGenericBody = leanDef.slice(leanDef.indexOf("method loopGenericGuard"));
    assert.doesNotMatch(loopGenericBody, /optionGet!|Inhabited/, "generic loop guard must not require Inhabited via optionGet!");
    const monadicKeyBody = leanDef.slice(leanDef.indexOf("method pushMapMonadicKey"), leanDef.indexOf("method siblingFieldCondAfterJoin"));
    assert.match(monadicKeyBody, /let _t\d+ ← getKey k\n\s+if m\.contains _t\d+ then/, "m.get(getKey(k))?.push(...) must lift monadic key call once before the presence check");
    assert.match(leanDef, /u := \(match u with \| \.b _ => Item\.b/, "Lean should update union storage directly without variant binder shadows");

    // When Lean/lake is installed locally, verify all join-point & loop-header methods
    // end-to-end in Velvet (not just emitted text).
    const lakeProbe = spawnSync("lake", ["--version"], { cwd: repoRoot, encoding: "utf8", timeout: 10_000 });
    if (lakeProbe.status === 0) {
      const leanVerifyFile = path.join(workDir, "OptionBLeanProof.lean");
      const typesBody = leanTypes.replace(/^import LemmaScript\n/m, "");
      const defClean = leanDef
        .replace(/^import «lean_wb\.types»\n/m, "")
        .replace(/^import LemmaScript\.Nullish\n/m, "");
      const defBody = defClean.slice(0, defClean.indexOf("method pushUnion"));
      writeFileSync(
        leanVerifyFile,
        `import LemmaScript\nimport LemmaScript.Nullish\n${typesBody}\n${defBody}\n` +
        `prove_correct pushOptJoin by\n  velvet_vcgen [pushOptJoin] with finish\n\n` +
        `prove_correct pushThenCheck by\n  velvet_vcgen [pushThenCheck] with finish\n\n` +
        `prove_correct tailIfReturn by\n  velvet_vcgen [tailIfReturn] with finish\n\n` +
        `prove_correct flagTernaryAfterJoin by\n  velvet_vcgen [flagTernaryAfterJoin] with finish\n\n` +
        `prove_correct boolAndAfterJoin by\n  velvet_vcgen [boolAndAfterJoin] with finish\n\n` +
        `prove_correct pushInWhile by\n  velvet_vcgen [pushInWhile] with finish\n\n` +
        `prove_correct drainWhile by\n  velvet_vcgen [drainWhile] with finish\n\n` +
        `prove_correct first by\n  velvet_vcgen [first] with finish\n\n` +
        `prove_correct firstUndefined by\n  velvet_vcgen [firstUndefined, first] with finish\n\n` +
        `prove_correct truthyOptAndPush by\n  velvet_vcgen [truthyOptAndPush] with finish\n\n` +
        `prove_correct getKey by\n  velvet_vcgen [getKey] with finish\n\n` +
        `prove_correct pushMapMonadicKey by\n  velvet_vcgen [pushMapMonadicKey, getKey] with finish\n\n` +
        `prove_correct siblingFieldCondAfterJoin by\n  velvet_vcgen [siblingFieldCondAfterJoin] with finish\n\n` +
        `prove_correct pushAllPos by\n  velvet_vcgen [pushAllPos] with finish\n\n` +
        `prove_correct shortCircuitAfterAssign by\n  velvet_vcgen [shortCircuitAfterAssign] with finish\n\n` +
        `prove_correct makeSome by\n  velvet_vcgen [makeSome] with finish\n\n` +
        `prove_correct bindReassignPush by\n  velvet_vcgen [bindReassignPush, makeSome] with finish\n\n` +
        `prove_correct orShortCircuit by\n  velvet_vcgen [orShortCircuit] with finish\n\n` +
        `prove_correct orShortCircuitAbsent by\n  velvet_vcgen [orShortCircuitAbsent, orShortCircuit] with finish\n\n` +
        `prove_correct hasPosOpt by\n  velvet_vcgen [hasPosOpt] with finish\n\n` +
        `example : Pure.hasPosOpt #[none, some 2] = true := by simp [Pure.hasPosOpt]\n` +
        `example : Pure.hasPosOpt #[none, some 0] = false := by simp [Pure.hasPosOpt]\n\n` +
        `prove_correct pickOpaque by\n  velvet_vcgen [pickOpaque] with finish\n\n` +
        `prove_correct loopOpaqueGuard by\n  velvet_vcgen [loopOpaqueGuard] with finish\n\n` +
        `prove_correct branchLoop by\n  velvet_vcgen [branchLoop] with finish\n\n` +
        `prove_correct lambdaInLoop by\n  velvet_vcgen [lambdaInLoop] with finish\n\n` +
        `prove_correct mapWithOffsetImpure by\n  velvet_vcgen [mapWithOffsetImpure] with finish\n\n` +
        `prove_correct nullishLoopInv by\n  velvet_vcgen [nullishLoopInv] with finish\n`,
      );
      const leanRes = spawnSync("lake", ["env", "lean", leanVerifyFile], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 120_000,
      });
      assert.ifError(leanRes.error);
      assert.equal(leanRes.status, 0, `Lean Velvet proof failed:\n${leanRes.stdout}\n${leanRes.stderr}`);

      // Soundness check: unguarded `arr!` reached when `arr === undefined` (`n = 1`) must NOT verify!
      const badSf = project.createSourceFile("lean_bad_loop.ts", [
        "export function badFirst(arr?: number[]): number {",
        "  //@ ensures \\result === 1",
        "  let n = 1;",
        "  while (n === 0 || arr!.length > 0) {",
        "    //@ invariant n === 1",
        "    //@ decreases 0",
        "    n = 1;",
        "    arr = [];",
        "  }",
        "  return n;",
        "}",
      ].join("\n"), { overwrite: true });
      const badDef = emitLeanFile(transformModuleLean(narrowModule(resolveModule(extractModule(badSf)))).defFile);
      const badVerifyFile = path.join(workDir, "OptionBBadLoopProof.lean");
      writeFileSync(
        badVerifyFile,
        `${badDef}\nprove_correct badFirst by\n  velvet_vcgen [badFirst] with finish\n`,
      );
      const badRes = spawnSync("lake", ["env", "lean", badVerifyFile], {
        cwd: repoRoot,
        encoding: "utf8",
        timeout: 60_000,
      });
      assert.notEqual(badRes.status, 0, "Velvet must reject unguarded while-condition arr! when arr can be undefined");
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("Option B (#530): nested optional dotted writes, nested optional map push, &&-stmt mutation, branch joins, and while-loop mutation verify in Dafny", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-530-optb-"));
  const checkDafny = (name: string, src: string) => {
    const file = path.join(workDir, `${name}.ts`);
    writeFileSync(file, src);
    const res = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", file], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 60_000,
    });
    assert.ifError(res.error);
    assert.equal(res.status, 0, `${name} failed:\n${res.stdout}\n${res.stderr}`);
  };
  try {
    // 1. Nested optional dotted field assign (`b.inner.count = 5`)
    checkDafny("nested_opt_dotted_assign", [
      "export interface Inner { count: number }",
      "export interface Outer { inner?: Inner }",
      "export function setInnerCount(b?: Outer): number {",
      "  //@ ensures b !== undefined && b.inner !== undefined ==> \\result === 5",
      "  //@ ensures b === undefined || b.inner === undefined ==> \\result === -1",
      "  if (b !== undefined && b.inner !== undefined) {",
      "    b.inner.count = 5;",
      "  }",
      "  return b !== undefined && b.inner !== undefined ? b.inner.count : -1;",
      "}",
    ].join("\n"));

    // 2. Nested optional map `b.m.get("a")?.push(1)`
    checkDafny("nested_opt_map_push", [
      "export interface Holder { m?: Map<string, number[]> }",
      "export function pushNestedMap(b?: Holder): number {",
      '  //@ ensures b !== undefined && b.m !== undefined && b.m.has("a") ==> \\result === 1',
      '  const before = b !== undefined && b.m !== undefined ? (b.m.get("a")?.length ?? 0) : 0;',
      "  if (b !== undefined && b.m !== undefined) {",
      '    b.m.get("a")?.push(1);',
      "  }",
      '  const after = b !== undefined && b.m !== undefined ? (b.m.get("a")?.length ?? 0) : 0;',
      "  return after - before;",
      "}",
    ].join("\n"));

    // 3. Short-circuit `&&` expression-statement mutation (`arr !== undefined && arr.push(1)`)
    checkDafny("and_expr_stmt_push", [
      "export interface Box { items?: number[] }",
      "export function pushViaAnd(arr?: number[]): number {",
      "  //@ ensures arr !== undefined ==> \\result === 1",
      "  const before = arr !== undefined ? arr.length : 0;",
      "  arr !== undefined && arr.push(1);",
      "  const after = arr !== undefined ? arr.length : 0;",
      "  return after - before;",
      "}",
      "export function pushNestedViaAnd(b?: Box): number {",
      "  //@ ensures b !== undefined && b.items !== undefined ==> \\result === 1",
      "  const before = b !== undefined && b.items !== undefined ? b.items.length : 0;",
      "  b !== undefined && b.items !== undefined && b.items.push(1);",
      "  const after = b !== undefined && b.items !== undefined ? b.items.length : 0;",
      "  return after - before;",
      "}",
    ].join("\n"));

    // 4. Branch join point inside narrowed optional (`if (c) arr.push(1); arr.push(2);`)
    checkDafny("opt_branch_join_push", [
      "export function pushBranchJoin(arr: number[] | undefined, c: boolean): number {",
      "  //@ ensures arr !== undefined ==> \\result === (c ? 2 : 1)",
      "  const before = arr !== undefined ? arr.length : 0;",
      "  if (arr !== undefined) {",
      "    if (c) arr.push(1);",
      "    arr.push(2);",
      "  }",
      "  const after = arr !== undefined ? arr.length : 0;",
      "  return after - before;",
      "}",
    ].join("\n"));

    // 5. While loop mutating a narrowed optional array
    checkDafny("opt_while_push", [
      "export function pushInWhile(arr: number[] | undefined, n: number): number {",
      "  //@ requires n >= 0",
      "  //@ ensures arr !== undefined ==> \\result === n",
      "  const before = arr !== undefined ? arr.length : 0;",
      "  if (arr !== undefined) {",
      "    let i = 0;",
      "    while (i < n) {",
      "      //@ invariant 0 <= i && i <= n",
      "      //@ invariant arr !== undefined && arr.length === before + i",
      "      //@ decreases n - i",
      "      arr.push(i);",
      "      i = i + 1;",
      "    }",
      "  }",
      "  const after = arr !== undefined ? arr.length : 0;",
      "  return after - before;",
      "}",
    ].join("\n"));

    // 6. Value-position `shift()` inside narrowed optional + early-return deferral
    checkDafny("opt_early_return_shift", [
      "export function shiftFirst(arr?: number[]): number {",
      "  //@ ensures arr !== undefined && arr.length > 0 ==> \\result === arr.length - 1",
      "  //@ ensures arr === undefined || arr.length === 0 ==> \\result === -1",
      "  if (arr === undefined || arr.length === 0) return -1;",
      "  const head = arr.shift();",
      "  return arr.length;",
      "}",
    ].join("\n"));

    // 7. Nested optional array index assignment (`b.items[0] = 10`)
    checkDafny("nested_opt_index_assign", [
      "export interface Box { items?: number[] }",
      "export function setFirst(b?: Box): number {",
      "  //@ ensures b !== undefined && b.items !== undefined && b.items.length > 0 ==> \\result === 10",
      "  //@ ensures b === undefined || b.items === undefined || b.items.length === 0 ==> \\result === -1",
      "  if (b !== undefined && b.items !== undefined && b.items.length > 0) {",
      "    b.items[0] = 10;",
      "  }",
      "  return b !== undefined && b.items !== undefined && b.items.length > 0 ? b.items[0] : -1;",
      "}",
    ].join("\n"));

    // 8. Union mutation check stays separate from union reassignment check:
    // consecutive `if (u.kind === ...)` with in-place mutation still merges into one tagMatch.
    const unionProject = makeProject();
    const unionSf = unionProject.createSourceFile("union_mut_chain.ts", [
      'export type Item = { kind: "a"; v: number } | { kind: "b"; items: number[] };',
      "export function mutateChain(u: Item): number {",
      '  if (u.kind === "b") { u.items.push(1); }',
      '  if (u.kind === "a") { return u.v; }',
      '  return u.kind === "b" ? u.items.length : 0;',
      "}",
    ].join("\n"), { overwrite: true });
    const narrowedUnion = narrowModule(resolveModule(extractModule(unionSf)));
    const firstStmt = narrowedUnion.functions[0]?.body[0];
    assert.equal(firstStmt?.kind, "tagMatch", "consecutive union ifs with field mutation should still merge into one tagMatch");
    assert.equal(firstStmt.cases.length, 2, "merged tagMatch should include both union variants");

    // 9. Field-map `b.m.get(k)?.push(1, 2)` grows by 2; `b.m.get(k)?.slice().push(1)` grows by 0.
    checkDafny("field_map_multi_push_and_slice_push", [
      "export interface Holder { m: Map<string, number[]> }",
      "export function pushTwo(b: Holder, k: string): number {",
      "  //@ ensures b.m.has(k) ==> \\result === 2",
      "  const before = b.m.get(k)?.length ?? 0;",
      "  b.m.get(k)?.push(1, 2);",
      "  const after = b.m.get(k)?.length ?? 0;",
      "  return after - before;",
      "}",
      "export function slicePush(b: Holder, k: string): number {",
      "  //@ ensures b.m.has(k) ==> \\result === 0",
      "  const before = b.m.get(k)?.length ?? 0;",
      "  b.m.get(k)?.slice().push(1);",
      "  const after = b.m.get(k)?.length ?? 0;",
      "  return after - before;",
      "}",
    ].join("\n"));

    // 10. Early-return `||`-chain whose terminating arm mutates `b.arr` defers off `someMatch`:
    // the false postcondition (`length !== 1`) is rejected and the true postcondition verifies.
    const fillFalseFile = path.join(workDir, "fill_false.ts");
    writeFileSync(fillFalseFile, [
      "export interface Box { arr?: number[] }",
      "//@ ensures \\result.arr === undefined || \\result.arr.length !== 1",
      "export function fill(b: Box): Box {",
      "  if (b.arr === undefined || b.arr.length === 0) {",
      "    if (b.arr !== undefined) b.arr.push(9);",
      "    return b;",
      "  }",
      "  return { arr: undefined };",
      "}",
    ].join("\n"));
    const fillFalseRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", fillFalseFile], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 60_000,
    });
    assert.notEqual(fillFalseRes.status, 0, "Dafny must reject false postcondition on fill({ arr: [] })");

    checkDafny("fill_true", [
      "export interface Box { arr?: number[] }",
      "//@ ensures b.arr !== undefined && b.arr.length === 0 ==> \\result.arr !== undefined && \\result.arr.length === 1",
      "export function fill(b: Box): Box {",
      "  if (b.arr === undefined || b.arr.length === 0) {",
      "    if (b.arr !== undefined) b.arr.push(9);",
      "    return b;",
      "  }",
      "  return { arr: undefined };",
      "}",
    ].join("\n"));

    // 10b. Two-detector early-return `||`-chain (`b.arr === undefined || x === undefined`):
    // outer detector's Some arm includes inner detector's None branch (`s.then`).
    const fillTwoFalseFile = path.join(workDir, "fill_two_false.ts");
    writeFileSync(fillTwoFalseFile, [
      "export interface Box { arr?: number[] }",
      "//@ ensures \\result.arr === undefined || \\result.arr.length === 0",
      "export function fillTwo(b: Box, x?: number): Box {",
      "  if (b.arr === undefined || x === undefined) {",
      "    if (b.arr !== undefined) b.arr.push(9);",
      "    return b;",
      "  }",
      "  return { arr: undefined };",
      "}",
    ].join("\n"));
    const fillTwoFalseRes = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", fillTwoFalseFile], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 60_000,
    });
    assert.notEqual(fillTwoFalseRes.status, 0, "Dafny must reject false postcondition on fillTwo({ arr: [] }, undefined)");

    checkDafny("fill_two_true", [
      "export interface Box { arr?: number[] }",
      "//@ ensures b.arr !== undefined && b.arr.length === 0 && x === undefined ==> \\result.arr !== undefined && \\result.arr.length === 1",
      "export function fillTwo(b: Box, x?: number): Box {",
      "  if (b.arr === undefined || x === undefined) {",
      "    if (b.arr !== undefined) b.arr.push(9);",
      "    return b;",
      "  }",
      "  return { arr: undefined };",
      "}",
    ].join("\n"));

    // 11. Deferred `if (u?.kind !== "b") return -1; u.items.push(1);` lowers `.kind` via kind helper.
    checkDafny("optchain_kind_push", [
      'export type Item = { kind: "a"; v: number } | { kind: "b"; items: number[] };',
      "export function pushIfB(u?: Item): number {",
      '  //@ ensures u !== undefined && u.kind === "b" ==> \\result === u.items.length + 1',
      '  if (u?.kind !== "b") return -1;',
      "  u.items.push(1);",
      "  return u.items.length;",
      "}",
    ].join("\n"));

    // 12. Guarded dotted write through a `for-of` binding preserves the loop element's type.
    checkDafny("forof_guarded_nested_assign", [
      "export interface Inner { count: number }",
      "export interface Box { value?: Inner }",
      "export function firstBumped(boxes: Box[]): number {",
      "  //@ ensures boxes.length > 0 && boxes[0].value !== undefined ==> \\result === 5",
      "  for (const b of boxes) {",
      "    //@ invariant forall(j: number, 0 <= j && j < _b_idx ==> boxes[j].value === undefined)",
      "    if (b.value !== undefined) {",
      "      b.value.count = 5;",
      "      return b.value.count;",
      "    }",
      "  }",
      "  return -1;",
      "}",
    ].join("\n"));

    // 13. Deferred `if (next !== undefined && Array.isArray(next.content))` with mutation
    // must not hoist `Array.isArray(next.content)` ahead of `next !== undefined`.
    checkDafny("opt_and_isarray_push", [
      "export interface Node { content: string | string[] }",
      'export type TaggedNode = { kind: "empty" } | { kind: "node"; content: string | string[] };',
      "export function addContent(next?: Node): number {",
      "  //@ ensures next !== undefined && Array.isArray(next.content) ==> \\result === next.content.length + 1",
      "  //@ ensures next === undefined || !Array.isArray(next.content) ==> \\result === 0",
      "  if (next !== undefined && Array.isArray(next.content)) {",
      '    next.content.push("hi");',
      "    return next.content.length;",
      "  }",
      "  return 0;",
      "}",
      "export function addTaggedContent(next: TaggedNode): number {",
      '  //@ ensures next.kind === "node" && Array.isArray(next.content) ==> \\result === next.content.length + 1',
      '  if ("node" === next.kind && Array.isArray(next.content)) {',
      '    next.content.push("hi");',
      "    return next.content.length;",
      "  }",
      "  return 0;",
      "}",
    ].join("\n"));

    // 14. `m.get(getKey(k))?.push(1)` lifts an impure key call once before the presence check.
    checkDafny("map_get_impure_key_push", [
      "export function getKey(k: string): string {",
      "  //@ ensures \\result === k",
      "  let out = k;",
      "  return out;",
      "}",
      "export function pushMapImpureKey(m: Map<string, number[]>, k: string): number {",
      "  //@ ensures m.has(k) ==> \\result === 1",
      "  const before = m.get(k)?.length ?? 0;",
      "  m.get(getKey(k))?.push(1);",
      "  const after = m.get(k)?.length ?? 0;",
      "  return after - before;",
      "}",
    ].join("\n"));

    // 15. Deferred truthy optional `&&` guards (`if (a && a.length > 0)` and `if (b && Array.isArray(b.x))`).
    checkDafny("truthy_opt_and_guards", [
      "export interface Box { x: string | string[] }",
      "export function pushTruthyOpt(a?: number[]): number {",
      "  //@ ensures a !== undefined && a.length > 0 ==> \\result === a.length + 1",
      "  //@ ensures a === undefined || a.length === 0 ==> \\result === 0",
      "  if (a && a.length > 0) {",
      "    a.push(9);",
      "    return a.length;",
      "  }",
      "  return 0;",
      "}",
      "export function pushTruthyOptEarlyExit(a?: number[]): number {",
      "  //@ ensures a !== undefined && a.length > 0 ==> \\result === a.length + 1",
      "  //@ ensures a === undefined || a.length === 0 ==> \\result === 0",
      "  if (!a || a.length === 0) return 0;",
      "  a.push(9);",
      "  return a.length;",
      "}",
      "export function checkNegatedTruthyOptAnd(a?: number[]): number {",
      "  //@ ensures a !== undefined && a.length > 0 ==> \\result === 1",
      "  //@ ensures a === undefined || a.length === 0 ==> \\result === 0",
      "  if (!(a && a.length > 0)) return 0;",
      "  return 1;",
      "}",
      "export function pushTruthyOptIsArray(b?: Box): number {",
      "  //@ ensures b !== undefined && Array.isArray(b.x) ==> \\result === b.x.length + 1",
      "  //@ ensures b === undefined || !Array.isArray(b.x) ==> \\result === 0",
      "  if (b && Array.isArray(b.x)) {",
      '    b.x.push("hi");',
      "    return b.x.length;",
      "  }",
      "  return 0;",
      "}",
    ].join("\n"));

    // 16. Indexed array / helper-call truthiness must not fold to `true` (erasing bounds/preconditions).
    for (const [name, src] of [
      ["indexed_and_flag_false", [
        "export function f(xs: number[][], flag: boolean): number {",
        "  //@ ensures flag ==> \\result === 1",
        "  let r = 0;",
        "  if (xs[0] && flag) { r = 1; }",
        "  return r;",
        "}",
      ].join("\n")],
      ["indexed_bare_false", [
        "export function f(xs: number[][], flag: boolean): number {",
        "  //@ ensures \\result === 1",
        "  let r = 0;",
        "  if (xs[0]) { r = 1; }",
        "  return r;",
        "}",
      ].join("\n")],
      ["helper_call_and_flag_false", [
        "export function first(xs: number[][]): number[] {",
        "  //@ requires xs.length > 0",
        "  return xs[0];",
        "}",
        "export function f(xs: number[][], flag: boolean): number {",
        "  //@ ensures flag ==> \\result === 1",
        "  let r = 0;",
        "  if (first(xs) && flag) { r = 1; }",
        "  return r;",
        "}",
      ].join("\n")],
      ["negate_absent_unwrap_false", [
        "export function f(): boolean {",
        "  //@ ensures \\result === false",
        "  let xs: number[] | undefined = undefined;",
        "  return !(xs!);",
        "}",
      ].join("\n")],
    ] as const) {
      const f = path.join(workDir, `${name}.ts`);
      writeFileSync(f, src);
      const res = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", f], {
        cwd: repoRoot,
        encoding: "utf8",
        env: { ...process.env, LSC_RUN_LOG: "false" },
        timeout: 60_000,
      });
      assert.notEqual(res.status, 0, `Dafny must reject ${name}`);
    }

    // 17. Negating a present unwrapped array (`!(xs!)`) preserves unwrap check and verifies as `false`.
    checkDafny("negate_present_unwrap", [
      "export function f(): boolean {",
      "  //@ ensures \\result === false",
      "  let xs: number[] | undefined = [1];",
      "  return !(xs!);",
      "}",
    ].join("\n"));
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});
