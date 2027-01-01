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
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compile(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
  });
  const sf = project.createSourceFile("/type_override.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics();
  assert.equal(diags.length, 0, project.formatDiagnosticsWithColorAndContext(diags));
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
    return emitDafnyFile(combined);
  }
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function verifyDafny(tsText: string) {
  const dfy = compile(tsText, "dafny");
  const dir = mkdtempSync(join(tmpdir(), "lsc-type-override-"));
  try {
    const file = join(dir, "type_override.dfy");
    writeFileSync(file, dfy);
    const stdlib = dfy.includes("Std.") ? ["--standard-libraries"] : [];
    const res = spawnSync("dafny", ["verify", ...stdlib, "--verification-time-limit=15", file], {
      encoding: "utf8", timeout: 120_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr, dfy };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("parameter //@ type k nat does not leak onto shadowed string bindings (for...in or block local)", () => {
  const cases = [
    (ensures: string) => `
export function compareForIn(k: number, arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures ${ensures}
  for (const k in arr) return k < "1";
  return false;
}`,
    (ensures: string) => `
export function compareBlock(k: number): boolean {
  //@ type k nat
  //@ ensures ${ensures}
  {
    const k = "0";
    return k < "1";
  }
}`,
    (ensures: string) => `
export function compareLocalOuter(arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures ${ensures}
  const k = 0;
  for (const k in arr) return k < "1";
  return k > 0;
}`,
  ];

  for (const makeSrc of cases) {
    const dfy = compile(makeSrc("\\result"), "dafny");
    assert.match(dfy, /JSStringLt\(/, dfy);
    const ok = verifyDafny(makeSrc("\\result"));
    assert.equal(ok.status, 0, ok.output);
    const bad = verifyDafny(makeSrc("!\\result"));
    assert.notEqual(bad.status, 0, bad.output);
    assert.match(bad.output, /postcondition could not be proved/, bad.output);
  }

  // Parameter `k` itself still receives `nat` on both backends.
  const paramForIn = cases[0]("\\result");
  assert.match(compile(paramForIn, "dafny"), /method compareForIn\(k: nat,/);
  assert.match(compile(paramForIn, "lean"), /method compareForIn \(k : Nat\)/);
  const paramBlock = cases[1]("\\result");
  assert.match(compile(paramBlock, "dafny"), /function compareBlock\(k: nat\):|method compareBlock\(k: nat\)/);
  assert.match(compile(paramBlock, "lean"), /\(k : Nat\)/);
});

test("incompatible //@ type overrides are rejected across params, returns, locals, loops, aliases, and fields", () => {
  const invalidCases: [string, string][] = [
    ["local string -> nat", `
export function f(): boolean {
  //@ type s nat
  const s = "0";
  return s < "1";
}`],
    ["param string -> nat", `
export function f(s: string): boolean {
  //@ type s nat
  return typeof s === "number";
}`],
    ["return string -> nat", `
export function f(): string {
  //@ type \\result nat
  return "0";
}`],
    ["async return Promise<string> -> nat", `
export async function f(): Promise<string> {
  //@ type \\result nat
  return "0";
}`],
    ["param number -> string", `
export function f(n: number): number {
  //@ type n string
  return n;
}`],
    ["param number -> bigint", `
export function f(n: number): number {
  //@ type n bigint
  return n;
}`],
    ["param boolean -> nat", `
export function f(b: boolean): boolean {
  //@ type b nat
  return b;
}`],
    ["param string[] -> nat[]", `
export function f(xs: string[]): number {
  //@ type xs nat[]
  return xs.length;
}`],
    ["real initializer -> nat local", `
export function f(): number {
  //@ type x nat
  const x = 3 / 2;
  return x;
}`],
    ["real initializer -> int local", `
export function f(): number {
  //@ type x int
  const x = 3 / 2;
  return x;
}`],
    ["for...in key -> nat", `
export function f(arr: string[]): boolean {
  //@ type k nat
  for (const k in arr) return k < "1";
  return false;
}`],
    ["sibling local shadow with mismatched type", `
export function f(): boolean {
  //@ type k nat
  { const k = 0; if (k > 1) return false; }
  { const k = "0"; return k < "1"; }
}`],
    ["C-style for string -> nat", `
export function f(): number {
  //@ type s nat
  for (let s = "0"; s.length < 2; s = s + "0") {}
  return 0;
}`],
    ["user nat alias on string param", `
//@ type nat
type Count = number;
export function f(s: string): boolean {
  //@ type s Count
  return typeof s === "number";
}`],
    ["user nat alias on string alias param", `
type MyStr = string;
//@ type nat
type Count = number;
export function f(s: MyStr): boolean {
  //@ type s Count
  return typeof s === "number";
}`],
    ["user nat alias on string local", `
//@ type nat
type Count = number;
export function f(): boolean {
  //@ type s Count
  const s = "0";
  return s < "1";
}`],
    ["type alias string -> nat", `
//@ type nat
type Bad = "a" | "b";
export function f(x: Bad): number { return 0; }`],
    ["interface field string -> nat", `
interface Bad {
  label: string; //@ type nat
}
export function f(b: Bad): number { return b.label.length; }`],
    ["class field string -> nat", `
export class Bad {
  label: string = ""; //@ type nat
  //@ verify
  len(): number { return 0; }
}`],
  ];

  for (const [label, src] of invalidCases) {
    for (const backend of ["dafny", "lean"] as const) {
      assert.throws(
        () => compile(src, backend),
        /Incompatible \/\/@ type override/,
        `${label} (${backend}) should be rejected`,
      );
    }
  }
});

test("Dafny enforces nat subset constraints when a non-nat int flows into a //@ type nat local", () => {
  const falseCases: [string, string][] = [
    ["negative const init", `
//@ verify
//@ ensures \\result === 1
export function negNatConst(): number {
  //@ type x nat
  const x = -1;
  return x % 2;
}`],
    ["pure negative const init", `
//@ pure
//@ ensures \\result === 1
export function pureNegNatConst(): number {
  //@ type x nat
  const x = -1;
  return x % 2;
}`],
    ["negative reassignment from int param", `
//@ verify
//@ requires n === -1
//@ ensures \\result === 1
export function negNatAssign(n: number): number {
  //@ type x nat
  let x = 0;
  x = n;
  return x % 2;
}`],
    ["underflowing decrement", `
//@ verify
//@ ensures \\result === 1
export function decNat(): number {
  //@ type x nat
  let x = 0;
  x = x - 1;
  return x % 2;
}`],
    ["pushing negative int into nat[] local", `
//@ verify
//@ ensures \\result === 1
export function natArrayPush(): number {
  //@ type xs nat[]
  const xs = [0];
  xs.push(-1);
  return xs[1]! % 2;
}`],
  ];

  for (const [label, src] of falseCases) {
    const res = verifyDafny(src);
    assert.notEqual(res.status, 0, `${label} must not verify:\n${res.dfy}\n${res.output}`);
    assert.match(res.output, /subset constraints of 'nat'|value does not satisfy|not known to be an instance of type|postcondition could not be proved/, `${label}: ${res.output}`);
  }

  // Valid non-negative assignments from int still verify, and nat-only loops keep bare `var i := 0;`.
  const valid = verifyDafny(`
//@ verify
//@ requires n >= 0
//@ ensures \\result === n % 2
export function okNatAssign(n: number): number {
  //@ type x nat
  let x = 0;
  x = n;
  return x % 2;
}
//@ verify
//@ ensures \\result === arr.length
export function countUp(arr: number[]): number {
  //@ type i nat
  let i = 0;
  while (i < arr.length) {
    //@ invariant i <= arr.length
    //@ decreases arr.length - i
    i = i + 1;
  }
  return i;
}`);
  assert.equal(valid.status, 0, valid.output);
  assert.match(valid.dfy, /var x: nat := 0;/, valid.dfy);
  assert.match(valid.dfy, /var i := 0;/, valid.dfy);
});

test("legitimate //@ type refinements and opaque overrides remain accepted", () => {
  const valid = verifyDafny(`
//@ verify
//@ requires arr.length === 1
//@ ensures \\result === 1
export function anyOverride(arr: any): number {
  //@ type arr string[]
  return arr.length;
}
//@ verify
//@ ensures \\result === s
export function opaqueOverride(s: string): string {
  //@ type s unknown
  //@ type \\result unknown
  return s;
}
//@ verify
//@ requires a === 1
//@ ensures \\result === 1.5
export function realOverride(a: number): number {
  //@ type a real
  //@ type \\result real
  const x = 0;
  return a + 0.5 + x;
}`);
  assert.equal(valid.status, 0, valid.output);
});
