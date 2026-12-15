import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Project, ScriptTarget, ModuleKind, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

function extract(source: string, dependency?: string) {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ES2022, module: ModuleKind.NodeNext, moduleResolution: ModuleResolutionKind.NodeNext,
  } });
  if (dependency) project.createSourceFile("/dep.ts", dependency);
  const sf = project.createSourceFile("/main.ts", source);
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "the regression must be valid TypeScript");
  return extractModule(sf);
}

function verify(source: string, dependency?: string) {
  const { typesFile, defFile } = transformModuleDafny(narrowModule(resolveModule(extract(source, dependency))));
  const output = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  const dir = mkdtempSync(join(tmpdir(), "lsc-synth-union-"));
  try {
    const file = join(dir, "main.dfy");
    writeFileSync(file, output);
    const result = spawnSync("dafny", ["verify", "--verification-time-limit=15", file], {
      encoding: "utf8", timeout: 120_000,
    });
    assert.ifError(result.error);
    return { status: result.status, output: result.stdout + result.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

for (const reverse of [false, true]) {
  test(`#420 preserves literal keys when colliding unions occur ${reverse ? "in reverse" : "in source"} order`, () => {
    const params = ['first: ("a" | "b")[] | number', 'second: ("a" | "b_")[] | number'];
    if (reverse) params.reverse();
    const source = String.raw`
interface Fields { a: number; b: number; b_: number }
//@ verify
//@ ensures \result === r.a || \result === r.b_ || \result === 0
export function read(${params.join(", ")}, r: Fields): number {
  if (Array.isArray(second) && second.length > 0) return r[second[0]];
  return 0;
}
`;
    const bad = verify(source.replace("\\result === r.b_", "\\result === r.b"));
    assert.notEqual(bad.status, 0, bad.output);
    assert.match(bad.output, /postcondition could not be proved/, bad.output);
    const good = verify(source);
    assert.equal(good.status, 0, good.output);
  });
}

test("synthesized unions avoid source names and reuse the same payload after a collision", () => {
  const source = `
interface Fields { a: number; b: number; b_: number }
interface Choice { first: ("a" | "b")[] | number; second: ("a" | "b_")[] | number }
interface ArrayOf_string_Or_number { value: number }
interface ArrayOf_string_Or_number_2 { value: string }
export function read(c: Choice, r: Fields): number {
  const keys = c.second;
  if (Array.isArray(keys) && keys.length > 0) return r[keys[0]];
  return 0;
}
export function again(keys: ("a" | "b_")[] | number): number {
  return Array.isArray(keys) ? keys.length : keys;
}
`;
  const raw = extract(source);
  assert.equal(new Set(raw.typeDecls.map(d => d.name)).size, raw.typeDecls.length);
  assert.equal(raw.typeDecls.filter(d => d.discriminant === "__isArray__").length, 2);
  const result = verify(source);
  assert.equal(result.status, 0, result.output);
});

test("declare-type names are reserved before any of their fields synthesize unions", () => {
  const result = verify(`
//@ declare-type Holder { keys: string[] | number }
//@ declare-type ArrayOf_string_Or_number { value: number }
export function size(xs: string[] | number): number {
  return Array.isArray(xs) ? xs.length : xs;
}
`);
  assert.equal(result.status, 0, result.output);
});

test("a type discovered through an imported signature cannot take a synthesized name", () => {
  const dependency = `
export interface ArrayOf_string_Or_number { value: number }
export function load(): ArrayOf_string_Or_number { return { value: 1 }; }
`;
  assert.throws(() => extract(`
import { load } from "./dep";
export function size(xs: string[] | number): number { return Array.isArray(xs) ? xs.length : xs; }
export function read(): number { return load().value; }
`, dependency), /Type name collision:.*synthesized type/);
  // An explicit import makes the source name available before synthesis.
  const raw = extract(`
import { load, ArrayOf_string_Or_number } from "./dep";
export function size(xs: string[] | number): number { return Array.isArray(xs) ? xs.length : xs; }
export function read(x: ArrayOf_string_Or_number): number { return load().value + x.value; }
`, dependency);
  assert.equal(new Set(raw.typeDecls.map(d => d.name)).size, raw.typeDecls.length);
  resolveModule(raw);
});


test("split synthesized unions qualify constructors in returns and call arguments", () => {
  const result = verify(`
export function first(): ("a" | "b")[] | number { return 0; }
export function second(): ("a" | "b_")[] | number { return ["b_"]; }
export function size(x: ("a" | "b_")[] | number): number {
  return Array.isArray(x) ? x.length : x;
}
export function caller(): number { return size(["b_"]) + size(0); }
`);
  assert.equal(result.status, 0, result.output);
});

test("reordered and duplicated literal unions share a payload across checker and syntax extraction", () => {
  const result = verify(`
interface Choice { first: ("a" | "b")[] | number; second: ("b_" | "a")[] | number }
export function size(x: ("a" | "b_" | "a")[] | number): number {
  return Array.isArray(x) ? x.length : x;
}
export function caller(c: Choice): number { return size(c.second); }
`);
  assert.equal(result.status, 0, result.output);
});

test("selective verification ignores a synthesized collision in an unused declaration", () => {
  const result = verify(`
import { load } from "./dep";
interface Unused { xs: string[] | number }
//@ verify
export function read(): number { return load().value; }
`, `
export interface ArrayOf_string_Or_number { value: number }
export function load(): ArrayOf_string_Or_number { return { value: 1 }; }
`);
  assert.equal(result.status, 0, result.output);
});

test("source functions named like synthesized constructors remain ordinary calls", () => {
  const result = verify(String.raw`
export function ArrayBranch(n: number): ("a" | "b")[] | number { return n + 1; }
export function NonArrayBranch(n: number): ("a" | "b_")[] | number { return n + 2; }
//@ ensures \result === 5
export function caller(): number {
  const first = ArrayBranch(1);
  const second = NonArrayBranch(1);
  return (Array.isArray(first) ? first.length : first) + (Array.isArray(second) ? second.length : second);
}
`);
  assert.equal(result.status, 0, result.output);
});

test("assignment narrowing does not mistake a source function for an array-union constructor", () => {
  const source = String.raw`
export function ArrayBranch(n: number): number[] | number { return n; }
//@ ensures \result
export function caller(): boolean {
  let x: number[] | number = 0;
  x = ArrayBranch(0);
  return !!x;
}
`;
  const bad = verify(source);
  assert.notEqual(bad.status, 0, bad.output);
  // Unnarrowed union truthiness may be rejected by the backend. Explicit
  // narrowing remains supported and verifies the correct postcondition.
  const good = verify(source.replace("ensures \\result", "ensures !\\result")
    .replace("return !!x;", "return Array.isArray(x) ? true : x !== 0;"));
  assert.equal(good.status, 0, good.output);
});
