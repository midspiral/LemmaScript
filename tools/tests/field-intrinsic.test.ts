import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { ModuleKind, ModuleResolutionKind, Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function parse(source: string, fileName: string) {
  const project = new Project({
    compilerOptions: {
      strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
      module: ModuleKind.NodeNext, moduleResolution: ModuleResolutionKind.NodeNext,
    },
    useInMemoryFileSystem: true,
  });
  const path = fileName.startsWith("/") ? fileName : `/${fileName}`;
  const sf = project.createSourceFile(path, source, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  return narrowModule(resolveModule(extractModule(sf)));
}

function compileDafny(source: string, fileName = "repro.ts"): string {
  const { typesFile, defFile } = transformModuleDafny(parse(source, fileName));
  const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(combined, fileName);
}

function compileLean(source: string, fileName = "repro.ts"): { types: string; def: string } {
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(parse(source, fileName));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return {
    types: optTypes ? emitLeanFile(optTypes) : "",
    def: emitLeanFile(optDef),
  };
}

function verifyDafny(dafny: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-field-intrinsic-"));
  try {
    const file = join(dir, "main.dfy");
    writeFileSync(file, dafny);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=20", file], {
      encoding: "utf8", timeout: 120_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("field.intrinsic: user record fields named toNat, size, length, keys, and collectionSize project safely", () => {
  const src = `
interface Box {
  toNat: number;
  size: number;
  length: number;
  keys: number;
  collectionSize: number;
}

//@ ensures \\result === b.toNat + b.size + b.length + b.keys + b.collectionSize
export function sumFields(b: Box): number {
  return b.toNat + b.size + b.length + b.keys + b.collectionSize;
}
`;
  const dfy = compileDafny(src, "user-fields.ts");
  assert.match(dfy, /b\.toNat/, dfy);
  assert.match(dfy, /b\.size/, dfy);
  assert.match(dfy, /b\.length/, dfy);
  assert.match(dfy, /b\.keys/, dfy);
  assert.match(dfy, /b\.collectionSize/, dfy);
  assert.doesNotMatch(dfy, /\|b\|/, dfy);
  assert.doesNotMatch(dfy, /b\.Keys/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);

  const lean = compileLean(src, "user-fields.ts");
  assert.match(lean.def, /b\.collectionSize/, lean.def);
  assert.match(lean.def, /b\.toNat/, lean.def);
});

test("field.intrinsic: collection/string type aliases still lower .length and .size as intrinsics", () => {
  const src = `
type Nums = number[];
type Label = string;
type Bag = Set<number>;
type Dict = Map<string, number>;

//@ ensures \\result === xs.length + s.length + bag.size + dict.size
export function total(xs: Nums, s: Label, bag: Bag, dict: Dict): number {
  return xs.length + s.length + bag.size + dict.size;
}
`;
  const dfy = compileDafny(src, "alias-collections.ts");
  assert.match(dfy, /\|xs\|/, dfy);
  assert.match(dfy, /\|s\|/, dfy);
  assert.match(dfy, /\|bag\|/, dfy);
  assert.match(dfy, /\|dict\|/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("omitted optional field on discriminated union emits undefined (None on Dafny, none/_root_.Option.none on Lean)", () => {
  const leanSrc = `
type Shape = { kind: "box"; w: number; label?: string } | { kind: "empty" };

//@ pure
export function None(): number {
  return 0;
}

//@ pure
export function none(): string | undefined {
  return "bad";
}

//@ pure
//@ ensures \\result.kind === "box"
export function makeBox(w: number): Shape {
  return { kind: "box", w };
}
`;
  const { types } = compileLean(leanSrc, "omitted-union-field.ts");
  assert.match(types, /Shape\.box w _root_\.Option\.none/, types);
  assert.doesNotMatch(types, /Shape\.box w None\b/, types);

  const dfy = compileDafny(`
type Shape = { kind: "box"; w: number; label?: string } | { kind: "empty" };
//@ ensures \\result.kind === "box"
export function makeBox(w: number): Shape {
  return { kind: "box", w };
}
`, "omitted-union-field-dafny.ts");
  assert.match(dfy, /datatype Option<T> = None \| Some\(value: T\)/, dfy);
  assert.match(dfy, /box\(w, None\)/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("field.intrinsic: class fields, integral spec .toNat, and unknown spec ghost .length/.size/.keys work properly", () => {
  const classSrc = `
export class Counter {
  toNat: number;
  length: number;
  size: number;
  keys: number[];

  constructor(n: number) {
    this.toNat = n;
    this.length = n;
    this.size = n;
    this.keys = [n];
  }

  //@ verify
  //@ ensures \\result === this.toNat + this.length + this.size + this.keys.length
  total(): number {
    return this.toNat + this.length + this.size + this.keys.length;
  }
}
`;
  const classDfy = compileDafny(classSrc, "class-fields.ts");
  assert.match(classDfy, /this\.toNat/, classDfy);
  assert.match(classDfy, /this\.length/, classDfy);
  assert.match(classDfy, /this\.size/, classDfy);
  assert.match(classDfy, /\|this\.keys\|/, classDfy);
  assert.doesNotMatch(classDfy, /\|this\|/, classDfy);
  assert.doesNotMatch(classDfy, /this\.Keys/, classDfy);
  assert.equal(verifyDafny(classDfy).status, 0);

  const specSrc = `
//@ requires n >= 0
//@ ensures \\result === n
export function countUp(n: number): number {
  let i = 0;
  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ decreases (n - i).toNat
    i = i + 1;
  }
  return i;
}
`;
  const specDfy = compileDafny(specSrc, "spec-tonat.ts");
  assert.doesNotMatch(specDfy, /\.toNat/, specDfy);
  assert.equal(verifyDafny(specDfy).status, 0);

  const ghostSrc = `
//@ ensures ghostArr(x).length >= 0 && ghostSet(x).size >= 0 && (0 in ghostMap(x).keys)
export function usesGhost(x: number): number {
  return x;
}
`;
  const ghostDfy = compileDafny(ghostSrc, "spec-ghost.ts");
  assert.match(ghostDfy, /\|ghostArr\(x\)\|/, ghostDfy);
  assert.match(ghostDfy, /\|ghostSet\(x\)\|/, ghostDfy);
  assert.match(ghostDfy, /ghostMap\(x\)\.Keys/, ghostDfy);
});

test("field.intrinsic: generic Result/Box types and generic receivers preserve collection vs user fields", () => {
  const src = `
type T = bigint;
type Result<T, E> = { ok: true; value: T } | { ok: false; error: E };
type Box<T> = { ok: true; items: T } | { ok: false };
interface Row { tags: string[] }
type Nums = number[];
type Dict = Map<string, number>;
interface Metrics { length: number }

export function id<T>(x: T): T { return x; }
export function ok<T>(value: T): Result<T, string> { return { ok: true, value }; }
export function last<T>(a: T, b: T): T { return b; }
//@ requires xs.length > 0
export function first<T>(xs: T[]): T { return xs[0]; }

//@ ensures \\result >= 0
export function unwrapLen(r: Result<Nums, string>): number {
  if (!r.ok) return 0;
  return r.value.length;
}

//@ ensures \\result >= 0
export function unwrapMapSize(r: Result<Dict, string>): number {
  if (!r.ok) return 0;
  return r.value.size;
}

//@ ensures \\result >= 0
export function boxLen(b: Box<string>): number {
  if (!b.ok) return 0;
  return b.items.length;
}

//@ ensures \\result === xs.length
export function viaIdArray(xs: number[]): number {
  return id(xs).length;
}

//@ ensures \\result === xs.length
export function viaIdTuple(xs: [number, number]): number {
  return id(xs).length;
}

//@ ensures \\result === id(m).length
export function viaIdRecord(m: Metrics): number {
  return id(m).length;
}

//@ ensures \\result === xs.length
export function viaOk(xs: number[]): number {
  const r = ok(xs);
  return r.ok ? r.value.length : 0;
}

//@ requires rows.length > 0
//@ ensures \\result === rows[0].tags.length
export function viaFirstFieldLen(rows: Row[]): number {
  return first(rows).tags.length;
}

//@ ensures \\result === xs.length
export function viaLastArr(xs: number[]): number {
  return last([], xs).length;
}

//@ ensures \\result.ok && \\result.value.length === m.length
export function wrapMetrics(m: Metrics): Result<Metrics, string> {
  return { ok: true, value: m };
}
`;
  const dfy = compileDafny(src, "generic-results.ts");
  assert.match(dfy, /\|r\.value\|/, dfy);
  assert.match(dfy, /\|b\.items\|/, dfy);
  assert.match(dfy, /\|id\(xs\)\|/, dfy);
  assert.match(dfy, /id\(m\)\.length/, dfy);
  assert.match(dfy, /\|first\(rows\)\.tags\|/, dfy);
  assert.match(dfy, /\|last\(\[\], xs\)\|/, dfy);
  assert.match(dfy, /wrapMetrics\(m\)\.value\.length/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("field.intrinsic: optional chains preserve intrinsic vs user .length/.size evidence", () => {
  const src = `
interface Metrics { length: number }
interface Row { tags: string[] }

//@ ensures \\result >= 0
export function optCallArrLen(get: (() => string[]) | undefined): number {
  return get?.().length ?? 0;
}

//@ ensures \\result >= 0
export function optCallNestedArrLen(get: (() => Row) | undefined): number {
  return get?.().tags.length ?? 0;
}

//@ ensures \\result >= 0
export function optCallStrLen(get: (() => string) | undefined): number {
  return get?.().length ?? 0;
}

//@ ensures \\result >= 0
export function optCallMapSize(get: (() => Map<string, number>) | undefined): number {
  return get?.().size ?? 0;
}

//@ ensures \\result >= 0
export function optCallTupleLen(get: (() => [number, number]) | undefined): number {
  return get?.().length ?? 0;
}

export function optCallUserLen(get: (() => Metrics) | undefined): number {
  return get?.().length ?? 0;
}
`;
  const dfy = compileDafny(src, "opt-chain-intrinsic.ts");
  assert.match(dfy, /function optCallArrLen[\s\S]*?\|i_oc\d+_val\(\)\|/, dfy);
  assert.match(dfy, /function optCallNestedArrLen[\s\S]*?\|i_oc\d+_val\(\)\.tags\|/, dfy);
  assert.match(dfy, /function optCallStrLen[\s\S]*?\|i_oc\d+_val\(\)\|/, dfy);
  assert.match(dfy, /function optCallMapSize[\s\S]*?\|i_oc\d+_val\(\)\|/, dfy);
  assert.match(dfy, /function optCallTupleLen[\s\S]*?\|i_oc\d+_val\(\)\|/, dfy);
  assert.match(dfy, /function optCallUserLen[\s\S]*?i_oc\d+_val\(\)\.length/, dfy);
  assert.doesNotMatch(dfy, /function optCallUserLen[\s\S]*?\|i_oc\d+_val\(\)\|/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("field.intrinsic: no textual generic substitution and heterogeneous tuples stay non-intrinsic", () => {
  // Mixed bigint/number array, module alias T = bigint capturing pack<T>,
  // type int = bigint in Box<int>, and Record<string, number> payload .size ?? 0
  // must all fail closed (never reparse generic type arguments by spelling).
  const compileRejectCases = [
    ["mixed array Number.isSafeInteger", `
function last<T>(xs: T[]): T { return xs[xs.length - 1]; }
//@ ensures \\result === false
export function test(): boolean { return Number.isSafeInteger(last([1n, 2])); }
`],
    ["module alias T = bigint capturing pack<T>", `
type T = bigint;
type Box<U> = { ok: true; value: U } | { ok: false; value: U };
function pack<T>(x: T): Box<T> { return { ok: true, value: x }; }
//@ ensures \\result === false
export function test(): boolean { return Number.isSafeInteger(pack(1).value); }
`],
    ["type int = bigint passed as Box<int>", `
type int = bigint;
type Box<U> = { ok: true; value: U } | { ok: false; value: U };
//@ ensures \\result === true
export function test(b: Box<int>): boolean { return Number.isSafeInteger(b.value); }
`],
    ["generic Record payload .size ?? 0", `
type Box<U> = { ok: true; value: U } | { ok: false; value: U };
//@ ensures \\result === 1
export function test(): number {
  const b: Box<Record<string, number>> = { ok: true, value: { a: 1 } };
  return b.value.size ?? 0;
}
`],
  ] as const;
  for (const [label, src] of compileRejectCases) {
    let dfy: string | null = null;
    try {
      dfy = compileDafny(src, `${label.replace(/[^a-z0-9]/gi, "-")}.ts`);
    } catch {
      continue; // rejected at compile time (fail closed)
    }
    assert.notEqual(verifyDafny(dfy).status, 0, `${label}: false proof must fail closed:\n${dfy}`);
  }

  // Heterogeneous tuple [number, string] lowers to a Dafny tuple, not a seq:
  // id(xs).length must not lower to |id(xs)|.
  const heteroDfy = compileDafny(`
function id<T>(x: T): T { return x; }
export function heteroLen(xs: [number, string]): number { return id(xs).length; }
`, "hetero-tuple.ts");
  assert.doesNotMatch(heteroDfy, /\|id\(xs\)\|/, heteroDfy);
  assert.notEqual(verifyDafny(heteroDfy).status, 0, heteroDfy);

  // Conflicted null/undefined generic calls and lying type predicates fail closed.
  const failClosedCases = [
    ["last(a, undefined) === null", `
function last<T>(a: T, b: T): T { return b; }
//@ ensures \\result === true
export function test(a: number | null): boolean { return last(a, undefined) === null; }
`],
    ["last(a, null, undefined) === null", `
function last<T>(a: T, b: T, c: T): T { return c; }
//@ ensures \\result === true
export function test(a: number | null): boolean { return last(a, null, undefined) === null; }
`],
    ["lying type predicate with .length === undefined", `
function id<T>(x: T): T { return x; }
function lying(x: number[] | undefined): x is number[] { return true; }
//@ ensures \\result === false
export function test(x: number[] | undefined): boolean {
  if (lying(x)) return id(x).length === undefined;
  return false;
}
`],
  ] as const;
  for (const [label, src] of failClosedCases) {
    const dfy = compileDafny(src, `${label.replace(/[^a-z0-9]/gi, "-")}.ts`);
    assert.notEqual(verifyDafny(dfy).status, 0, `${label}: false proof must fail closed:\n${dfy}`);
  }
});

test("field.intrinsic: typed Map/Record and alias .keys lower to .Keys in specs", () => {
  const src = `
type Dict = Map<string, number>;

//@ ensures \\result === (k in m.keys)
//@ ensures m.keys.size === m.size
export function hasMapKey(m: Map<string, number>, k: string): boolean {
  return m.has(k);
}

//@ ensures \\result === (k in d.keys)
export function hasAliasKey(d: Dict, k: string): boolean {
  return d.has(k);
}

//@ ensures \\result === (k in r.keys)
export function hasRecordKey(r: Record<string, number>, k: string): boolean {
  return k in r;
}
`;
  const dfy = compileDafny(src, "typed-map-keys.ts");
  assert.match(dfy, /\(k in m\.Keys\)/, dfy);
  assert.match(dfy, /\|m\.Keys\| == \|m\|/, dfy);
  assert.match(dfy, /\(k in d\.Keys\)/, dfy);
  assert.match(dfy, /\(k in r\.Keys\)/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});
