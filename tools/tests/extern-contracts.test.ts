import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ModuleKind, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function resolve(source: string, dependencies: Record<string, string> = {}, strict = false) {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    module: ModuleKind.NodeNext,
    moduleResolution: ModuleResolutionKind.NodeNext,
    strict,
  } });
  for (const [name, contents] of Object.entries(dependencies)) project.createSourceFile(`/${name}`, contents);
  return resolveModule(extractModule(project.createSourceFile("/main.ts", source)));
}

for (const kind of ["requires", "ensures"] as const) {
  for (const imported of [false, true]) {
    test(`malformed ${kind} on ${imported ? "an imported" : "an explicit"} extern aborts resolution`, () => {
      const declaration = `
//@ ${kind} n >
export function read(n: number): number { return n; }`;
      const source = imported
        ? 'import { read } from "./library";\nexport function caller(): number { return read(1); }'
        : `//@ extern${declaration}`;
      assert.throws(() => resolve(source, imported ? { "library.ts": declaration } : {}),
        new RegExp(`extern read: //@ ${kind} n >: Unexpected end of expression`));
    });
  }
}

test("an extern precondition cannot silently lose an invalid result reference", () => {
  assert.throws(() => resolve(String.raw`
//@ extern
//@ requires \result > 0
declare function read(n: number): number;
`), /extern read: \/\/@ requires \\result > 0: \\result is only valid in ensures/);
});

test("an extern postcondition cannot silently lose a call to an impure extern", () => {
  assert.throws(() => resolve(`
//@ extern
//@ impure
declare function sample(): number;
//@ extern
//@ ensures sample() > 0
declare function read(n: number): number;
`), /extern read: \/\/@ ensures sample\(\) > 0: impure extern sample cannot be called from a specification/);
});

for (const impure of [false, true]) {
  test(`${impure ? "impure" : "pure"} externs preserve every valid clause, including proof helpers`, () => {
    const mod = resolve(`
//@ extern
${impure ? "//@ impure" : ""}
//@ requires n >= 0
//@ requires allowed(n)
//@ ensures \\result >= n
//@ ensures good(\\result)
declare function read(n: number): number;
`);
    const { typesFile, defFile } = transformModuleDafny(narrowModule(mod));
    const dafny = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
    assert.match(dafny, /requires \(n >= 0\)/);
    assert.match(dafny, /requires allowed\(n\)/);
    const result = impure ? "res" : "read(n)";
    assert.ok(dafny.includes(`ensures (${result} >= n)`));
    assert.ok(dafny.includes(`ensures good(${result})`));
  });
}

const cli = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));
const loader = createRequire(import.meta.url).resolve("tsx");

test("failed extern resolution creates no artifacts and preserves existing proofs", () => {
  const dir = mkdtempSync(join(tmpdir(), "lsc-extern-contracts-"));
  try {
    writeFileSync(join(dir, "source.ts"), `
//@ extern
//@ requires n >
declare function read(n: number): number;
export function caller(): number { return read(1); }
`);
    const gen = join(dir, "source.dfy.gen");
    const proof = join(dir, "source.dfy");
    for (const existing of [false, true]) {
      if (existing) {
        writeFileSync(gen, "previous generated content\n");
        writeFileSync(proof, "previous proof additions\n");
      }
      const result = spawnSync(process.execPath, ["--import", loader, cli, "gen", "--backend=dafny", "source.ts"], {
        cwd: dir, encoding: "utf8", timeout: 30_000,
      });
      assert.ifError(result.error);
      assert.notEqual(result.status, 0);
      assert.match(result.stderr, /extern read: \/\/@ requires n >: Unexpected end of expression/);
      if (existing) {
        assert.equal(readFileSync(gen, "utf8"), "previous generated content\n");
        assert.equal(readFileSync(proof, "utf8"), "previous proof additions\n");
      } else {
        assert.equal(existsSync(gen), false);
        assert.equal(existsSync(proof), false);
      }
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

function verifyDafnyText(dafny: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-extern-verify-"));
  try {
    const file = join(dir, "main.dfy");
    writeFileSync(file, dafny);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", file], {
      encoding: "utf8", timeout: 120_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function verifyImported(source: string, dependency: string, extras: Record<string, string> = {}) {
  const { typesFile, defFile } = transformModuleDafny(narrowModule(resolve(source, { "dep.ts": dependency, ...extras })));
  return verifyDafnyText(emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }));
}

const overloadedTransform = `
export function transform(n: number): number[];
export function transform(s: string): string;
export function transform(value: number | string): number[] | string {
  return typeof value === "number" ? [] : value;
}
`;

test("defaulted overload implementations cannot copy pre-default contracts", () => {
  assert.throws(() => resolve(String.raw`
import { pick } from "./dep";
//@ ensures \result
export function bad(): boolean { return pick(1, undefined) === undefined; }
`, { "dep.ts": String.raw`
export function pick(n: number, other: number | undefined): number | undefined;
export function pick(s: string, other: string): string;
export function pick(value: number | string, fallback: number | string = 10): number | string | undefined {
  //@ ensures \result === fallback
  return fallback;
}
` }, true), /default parameters/);
});

test("purity annotations on overload declarations apply to the function", () => {
  const source = String.raw`
import { sample } from "./dep";
//@ ensures \result
export function caller(): boolean { return sample(0) === sample(0); }
`;
  const dep = `
let counter = 0;
//@ impure
export function sample(n: number): number;
export function sample(s: string): number;
export function sample(value: number | string): number { return counter++; }
`;
  const impure = verifyImported(source, dep);
  assert.notEqual(impure.status, 0, impure.output);
  assert.match(impure.output, /postcondition could not be proved/, impure.output);
  assert.throws(() => resolve(source, { "dep.ts": dep.replace('export function sample(value:', '//@ pure\nexport function sample(value:') }), /both .*pure and .*impure/);
});

test("overload implementation contracts retain transitive extern dependencies", () => {
  const result = verifyImported(String.raw`
import { measure } from "./dep";
//@ ensures \result === 3
export function caller(): number { return measure(0); }
`, String.raw`
import { three } from "./helper";
export function measure(n: number): number;
export function measure(s: string): number;
export function measure(value: number | string): number {
  //@ ensures \result === three()
  return three();
}
`, { "helper.ts": String.raw`
//@ ensures \result === 3
export function three(): number { return 3; }
` });
  assert.equal(result.status, 0, result.output);
});

test("overload instantiations preserve function-valued caller type parameters", () => {
  const result = verifyImported(String.raw`
import { measure } from "./dep";
//@ ensures \result === 3
export function caller<U>(f: (x: U) => U): number { return measure(f); }
`, String.raw`
export function measure<T>(f: (x: T) => T): number;
export function measure(flag: boolean): number;
export function measure<T>(original: ((x: T) => T) | boolean): number {
  //@ ensures \result === 3
  return 3;
}
`);
  assert.equal(result.status, 0, result.output);
});

test("overload instantiations use the caller's erased constraint", () => {
  const result = verifyImported(String.raw`
import { identity, Item } from "./dep";
//@ ensures \result === item.id
export function caller<U extends Item>(item: U): number { return identity(item).id; }
`, String.raw`
export interface Item { id: number }
export function identity<T>(value: T): T;
export function identity(value: boolean): boolean;
export function identity<T>(original: T): T {
  //@ ensures \result === original
  return original;
}
`);
  assert.equal(result.status, 0, result.output);
});

test("overload renaming cannot discard computed or optional receivers", () => {
  for (const call of ['getNs().transform("")', 'ns?.transform("")', 'ns!.transform("")', 'helpers.holder.ns.transform("")']) {
    assert.throws(() => resolve(`
import * as helpers from "./dep";
declare function getNs(): typeof helpers;
//@ verify
export function caller(ns: typeof helpers | undefined): boolean { return !!${call}; }
`, { "dep.ts": overloadedTransform + '\nexport const holder = { get ns() { return { transform }; } };' }, true), /static, non-optional/);
  }
});

test("overload names avoid existing dotted extern flat names", () => {
  const result = verifyImported(String.raw`
import * as api from "./dep";
import { over as api_plain } from "./dep";
//@ ensures \result === 3
export function caller(): number { return api.plain_overload1() + api_plain(0); }
`, String.raw`
//@ ensures \result === 1
export function plain_overload1(): number { return 1; }
export function over(n: number): number;
export function over(s: string): number;
export function over(value: number | string): number {
  //@ ensures \result === 2
  return 2;
}
`);
  assert.equal(result.status, 0, result.output);
});

test("overload type-parameter discovery follows aliases and anonymous properties", () => {
  for (const type of ['Box<U>', '{ value: U }', '{ value: U; id<V>(x: V): V }', '{ [key: string]: U }']) {
    const mod = resolve(`
import { size, Box } from "./dep";
export function caller<U>(box: ${type}): number { return size(box); }
`, { "dep.ts": `
export type Box<T> = { value: T };
export function size<T>(box: T): number;
export function size(box: boolean): number;
export function size<T>(box: T): number { return 0; }
` });
    assert.deepEqual(mod.externs[0].typeParams, ['U']);
  }
});

for (const numericFirst of [false, true]) {
  test(`overload truthiness cannot verify the #419 counterexample (${numericFirst ? "number" : "string"} call first)`, () => {
    const calls = [
      'export function numeric(): boolean { return !!transform(0); }',
      String.raw`//@ ensures \result
export function bad(): boolean { return !!transform(""); }`,
    ];
    if (!numericFirst) calls.reverse();
    const result = verifyImported('import { transform } from "./dep";\n' + calls.join("\n"), overloadedTransform);
    assert.notEqual(result.status, 0, result.output);
    assert.match(result.output, /postcondition could not be proved/, result.output);
  });
}

test("overloads use implementation contracts and bind renamed parameters by position", () => {
  const dep = String.raw`
export function choose(left: number, right: number): number;
export function choose(first: string, second: string): string;
export function choose(second: number | string, first: number | string): number | string {
  //@ ensures \result === second
  return second;
}
`;
  const source = String.raw`
import { choose as pick } from "./dep";
import * as helpers from "./dep";
//@ ensures \result === 7
export function numeric(): number {
  const pick_overload1 = 9;
  return pick(7, pick_overload1);
}
//@ ensures \result === "left"
export function text(): string { return pick("left", "right"); }
//@ ensures \result === "namespace"
export function namespaced(): string { return helpers.choose("namespace", "other"); }
`;
  const good = verifyImported(source, dep);
  assert.equal(good.status, 0, good.output);
  const bad = verifyImported(source.replace('\\result === "left"', '\\result === "right"'), dep);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /postcondition could not be proved/, bad.output);
});

test("generic overload instantiations do not share the first call's result type", () => {
  const result = verifyImported(String.raw`
import { identity } from "./dep";
//@ ensures \result === 4
export function numeric(): number { return identity(4); }
//@ ensures \result === "hello"
export function text(): string { return identity("hello"); }
//@ ensures \result === value
export function generic<U>(value: U): U { return identity(value); }
`, String.raw`
export function identity<T>(value: T): T;
export function identity(value: boolean): boolean;
export function identity<T>(original: T): T {
  //@ ensures \result === original
  return original;
}
`);
  assert.equal(result.status, 0, result.output);
});

test("overloads retain implementation preconditions and nat overrides", () => {
  const source = String.raw`
import { nonnegative } from "./dep";
//@ ensures \result >= 0
export function caller(n: number): number { return nonnegative(n); }
`;
  for (const precondition of ["//@ requires value >= 0", "//@ type value nat"]) {
    const dep = String.raw`
export function nonnegative(n: number): number;
export function nonnegative(n: number, extra: number): number;
export function nonnegative(value: number): number {
  ${precondition}
  //@ ensures \result === value && \result >= 0
  return value;
}
`;
    const result = verifyImported(source, dep);
    assert.notEqual(result.status, 0, result.output);
    assert.match(result.output, /precondition|subset constraints of 'nat'/, result.output);
  }
});

test("invalid overloaded calls cannot use TypeScript's recovery signature", () => {
  assert.throws(() => resolve(`
import { transform } from "./dep";
export function bad(): boolean { return !!transform(true); }
`, { "dep.ts": overloadedTransform }), /Cannot resolve imported overload 'transform'/);
});

test("generic overloads retain annotated aliases in their signatures", () => {
  const result = verifyImported(String.raw`
import { identity } from "./dep";
//@ ensures \result === 7
export function caller(n: number): number { return identity(7, n); }
`, String.raw`
//@ type nat
export type Count = number;
export function identity<T>(value: T, n: Count): T;
export function identity(value: boolean, n: Count): boolean;
export function identity<T>(original: T, count: Count): T {
  //@ ensures \result === original
  return original;
}
`);
  assert.notEqual(result.status, 0, result.output);
  assert.match(result.output, /subset constraints of 'nat'/, result.output);
});

test("overloads retain the implementation's impure calling convention", () => {
  const result = verifyImported(String.raw`
import { sample } from "./dep";
//@ ensures \result
export function caller(): boolean { return sample(0) === sample(0); }
`, `
export function sample(n: number): number;
export function sample(s: string): number;
//@ impure
export function sample(value: number | string): number { return 0; }
`);
  assert.notEqual(result.status, 0, result.output);
  assert.match(result.output, /postcondition could not be proved/, result.output);
});

test("flattened import names do not merge different overloaded functions", () => {
  const result = verifyImported(String.raw`
import * as helpers from "./dep";
import { second as helpers_first } from "./dep";
//@ ensures \result === 3
export function caller(): number { return helpers.first(0) + helpers_first(0); }
`, String.raw`
export function first(n: number): number;
export function first(s: string): number;
export function first(value: number | string): number {
  //@ ensures \result === 1
  return 1;
}
export function second(n: number): number;
export function second(s: string): number;
export function second(value: number | string): number {
  //@ ensures \result === 2
  return 2;
}
`);
  assert.equal(result.status, 0, result.output);
});

test("overload contracts with missing implementation arguments are diagnosed", () => {
  assert.throws(() => resolve(`
import { pick } from "./dep";
export function caller(): number { return pick(1); }
`, { "dep.ts": String.raw`
export function pick(n: number): number;
export function pick(n: number, other: number): number;
export function pick(value: number, fallback = 0): number {
  //@ requires fallback > 0
  return value;
}
` }), /requires matching positional parameters and explicit arguments/);
});

test("defining and imported ordinary functions extract identical signatures (#469)", () => {
  const dep = `
//@ type nat
export type Count = number;
export type Count2 = Count;

export function natId(n: number): number {
  //@ type n nat
  //@ type \\result nat
  //@ ensures \\result === n && \\result >= 0
  return n;
}

//@ ensures \\result === n && \\result >= 0
export function countId(n: Count): Count {
  return n;
}

//@ ensures \\result >= 0
export function countChain(n: Count2, xs: Count[], opt?: Count): Count2 {
  return n;
}
`;
  const caller = `
import { natId, countId, countChain } from "./dep";

//@ type k nat
export function useAll(k: number): number {
  return natId(k) + countId(k) + countChain(k, []);
}
`;
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    module: ModuleKind.NodeNext,
    moduleResolution: ModuleResolutionKind.NodeNext,
  } });
  const depSf = project.createSourceFile("/dep.ts", dep);
  const callerSf = project.createSourceFile("/main.ts", caller);
  const defMod = extractModule(depSf);
  const callerMod = extractModule(callerSf);

  const pickSig = (s: { typeParams: string[]; params: { name: string; type?: unknown }[]; returnTy?: unknown; requires: string[]; ensures: string[] }) => ({
    typeParams: s.typeParams,
    params: s.params.map(p => ({ name: p.name, type: p.type })),
    returnTy: s.returnTy,
    requires: s.requires,
    ensures: s.ensures,
  });

  for (const name of ["natId", "countId", "countChain"]) {
    const defFn = defMod.functions.find(f => f.name === name);
    const impExt = callerMod.externs.find(e => e.flat === name);
    assert.ok(defFn, `missing defining function ${name}`);
    assert.ok(impExt, `missing imported extern ${name}`);
    assert.deepEqual(pickSig(impExt), pickSig(defFn), `${name}: imported signature must match defining signature`);
  }
  assert.deepEqual(
    callerMod.typeDecls.find(d => d.name === "Count")?.aliasOfTy,
    defMod.typeDecls.find(d => d.name === "Count")?.aliasOfTy,
  );
  assert.deepEqual(
    callerMod.typeDecls.find(d => d.name === "Count2")?.aliasOfTy,
    defMod.typeDecls.find(d => d.name === "Count2")?.aliasOfTy,
  );
});

test("extern //@ type nat overrides and aliases reject unguarded int callers (#469)", () => {
  const dep = `
//@ type nat
export type Count = number;

export function natId(n: number): number {
  //@ type n nat
  //@ ensures \\result === n && \\result >= 0
  return n;
}

//@ ensures \\result === n && \\result >= 0
export function countId(n: Count): number {
  return n;
}
`;
  for (const [name, expectedLeanParam] of [["natId", "Nat"], ["countId", "Count"]] as const) {
    const caller = `
import { ${name} } from "./dep";

//@ ensures \\result >= 0
export function spot(k: number): number {
  return ${name}(k);
}
`;
    const mod = narrowModule(resolve(caller, { "dep.ts": dep }));
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    resetLeanModule();
    const leanOut = transformModuleLean(mod);
    const lean = [leanOut.typesFile ? emitLeanFile(leanOut.typesFile) : "", emitLeanFile(leanOut.defFile)].filter(Boolean).join("\n\n");
    assert.match(lean, new RegExp(`opaque ${name} \\(n : ${expectedLeanParam}\\) : Int`), lean);
    assert.match(lean, new RegExp(`@\\[grind\\] axiom ${name}_spec \\(n : ${expectedLeanParam}\\) :`), lean);
    const res = verifyDafnyText(dafny);
    assert.notEqual(res.status, 0, res.output);
    assert.match(res.output, /subset constraints of 'nat'/, res.output);
  }

  const sameFile = `
//@ type nat
export type Count = number;

//@ extern
//@ type n nat
//@ ensures \\result >= 0
export function extNat(n: number): number { return n; }

//@ extern
//@ ensures \\result >= 0
export function extCount(n: Count): number { return n; }

//@ verify
//@ ensures \\result >= 0
export function badSameFile(k: number): number {
  return extNat(k) + extCount(k);
}
`;
  const sfMod = narrowModule(resolve(sameFile));
  assert.ok(sfMod.typeDecls.some(d => d.name === "Count"), "Count alias must survive selective //@ verify");
  const sfDafnyOut = transformModuleDafny(sfMod);
  const sfDafny = emitDafnyFile({ ...sfDafnyOut.defFile, decls: [...(sfDafnyOut.typesFile?.decls ?? []), ...sfDafnyOut.defFile.decls] });
  const sfRes = verifyDafnyText(sfDafny);
  assert.notEqual(sfRes.status, 0, sfRes.output);
  assert.match(sfRes.output, /subset constraints of 'nat'/, sfRes.output);

  const chainedVerify = `
//@ type nat
export type Count = number;
export type Count2 = Count;

//@ verify
//@ ensures \\result >= 0
export function useCount2(n: Count2): number {
  return n;
}
`;
  const chainMod = narrowModule(resolve(chainedVerify));
  assert.ok(chainMod.typeDecls.some(d => d.name === "Count2"), "Count2 alias must survive selective //@ verify");
  assert.ok(chainMod.typeDecls.some(d => d.name === "Count"), "Count alias referenced only via Count2 must survive selective //@ verify");
  const chainDafnyOut = transformModuleDafny(chainMod);
  const chainDafny = emitDafnyFile({ ...chainDafnyOut.defFile, decls: [...(chainDafnyOut.typesFile?.decls ?? []), ...chainDafnyOut.defFile.decls] });
  const chainRes = verifyDafnyText(chainDafny);
  assert.equal(chainRes.status, 0, chainRes.output);
});

test("spec-referenced cross-file helpers are picked up as externs in Dafny and Lean (#307)", () => {
  const lib = `
export type Multiset = Map<string, number>;

export function isBag(m: Multiset): boolean {
  //@ verify
  //@ pure
  //@ ensures \\result <==> forall(k: string, m.has(k) ==> m.get(k) > 0)
  for (const [k, c] of m) {
    if (c <= 0) return false;
  }
  return true;
}

export function empty(): Multiset {
  //@ verify
  //@ ensures isBag(\\result)
  //@ ensures \\result.size === 0
  return new Map<string, number>();
}

export function add(m: Multiset, x: string): Multiset {
  //@ verify
  //@ requires isBag(m)
  //@ ensures isBag(\\result)
  const r = new Map<string, number>(m);
  r.set(x, (r.get(x) ?? 0) + 1);
  return r;
}

export function isPos(n: number): boolean {
  //@ verify
  //@ pure
  //@ ensures \\result <==> n > 0
  return n > 0;
}

export function bump(n: number): number {
  //@ verify
  //@ requires n >= 0
  //@ ensures isPos(\\result)
  return n + 1;
}
`;

  const caller = `
import { type Multiset, isBag, empty, add, bump } from "./lib";

export function buildBag(n: number): Multiset {
  //@ verify
  //@ requires n >= 0
  //@ ensures isBag(\\result)
  let m: Multiset = empty();
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ invariant isBag(m)
    m = add(m, "a");
  }
  return m;
}

export function twice(n: number): number {
  //@ verify
  //@ requires n >= 0
  //@ ensures \\result > 0
  return bump(bump(n));
}
`;

  const mod = narrowModule(resolve(caller, { "lib.ts": lib }, true));
  const dafnyOut = transformModuleDafny(mod);
  const dafny = emitDafnyFile({
    ...dafnyOut.defFile,
    decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls],
  });
  assert.match(dafny, /function \{:axiom\} isBag\(m: Multiset\): bool/);
  assert.match(dafny, /function \{:axiom\} isPos\(n: int\): bool/);
  const res = verifyDafnyText(dafny);
  assert.equal(res.status, 0, res.output);

  // Lean emission orders helper externs before lifted specs that call them,
  // while keeping externs in their original slots ahead of `namespace Pure`.
  const leanLib = `
export function double(x: number): number {
  //@ pure
  //@ ensures \\result === x + x
  return x + x;
}

export function twice(x: number): number {
  //@ pure
  //@ ensures \\result === double(x)
  return x * 2;
}
`;
  const leanCaller = `
import { twice } from "./lib";
export function check(): number {
  //@ ensures \\result === 4
  return twice(2);
}
`;
  const leanMod = narrowModule(resolve(leanCaller, { "lib.ts": leanLib }, true));
  const leanOut = transformModuleLean(leanMod);
  resetLeanModule();
  const leanCombined = emitLeanFile({
    ...leanOut.defFile,
    decls: [...(leanOut.typesFile?.decls ?? []), ...leanOut.defFile.decls],
  });
  const doublePos = leanCombined.indexOf("opaque double");
  const twicePos = leanCombined.indexOf("opaque twice");
  const checkPos = leanCombined.indexOf("def check");
  assert.ok(
    doublePos >= 0 && twicePos >= 0 && checkPos >= 0 && doublePos < twicePos && twicePos < checkPos,
    `externs must precede dependent externs and callers in Lean:\n${leanCombined}`,
  );
});

test("spec-referenced cross-file helpers decline unsafe lifts and preserve valid patterns (#307)", () => {
  const verifySource = (src: string, files: Record<string, string>) => {
    const mod = narrowModule(resolve(src, files, true));
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({
      ...dafnyOut.defFile,
      decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls],
    });
    return { mod, dafny, res: verifyDafnyText(dafny) };
  };

  const providerA = `
function tag(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> n > 0
  return n > 0;
}
export function read(): number {
  //@ ensures tag(\\result)
  return 1;
}
`;

  // 1. Brownfield mode: unselected caller-local `tag` must not be replaced by
  // provider's `tag` (would let `return tag(read())` prove `ensures \result`).
  {
    const { dafny, res } = verifySource(
      `
import { read } from "./providerA";
function tag(n: number): boolean {
  return n < 0;
}
//@ verify
export function bad(): boolean {
  //@ ensures \\result
  return tag(read());
}
`,
      { "providerA.ts": providerA },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} tag\(/);
    assert.notEqual(res.status, 0, "brownfield unselected tag must not be replaced by provider tag");
  }

  // 2. Class method `Checker.tag` is not a top-level `tag` binding and must
  // not block lifting provider's `tag`.
  {
    const { dafny, res } = verifySource(
      `
import { read } from "./providerA";
export class Checker {
  //@ verify
  tag(n: number): boolean {
    //@ ensures \\result <==> n < 0
    return n < 0;
  }
}
//@ verify
export function ok(): number {
  //@ ensures \\result > 0
  return read();
}
`,
      { "providerA.ts": providerA },
    );
    assert.match(dafny, /function \{:axiom\} tag\(/);
    assert.equal(res.status, 0, res.output);
  }

  // 3. Free dotted call (`ns.good`) in a spec-only helper's contract is
  // declined so two providers' `ns.good` cannot collapse into one `ns_good`.
  const posMod = `
export function good(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> n > 0
  return n > 0;
}
`;
  const negMod = `
export function good(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> n < 0
  return n < 0;
}
`;
  const provPos = `
import * as ns from "./pos";
export function isPos(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> ns.good(n)
  return n > 0;
}
`;
  const provNeg = `
import * as ns from "./neg";
export function isNeg(n: number): boolean {
  //@ ensures \\result <==> ns.good(n)
  return ns.good(n);
}
`;
  {
    const { dafny, res } = verifySource(
      `
import { isPos } from "./provPos";
import { isNeg } from "./provNeg";
export function bad(): boolean {
  //@ ensures isPos(-1)
  return isNeg(-1);
}
`,
      { "pos.ts": posMod, "neg.ts": negMod, "provPos.ts": provPos, "provNeg.ts": provNeg },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} isPos\(/);
    assert.notEqual(res.status, 0, "helper with free dotted call ns.good must not be lifted");
  }

  // 4. Free dotted instance call (`rule.test`) in a spec-only helper is declined.
  const rulesMod = `
export class Rule {
  readonly pos: boolean;
  constructor(pos: boolean) { this.pos = pos; }
  test(n: number): boolean { return this.pos ? n > 0 : n < 0; }
}
export const positiveRule = new Rule(true);
export const negativeRule = new Rule(false);
`;
  const provRulePos = `
import { positiveRule as rule } from "./rules";
export function checkPos(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> rule.test(n)
  return rule.test(n);
}
`;
  {
    const { dafny, res } = verifySource(
      `
import { negativeRule as rule } from "./rules";
import { checkPos } from "./provRulePos";
export function same(n: number): boolean {
  //@ ensures \\result <==> checkPos(n)
  return rule.test(n);
}
`,
      { "rules.ts": rulesMod, "provRulePos.ts": provRulePos },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} checkPos\(/);
    assert.notEqual(res.status, 0, "helper with free dotted call rule.test must not be lifted");
  }

  // 5. Explicit `//@ extern ns.good` for the same imported namespace function
  // keeps verifying cleanly (SPEC §2.11).
  const sameNsProv = `
import * as ns from "./pos";
export function check(n: number): boolean {
  //@ ensures \\result <==> ns.good(n)
  return ns.good(n);
}
`;
  {
    const { res } = verifySource(
      `
import * as ns from "./pos";
import { check } from "./prov";
//@ extern ns.good
//@ pure
//@ ensures \\result <==> n > 0
declare function nsGood(n: number): boolean;
export function ok(): boolean {
  //@ ensures \\result
  return check(1) && ns.good(1);
}
`,
      { "pos.ts": posMod, "prov.ts": sameNsProv },
    );
    assert.equal(res.status, 0, res.output);
  }

  // 6. Spec-only helper referencing a free module constant (`LIMIT`) or a
  // colliding quantifier type (`Box`) is declined.
  const constProvider = `
const LIMIT = 10;
export function atLimit(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> n === LIMIT
  return n === LIMIT;
}
`;
  {
    const { dafny, res } = verifySource(
      `
import { atLimit } from "./provider";
const LIMIT = 20;
export function bad(): number {
  //@ ensures atLimit(\\result)
  return LIMIT;
}
`,
      { "provider.ts": constProvider },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} atLimit\(/);
    assert.notEqual(res.status, 0, "helper referencing free module constant LIMIT must not be lifted");
  }

  const boxProvider = `
export interface Box { x: number; }
export function checkBox(): boolean {
  //@ pure
  //@ ensures forall(b: Box, b.x === b.x)
  return true;
}
`;
  {
    const { dafny, res } = verifySource(
      `
import { checkBox } from "./provider";
interface Box { y: string; }
export function use(b: Box): boolean {
  //@ ensures checkBox()
  return b.y.length >= 0;
}
`,
      { "provider.ts": boxProvider },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} checkBox\(/);
    assert.notEqual(res.status, 0, "helper referencing colliding type Box must not be lifted");
  }

  // 7. Caller-spec helper (`B.tag`) must not be lifted when an already-copied
  // contract (`A.read`) references a different `tag` (`A.tag`) — and vice versa.
  const providerB = `
export function tag(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> n < 0
  return n < 0;
}
`;
  {
    const { dafny, res } = verifySource(
      `
import { read } from "./providerA";
import { tag } from "./providerB";
export function bad(): number {
  //@ ensures tag(\\result) && \\result < 0
  return read();
}
`,
      { "providerA.ts": providerA, "providerB.ts": providerB },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} tag\(/);
    assert.notEqual(res.status, 0, "B.tag must not be lifted when A.read's contract references A.tag");
  }
  {
    const { dafny, res } = verifySource(
      `
import { read } from "./providerA";
import { tag } from "./providerB";
export function bad(): boolean {
  //@ ensures tag(read())
  return tag(-1);
}
`,
      { "providerA.ts": providerA, "providerB.ts": providerB },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} read\(/);
    assert.notEqual(res.status, 0, "spec-only helper whose transitive callee conflicts must not be lifted");
  }

  // 7b. A namespace imported under a builtin spelling (`import * as Map`) must
  // not receive the default-lib builtin exemption.
  const shadowedBuiltinProv = `
import * as Map from "./pos";
export function isPosMap(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> Map.good(n)
  return n > 0;
}
`;
  {
    const { dafny, res } = verifySource(
      `
import { isPosMap } from "./prov";
export function bad(): boolean {
  //@ ensures isPosMap(1)
  return true;
}
`,
      { "pos.ts": posMod, "prov.ts": shadowedBuiltinProv },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} isPosMap\(/);
    assert.notEqual(res.status, 0, "namespace imported as Map must not bypass free-dotted-call decline");
  }

  // 7c. Builtin spec call exemptions must match arity: a 1-arg user function
  // named `perm` is not the 2-arg `perm(a, b)` builtin.
  const permProv = `
function perm(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> n > 0
  return n > 0;
}
export function checkPerm(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> perm(n)
  return n > 0;
}
`;
  {
    const { dafny, res } = verifySource(
      `
import { checkPerm } from "./permProv";
function perm(n: number): boolean {
  //@ pure
  //@ ensures \\result <==> n < 0
  return n < 0;
}
export function bad(): boolean {
  //@ ensures checkPerm(-1)
  return perm(-1);
}
`,
      { "permProv.ts": permProv },
    );
    assert.doesNotMatch(dafny, /function \{:axiom\} checkPerm\(/);
    assert.notEqual(res.status, 0, "1-arg user perm must not bypass binding conflict check");
  }

  // 8. Same-declaration opaque predicate composition still verifies in both call orders.
  const opaqueLib = `
export function wellFormed(xs: number[]): boolean {
  return xs.length >= 0;
}
export function initialSeq(): number[] {
  //@ ensures wellFormed(\\result)
  return [];
}
`;
  for (const body of [
    "const xs = initialSeq(); return wellFormed(xs);",
    "const _ = wellFormed([]); const xs = initialSeq(); return wellFormed(xs);",
  ]) {
    const { res } = verifySource(
      `
import { initialSeq, wellFormed } from "./lib";
export function run(): boolean {
  //@ ensures \\result
  ${body}
}
`,
      { "lib.ts": opaqueLib },
    );
    assert.equal(res.status, 0, res.output);
  }
});

test("Lean defers extern spec axioms that reference Pure.* until after namespace Pure (#572)", () => {
  const emitLeanTypesAndCombined = (source: string) => {
    const mod = narrowModule(resolve(source, {}, true));
    const { typesFile, defFile } = transformModuleLean(mod);
    assert.ok(typesFile, "expected a Lean typesFile");
    resetLeanModule();
    const types = emitLeanFile(typesFile);
    resetLeanModule();
    const combined = emitLeanFile({
      ...defFile,
      decls: [...typesFile.decls, ...defFile.decls],
    });
    return { types, combined };
  };

  // 1. Exact #572 case + bidirectional pure↔extern dependencies + independent extern:
  //    - `independent` does not reference `Pure.*` → stays paired ahead of `namespace Pure`.
  //    - `rawLen` and `parse` emit `opaque` ahead of `namespace Pure` so Pure defs can call them.
  //    - `parse_spec` references `Pure.cents` → deferred after `end Pure` (and before Velvet methods).
  {
    const { types, combined } = emitLeanTypesAndCombined(`
//@ extern
//@ ensures \\result >= 0
export function independent(n: number): number {
  return 0;
}

//@ extern
export function rawLen(s: string): number {
  return 0;
}

//@ pure
export function cents(s: string): number {
  return s === "1" ? 100 : rawLen(s) - 1;
}

//@ extern
export function parse(s: string): number {
  //@ ensures \\result === cents(s)
  return 0;
}

//@ pure
export function doubleParsed(s: string): number {
  return parse(s) + parse(s);
}

//@ ensures \\result === 100
export function spot(): number {
  return parse("1");
}
`);
    const indepPair = types.indexOf("opaque independent (n : Int) : Int\n@[grind] axiom independent_spec");
    const rawLenOpaque = types.indexOf("opaque rawLen (s : String) : Int");
    const parseOpaque = types.indexOf("opaque parse (s : String) : Int");
    const nsStart = types.indexOf("namespace Pure");
    const nsEnd = types.indexOf("end Pure");
    const parseSpec = types.indexOf("@[grind] axiom parse_spec (s : String) : (parse s = Pure.cents s)");

    assert.ok(indepPair >= 0, `independent extern should stay paired:\n${types}`);
    assert.ok(rawLenOpaque >= 0 && parseOpaque >= 0, `opaque externs missing:\n${types}`);
    assert.ok(nsStart >= 0 && nsEnd > nsStart, `namespace Pure missing:\n${types}`);
    assert.ok(
      indepPair < nsStart && rawLenOpaque < nsStart && parseOpaque < nsStart,
      `opaque externs and independent axioms must precede namespace Pure:\n${types}`,
    );
    assert.ok(parseSpec > nsEnd, `parse_spec must follow end Pure:\n${types}`);

    const combinedEndPure = combined.indexOf("end Pure");
    const combinedParseSpec = combined.indexOf("@[grind] axiom parse_spec");
    const combinedMethod = combined.indexOf("method ");
    assert.ok(
      combinedEndPure >= 0 && combinedParseSpec > combinedEndPure && combinedMethod > combinedParseSpec,
      `deferred axioms must sit between end Pure and methods:\n${combined}`,
    );
  }

  // 2. Extern `//@ requires` referencing a same-file `//@ pure` predicate,
  //    HOF callback (`arr.every(isOk)`), and `forall` calling a `//@ pure` function.
  {
    const { types } = emitLeanTypesAndCombined(`
//@ pure
export function isValid(s: string): boolean {
  return s.length > 0;
}

//@ pure
export function isOk(n: number): boolean {
  return n >= 0;
}

//@ extern
export function parseValid(s: string): number {
  //@ requires isValid(s)
  //@ ensures \\result >= 0
  return 0;
}

//@ extern
export function loadAll(): number[] {
  //@ ensures \\result.every(isOk)
  return [];
}

//@ extern
export function loadAllQuantified(): number[] {
  //@ ensures forall(i: nat, i < \\result.length ==> isOk(\\result[i]))
  return [];
}
`);
    const nsStart = types.indexOf("namespace Pure");
    const nsEnd = types.indexOf("end Pure");
    for (const name of ["parseValid", "loadAll", "loadAllQuantified"]) {
      const opaquePos = types.indexOf(`opaque ${name}`);
      const specPos = types.indexOf(`@[grind] axiom ${name}_spec`);
      assert.ok(
        opaquePos >= 0 && opaquePos < nsStart && specPos > nsEnd,
        `${name}: opaque must precede namespace Pure and axiom must follow end Pure:\n${types}`,
      );
    }
  }

  // 3. Deferred generic extern axioms bind `{T : Type}` explicitly so a module
  //    constant `const T` cannot capture them, and non-Pure externs with a
  //    quantified `T` are not unnecessarily deferred.
  {
    const { types } = emitLeanTypesAndCombined(`
export const T = 1;

//@ pure
export function zero(): number {
  return 0;
}

//@ extern
export function measureDeferred<T>(x: T): number {
  //@ ensures \\result === zero()
  return 0;
}

//@ extern
export function measureQuantified<T>(x: T): number {
  //@ ensures \\result >= 0 && forall(T: number, T === T)
  return 0;
}
`);
    const constT = types.indexOf("def T : Int := 1");
    const nsEnd = types.indexOf("end Pure");
    const deferredSpec = types.indexOf("@[grind] axiom measureDeferred_spec {T : Type} (x : T)");
    const quantifiedPair = types.indexOf(
      "opaque measureQuantified {T : Type} (x : T) : Int\n@[grind] axiom measureQuantified_spec (x : T)",
    );
    assert.ok(constT >= 0 && nsEnd > constT, `unexpected layout:\n${types}`);
    assert.ok(
      deferredSpec > nsEnd,
      `deferred generic axiom must follow end Pure with explicit {T : Type}:\n${types}`,
    );
    assert.ok(
      quantifiedPair >= 0 && quantifiedPair < constT,
      `non-Pure extern with quantified T must stay inline:\n${types}`,
    );
  }
});

test("lifted extern contracts narrow optional/nullish params, results, and requires on Lean and Dafny (#579)", () => {
  const dep = `
export function clamp(limit?: number): number {
  //@ ensures limit === undefined ==> \\result === 10
  //@ ensures limit !== undefined && limit >= 1 ==> \\result === limit
  return limit === undefined ? 10 : limit;
}

export function clamp2(limit: number | undefined, max: number): number {
  //@ ensures limit === undefined ==> \\result === max
  //@ ensures limit !== undefined && limit <= max ==> \\result === limit
  return limit !== undefined && limit <= max ? limit : max;
}

export function clampNullish(limit: number | null | undefined): number {
  //@ ensures limit !== null && limit !== undefined && limit >= 1 ==> \\result === limit
  return limit ?? 10;
}

export function fallback(limit?: number): number {
  //@ ensures \\result === (limit !== undefined ? limit : 10)
  return limit ?? 10;
}

export function findPos(x: number): number | undefined {
  //@ ensures \\result !== undefined ==> \\result >= 1
  return x > 0 ? x : undefined;
}

export function reqSeq(limit?: number): number {
  //@ requires limit !== undefined
  //@ requires limit >= 1
  //@ ensures \\result >= 1
  return limit ?? 1;
}

export function reqConj(limit?: number): number {
  //@ requires limit !== undefined && limit >= 1
  //@ ensures \\result >= 1
  return limit ?? 1;
}

export function reqOnly(limit?: number): number {
  //@ requires limit !== undefined
  return limit ?? 0;
}

export function collide(limit?: number, _limit_val?: number): number {
  //@ ensures limit !== undefined ==> \\result === limit
  return limit === undefined ? 0 : limit;
}

export function quantCapture(x: number, xs: number[]): number {
  //@ ensures forall(x: nat, x < xs.length ==> \\result >= xs[x])
  return 0;
}

export function optMap(m: Map<string, number>, k: string): number {
  //@ requires k in m
  //@ ensures \\result === m[k]
  return m.get(k) ?? 0;
}
`;
  const caller = `
import { clamp, clamp2, clampNullish, fallback, findPos, reqSeq, reqConj, reqOnly, collide, quantCapture, optMap } from "./dep";

//@ ensures \\result === 5
export function spotGiven(): number { return clamp(5); }

//@ ensures \\result === 10
export function spotUndef(): number { return clamp(undefined); }

//@ ensures \\result === 5
export function spotClamp2(): number { return clamp2(5, 10); }

//@ ensures \\result === 7
export function spotNullish(x: number | null | undefined): number {
  if (x === null || x === undefined || x < 1) return 7;
  return clampNullish(x) - x + 7;
}

//@ ensures \\result === 10
export function spotFallback(): number { return fallback(undefined); }

//@ ensures \\result >= 0
export function spotFindPos(x: number): number {
  const r = findPos(x);
  return r === undefined ? 0 : r;
}

//@ ensures \\result >= 1
export function spotReqSeq(): number { return reqSeq(3); }

//@ ensures \\result >= 1
export function spotReqConj(): number { return reqConj(3); }

export function spotReqOnly(): number { return reqOnly(1); }

//@ ensures \\result === 4
export function spotCollide(): number { return collide(4, 9); }

//@ requires xs.length > 0
//@ ensures \\result >= xs[0]
export function spotQuant(xs: number[]): number { return quantCapture(2, xs); }

//@ requires k in m
//@ ensures \\result === m[k]
export function spotMap(m: Map<string, number>, k: string): number { return optMap(m, k); }
`;

  const mod = narrowModule(resolve(caller, { "dep.ts": dep }, true));

  // Dafny: compiles and verifies cleanly.
  const dafnyPair = transformModuleDafny(mod);
  const dafny = emitDafnyFile({
    ...dafnyPair.defFile,
    decls: [...(dafnyPair.typesFile?.decls ?? []), ...dafnyPair.defFile.decls],
  });
  assert.match(dafny, /match limit \{ case Some\(i_limit_val\) => \(\(i_limit_val >= 1\) ==> \(clamp\(limit\) == i_limit_val\)\) case None => true \}/, dafny);
  assert.match(dafny, /forall x': nat :: \(\(x' < \|xs\|\) ==> \(quantCapture\(x, xs\) >= xs\[x'\]\)\)/, dafny);
  const dafnyRes = verifyDafnyText(dafny);
  assert.equal(dafnyRes.status, 0, dafnyRes.output);

  // Lean: narrows optional params/results, uses dependent ∀ for checkedUnwrap requires,
  // emits grind_pattern for match-narrowed axioms, avoids _limit_val and quantifier capture,
  // and omits broken empty-conclusion axiom for requires-only externs.
  const leanPair = transformModuleLean(mod);
  assert.ok(leanPair.typesFile, "expected Lean typesFile");
  resetLeanModule();
  const types = emitLeanFile(leanPair.typesFile);
  assert.match(types, /axiom clamp_spec \(limit : Option Int\) : \(\(match limit with \| \.some _ => false \| \.none => true\) → clamp limit = 10\) ∧ \(\(match limit with \| \.some _limit_val => _limit_val ≥ 1 → clamp limit = _limit_val \| \.none => true\)\)\ngrind_pattern clamp_spec => clamp limit/, types);
  assert.match(types, /axiom clamp2_spec \(limit : Option Int\) \(max : Int\) :[\s\S]*?\ngrind_pattern clamp2_spec => clamp2 limit max/, types);
  assert.match(types, /axiom findPos_spec \(x : Int\) : \(\(match findPos x with \| \.some _result_val => _result_val ≥ 1 \| \.none => true\)\)\ngrind_pattern findPos_spec => findPos x/, types);
  assert.match(types, /axiom reqSeq_spec \(limit : Option Int\) : ∀ \(_h\d+ : \(\(match limit with \| \.some _ => true \| \.none => false\)\) = true\), \(\(\(limit\)\.get \(by grind\)\) ≥ 1\) → \(reqSeq limit ≥ 1\)\ngrind_pattern reqSeq_spec => reqSeq limit/, types);
  assert.match(types, /axiom collide_spec \(limit : Option Int\) \(_limit_val : Option Int\) : \(\(match limit with \| \.some _limit_val' => collide limit _limit_val = _limit_val' \| \.none => true\)\)\ngrind_pattern collide_spec => collide limit _limit_val/, types);
  assert.match(types, /∀ x' : Nat, x' < xs\.size → quantCapture x xs ≥ xs\[x'\]!/, types);
  assert.doesNotMatch(types, /reqOnly_spec/, types);

  // Deferred generic optional extern with shadowing const T.
  const deferredMod = narrowModule(resolve(`
export const T = 1;
//@ pure
export function base(): number { return 1; }
//@ extern
export function tagOpt<T>(x?: T): number {
  //@ ensures x !== undefined ==> \\result === base()
  return 0;
}
`, {}, true));
  const deferredLean = transformModuleLean(deferredMod);
  resetLeanModule();
  const deferredTypes = emitLeanFile(deferredLean.typesFile!);
  assert.match(deferredTypes, /axiom tagOpt_spec \{T : Type\} \(x : Option T\) : \(\(match x with \| \.some _x_val => tagOpt x = Pure\.base \| \.none => true\)\)\ngrind_pattern tagOpt_spec => @tagOpt T x/, deferredTypes);
  assert.ok(deferredTypes.indexOf("axiom tagOpt_spec") > deferredTypes.indexOf("end Pure"), deferredTypes);

  // When Lean is available, typecheck and prove all lifted axioms directly.
  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const dir = mkdtempSync(join(tmpdir(), "lsc-extern-lean-579-"));
    try {
      const nullishSrc = readFileSync(fileURLToPath(new URL("../../LemmaScript/Nullish.lean", import.meta.url)), "utf8");
      const stripped = types
        .replace(/import LemmaScript\n/g, "")
        .replace(/import LemmaScript\.Nullish\n/g, "");
      const checkLean = [
        "import Std.Data.HashMap",
        nullishSrc,
        stripped,
        "namespace LS.main",
        "example : Pure.spotGiven = 5 := by unfold Pure.spotGiven; grind",
        "example : Pure.spotUndef = 10 := by unfold Pure.spotUndef; grind",
        "example : Pure.spotClamp2 = 5 := by unfold Pure.spotClamp2; grind",
        "example (x : Nullish Int) : Pure.spotNullish x = 7 := by unfold Pure.spotNullish; grind",
        "example : Pure.spotFallback = 10 := by unfold Pure.spotFallback; grind",
        "example (x : Int) : Pure.spotFindPos x ≥ 0 := by unfold Pure.spotFindPos; grind",
        "example : Pure.spotReqSeq ≥ 1 := by unfold Pure.spotReqSeq; grind",
        "example : Pure.spotReqConj ≥ 1 := by unfold Pure.spotReqConj; grind",
        "example : Pure.spotCollide = 4 := by unfold Pure.spotCollide; grind",
        "example (xs : Array Int) (h : xs.size > 0) : Pure.spotQuant xs ≥ xs[0]! := by unfold Pure.spotQuant; have := quantCapture_spec 2 xs 0; grind",
        "example (m : Std.HashMap String Int) (k : String) (h : m.contains k = true) : Pure.spotMap m k = m.get! k := by unfold Pure.spotMap; grind",
        "end LS.main",
      ].join("\n");
      const checkFile = join(dir, "Check579.lean");
      writeFileSync(checkFile, checkLean);
      const res = spawnSync("lean", [checkFile], { encoding: "utf8", timeout: 60_000 });
      assert.equal(res.status, 0, res.stdout + res.stderr);

      const deferredCheck = join(dir, "CheckDeferred579.lean");
      writeFileSync(deferredCheck, [
        deferredTypes.replace(/import LemmaScript\n/g, ""),
        "namespace LS.main",
        'example : tagOpt (some "hi") = 1 := by grind [Pure.base]',
        "end LS.main",
      ].join("\n"));
      const defRes = spawnSync("lean", [deferredCheck], { encoding: "utf8", timeout: 60_000 });
      assert.equal(defRes.status, 0, defRes.stdout + defRes.stderr);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

test("lifted extern narrowing avoids quantifier capture (P1) and compiles forall-match and _h0 param axioms on Lean (P2)", () => {
  // P1 #1: shadowing `forall(x: Key, ...)` under `x.val !== undefined ==> ...`
  // must NOT rewrite `x.val` inside the quantifier to `_x_val`.
  const shadowForallDep = `
export interface Box { val?: number }
export interface Key { val: number }
//@ ensures x.val !== undefined ==> !forall(x: Key, x.val === 1)
export function shadowForall(x: Box): number { return 0; }
`;
  const shadowForallCaller = `
import { shadowForall, type Box, type Key } from "./dep";
//@ ensures \\result === 5
export function bad(k: Key): number {
  const b: Box = { val: 1 };
  return shadowForall(b) + k.val - k.val;
}
`;
  const sfMod = narrowModule(resolve(shadowForallCaller, { "dep.ts": shadowForallDep }, true));
  const sfDfyPair = transformModuleDafny(sfMod);
  const sfDfy = emitDafnyFile({
    ...sfDfyPair.defFile,
    decls: [...(sfDfyPair.typesFile?.decls ?? []), ...sfDfyPair.defFile.decls],
  });
  assert.match(sfDfy, /forall x': Key :: \(x'\.val == 1\)/, sfDfy);
  assert.notEqual(verifyDafnyText(sfDfy).status, 0, `false proof via shadowed forall must fail:\n${sfDfy}`);

  // P1 #2: generated `_x_val` match binder must NOT capture `exists(_x_val: number, ...)`.
  const captureExistsDep = `
//@ ensures x !== undefined ==> exists(_x_val: number, _x_val === x + 1)
export function captureExists(x?: number): number { return 0; }
`;
  const captureExistsCaller = `
import { captureExists } from "./dep";
//@ ensures \\result === 5
export function bad(): number {
  return captureExists(1);
}
`;
  const ceMod = narrowModule(resolve(captureExistsCaller, { "dep.ts": captureExistsDep }, true));
  const ceDfyPair = transformModuleDafny(ceMod);
  const ceDfy = emitDafnyFile({
    ...ceDfyPair.defFile,
    decls: [...(ceDfyPair.typesFile?.decls ?? []), ...ceDfyPair.defFile.decls],
  });
  assert.match(ceDfy, /case Some\(i_x_val'\) => exists i_x_val: int :: \(i_x_val == \(i_x_val' \+ 1\)\)/, ceDfy);
  assert.notEqual(verifyDafnyText(ceDfy).status, 0, `false proof via captured exists must fail:\n${ceDfy}`);

  // Function-body quantified assertion: `_x_val` inside `//@ assert` under a
  // narrowed `if (x !== undefined)` must not be captured by the match binder.
  const bodyCaptureSrc = `
export function badBody(x?: number): number {
  if (x !== undefined) {
    //@ assert !exists(_x_val: number, _x_val === x + 1)
  }
  return 0;
}
`;
  const bcMod = narrowModule(resolve(bodyCaptureSrc, {}, true));
  const bcDfyPair = transformModuleDafny(bcMod);
  const bcDfy = emitDafnyFile({
    ...bcDfyPair.defFile,
    decls: [...(bcDfyPair.typesFile?.decls ?? []), ...bcDfyPair.defFile.decls],
  });
  assert.match(bcDfy, /case Some\(i_x_val'\) =>[\s\S]*assert !\(exists i_x_val: int :: \(i_x_val == \(i_x_val' \+ 1\)\)\)/, bcDfy);
  assert.notEqual(verifyDafnyText(bcDfy).status, 0, `false proof via body quantified assertion capture must fail:\n${bcDfy}`);

  // P2 #1 & #2: top-level forall containing a narrowed match AND parameter named `_h0`.
  const leanEdgeDep = `
export function quantMatch(xs: number[], limit?: number): number {
  //@ ensures forall(i: nat, i < xs.length ==> limit !== undefined ==> \\result >= xs[i] + limit)
  return 0;
}

export function hypParam(_h0?: number): number {
  //@ requires _h0 !== undefined
  //@ requires _h0 >= 1
  //@ ensures \\result >= 1
  return _h0 ?? 1;
}
`;
  const leanEdgeCaller = `
import { quantMatch, hypParam } from "./dep";
//@ requires xs.length > 0
//@ ensures \\result >= xs[0] + 5
export function useQuant(xs: number[]): number { return quantMatch(xs, 5); }
//@ ensures \\result >= 1
export function useHyp(): number { return hypParam(3); }
`;
  const leMod = narrowModule(resolve(leanEdgeCaller, { "dep.ts": leanEdgeDep }, true));
  const leLean = transformModuleLean(leMod);
  resetLeanModule();
  const leTypes = emitLeanFile(leLean.typesFile!);
  assert.match(leTypes, /axiom quantMatch_spec \(xs : Array Int\) \(limit : Option Int\) : _root_\.id \(∀ i : Nat, i < xs\.size → \(match limit with \| \.some _limit_val => quantMatch xs limit ≥ xs\[i\]! \+ _limit_val \| \.none => true\)\)\ngrind_pattern quantMatch_spec => quantMatch xs limit/, leTypes);
  assert.match(leTypes, /axiom hypParam_spec \(_h0 : Option Int\) : ∀ \(_h0' : \(\(match _h0 with \| \.some _ => true \| \.none => false\)\) = true\), \(\(\(_h0\)\.get \(by grind\)\) ≥ 1\) → \(hypParam _h0 ≥ 1\)\ngrind_pattern hypParam_spec => hypParam _h0/, leTypes);

  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const dir = mkdtempSync(join(tmpdir(), "lsc-extern-lean-596-"));
    try {
      // Lean P2 checks compile and discharge automatically under grind.
      const p2File = join(dir, "CheckP2.lean");
      writeFileSync(p2File, [
        leTypes.replace(/import LemmaScript\n/g, ""),
        "namespace LS.main",
        "example (xs : Array Int) (h : xs.size > 0) : Pure.useQuant xs ≥ xs[0]! + 5 := by unfold Pure.useQuant; grind",
        "example (xs : Array Int) (h : 0 < xs.size) : quantMatch xs (some 5) ≥ xs[0]! + 5 := quantMatch_spec xs (some 5) 0 h",
        "example : Pure.useHyp ≥ 1 := by unfold Pure.useHyp; grind",
        "end LS.main",
      ].join("\n"));
      const p2Res = spawnSync("lean", [p2File], { encoding: "utf8", timeout: 60_000 });
      assert.equal(p2Res.status, 0, p2Res.stdout + p2Res.stderr);

      // Lean P1 checks: both axioms compile cleanly AND fail to prove `bad = 5`.
      for (const [label, m, goal] of [
        ["shadowForall", sfMod, "example (k : Key) : Pure.bad k = 5 := by unfold Pure.bad; grind"],
        ["captureExists", ceMod, "example : Pure.bad = 5 := by unfold Pure.bad; grind"],
      ] as const) {
        const leanPair = transformModuleLean(m);
        resetLeanModule();
        const t = emitLeanFile(leanPair.typesFile!).replace(/import LemmaScript\n/g, "");
        const f = join(dir, `Check_${label}.lean`);
        writeFileSync(f, `${t}\nnamespace LS.main\n${goal}\nend LS.main\n`);
        const r = spawnSync("lean", [f], { encoding: "utf8", timeout: 60_000 });
        assert.notEqual(r.status, 0, `${label}: false proof must fail in Lean:\n${t}`);
        assert.match(r.stdout + r.stderr, /`grind` failed/, `${label}: expected grind failure (not lookup error):\n${r.stdout + r.stderr}`);
        // Confirm the axiom itself compiles (only the false `example` fails).
        const okFile = join(dir, `Ok_${label}.lean`);
        writeFileSync(okFile, t);
        const okRes = spawnSync("lean", [okFile], { encoding: "utf8", timeout: 60_000 });
        assert.equal(okRes.status, 0, `${label}: axiom itself must typecheck in Lean:\n${okRes.stdout + okRes.stderr}\n${t}`);
      }
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});
