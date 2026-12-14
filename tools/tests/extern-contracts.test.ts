import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function resolve(source: string, dependencies: Record<string, string> = {}, strict = false) {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    moduleResolution: ModuleResolutionKind.NodeJs,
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
    moduleResolution: ModuleResolutionKind.NodeJs,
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

test("lifted extern contracts reject bare helper calls bound to a different extern (#307)", () => {
  const deps = {
    "providerA.ts": `
export function tag(n: number): boolean { return n >= 0; }
//@ ensures tag(\\result)
export function read(): number { return 1; }
`,
    "providerC.ts": `
//@ ensures \\result === (n < 0)
export function tag(n: number): boolean { return n < 0; }
`,
    "providerB.ts": `
import { tag } from "./providerC";
export function touch(): number { return tag(0) ? 1 : 0; }
`,
  };

  // 1. Two-module `read`/`touch` false-proof reproducer in both call orders:
  //    providerA's `tag` appears only in read's annotation while `touch()` emits
  //    providerC's `tag` (`n < 0`).
  for (const [label, body] of [
    ["read before touch", `const a = read(); const _ = touch(); return a;`],
    ["touch before read", `const _ = touch(); return read();`],
  ]) {
    assert.throws(() => resolve(`
import { read } from "./providerA";
import { touch } from "./providerB";
//@ ensures \\result < 0
export function bad(): number { ${body} }
`, deps), /extern read: \/\/@ ensures tag\(\\result\): extern 'tag' does not match/, label);
  }

  // 2. Caller directly importing a different module's `tag`, in both call orders.
  for (const [label, body] of [
    ["read before foreign tag", `const a = read(); const _ = tag(a); return a;`],
    ["foreign tag before read", `const _ = tag(0); return read();`],
  ]) {
    assert.throws(() => resolve(`
import { read } from "./providerA";
import { tag } from "./providerC";
//@ ensures \\result < 0
export function bad(): number { ${body} }
`, deps), /extern read: \/\/@ ensures tag\(\\result\): extern 'tag' does not match/, label);
  }

  // 3. Same-file `//@ extern` shadowing a provider's helper name is also rejected.
  assert.throws(() => resolve(`
import { read } from "./providerA";
//@ extern
//@ ensures \\result === (n < 0)
declare function tag(n: number): boolean;
//@ ensures \\result < 0
export function bad(): number { return read(); }
`, deps), /extern read: \/\/@ ensures tag\(\\result\): extern 'tag' does not match/);

  // 4. Same-declaration opaque externs (Henri's wellFormed pattern) verify in both call orders.
  for (const [label, body] of [
    ["read before matching tag", `const a = read(); return tag(a);`],
    ["matching tag before read", `const _ = tag(0); return tag(read());`],
  ]) {
    const mod = narrowModule(resolve(`
import { read, tag } from "./providerA";
//@ ensures \\result
export function ok(): boolean { ${body} }
`, deps));
    assert.ok(mod.externs.some(e => e.flat === "tag"), `${label}: opaque tag extern expected`);
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, `${label}:\n${res.output}`);
  }

  // 5. Project-wide global helper (declared in globals.ts) resolves to the same declaration on both sides.
  {
    const mod = narrowModule(resolve(`
import { read } from "./provider";
//@ ensures \\result
export function ok(): boolean { return nonneg(read()); }
`, {
      "globals.ts": `function nonneg(n: number): boolean { return n >= 0; }`,
      "provider.ts": `//@ ensures nonneg(\\result)\nexport function read(): number { return 1; }`,
    }));
    assert.ok(mod.externs.some(e => e.flat === "nonneg"), "project global nonneg extern expected");
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, res.output);
  }

  // 6. Explicit bare //@ extern exported by the caller and imported by the provider matches.
  {
    const mod = narrowModule(resolve(`
import { read } from "./provider";
//@ extern
export function tag(n: number): boolean { return n >= 0; }
//@ ensures \\result
export function ok(): boolean { return tag(read()); }
`, {
      "provider.ts": `
import { tag } from "./main";
//@ ensures tag(\\result)
export function read(): number { return 1; }
`,
    }));
    assert.ok(mod.externs.some(e => e.flat === "tag"), "caller //@ extern tag expected");
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, res.output);
  }

  // 7. Lexical scope inside a namespace shadows a file-level helper of the same name.
  //    Outer tag(n) means n < 0, Inner.tag(n) means n >= 0, and Inner.read() returns 1
  //    and promises tag(\result). A caller using Inner.read() and outer tag must be rejected.
  {
    const nsDeps = {
      "provider.ts": `
//@ ensures \\result === (n < 0)
export function tag(n: number): boolean { return n < 0; }
export namespace Inner {
  export function tag(n: number): boolean { return n >= 0; }
  //@ ensures tag(\\result)
  export function read(): number { return 1; }
}
`,
    };
    for (const [label, body] of [
      ["Inner.read before outer tag", `const a = Inner.read(); const _ = tag(a); return a;`],
      ["outer tag before Inner.read", `const _ = tag(0); return Inner.read();`],
    ]) {
      assert.throws(() => resolve(`
import { Inner, tag } from "./provider";
//@ ensures \\result < 0
export function bad(): number { ${body} }
`, nsDeps), /extern Inner\.read: \/\/@ ensures tag\(\\result\): extern 'tag' does not match/, label);
    }
  }

  // 8. Distinct helpers discovered recursively inside extern bodies do not fail
  //    when no lifted contract references the colliding name.
  {
    const mod = narrowModule(resolve(`
import { a } from "./modA";
import { b } from "./modB";
//@ ensures \\result > 0
export function ok(): number { return a() + b(); }
`, {
      "helperA.ts": `export function helper(): number { return 1; }`,
      "helperB.ts": `export function helper(): number { return 2; }`,
      "modA.ts": `
import { helper } from "./helperA";
//@ ensures \\result > 0
export function a(): number { return helper(); }
`,
      "modB.ts": `
import { helper } from "./helperB";
//@ ensures \\result > 0
export function b(): number { return helper(); }
`,
    }));
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, res.output);
  }

  // 9. Renamed imported overloads (#506) keep their selected source declaration
  //    for contract binding checks and preserve overload renaming on repeated calls.
  {
    const ovDeps = {
      "provider.ts": `
export function tag(n: number): boolean { return n >= 0; }
export function read(x: number): number;
export function read(x: string): string;
//@ ensures tag(\\result)
export function read(x: number | string): number | string { return x; }
`,
      "foreign.ts": `
//@ ensures \\result === (n < 0)
export function tag(n: number): boolean { return n < 0; }
`,
    };
    const mod = narrowModule(resolve(`
import { read, tag } from "./provider";
//@ ensures \\result
export function ok(): boolean {
  const a = read(1);
  const b = read(2);
  return tag(a) && tag(b);
}
`, ovDeps));
    assert.ok(mod.externs.some(e => e.flat.startsWith("read_overload")), "renamed overload extern expected");
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, res.output);

    assert.throws(() => resolve(`
import { read } from "./provider";
import { tag } from "./foreign";
//@ ensures \\result < 0
export function bad(): number {
  const a = read(1);
  const b = read(2);
  const _ = tag(a);
  return b;
}
`, ovDeps), /extern read_overload\d+: \/\/@ ensures tag\(\\result\): extern 'tag' does not match/);
  }
});
