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

function resolve(source: string, dependencies: Record<string, string> = {}) {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    moduleResolution: ModuleResolutionKind.NodeJs,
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

test("lifted cross-file contracts validate helper and type bindings after extern discovery (#307)", () => {
  const provider = `
export function isPos(n: number): boolean {
  return n > 0;
}
export function bump(n: number): number {
  //@ requires n >= 0
  //@ ensures isPos(\\result)
  return n + 1;
}
`;

  // 1. Two-module `tag` counterexample: providerA's `tag` vs providerC's `tag`
  //    brought in via providerB's `touch()`, rejected in both call orders.
  const twoModuleTagDeps = {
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
  for (const [label, body] of [
    ["read before touch", `const a = read(); const _ = touch(); return a;`],
    ["touch before read", `const _ = touch(); return read();`],
  ]) {
    assert.throws(() => resolve(`
import { read, tag } from "./providerA";
import { touch } from "./providerB";
//@ ensures \\result < 0
export function bad(): number { ${body} }
`, twoModuleTagDeps), /Cross-file extern 'read'.*'tag'.*collides with a different extern/, label);
  }

  // 2. Quantifier user-defined binder types (provider Box vs caller Box) and
  //    empty-collection user type args fail closed; primitive binders remain allowed.
  const quantTypeProvider = `
type Box = {
  //@ type nat
  value: number;
};
export function ok(n: number): boolean { return n >= 0; }
//@ ensures forall(b: Box, ok(b.value))
export function prove(): boolean { return true; }
`;
  assert.throws(() => resolve(`
import { prove, ok } from "./provider";
type Box = { value: number };
export function touchOk(n: number): boolean { return ok(n); }
//@ ensures \\result
export function use(b: Box): boolean {
  const _ = prove();
  return b.value >= 0;
}
`, { "provider.ts": quantTypeProvider }), /Cross-file extern 'prove'.*user-defined type 'Box'/);

  assert.throws(() => resolve(`
import { empty } from "./provider";
export function use(): boolean { return empty(); }
`, {
    "provider.ts": `
type Box = { value: number };
//@ ensures new Set<Box>().size === 0
export function empty(): boolean { return true; }
`,
  }), /Cross-file extern 'empty'.*user-defined type 'Box'/);

  {
    const mod = narrowModule(resolve(`
import { allPos, ok } from "./provider";
export function use(n: number): boolean {
  const _ = allPos();
  return ok(n);
}
`, {
      "provider.ts": `
export function ok(n: number): boolean { return n >= 0; }
//@ ensures forall(n: nat, ok(n))
export function allPos(): boolean { return true; }
`,
    }));
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, res.output);
  }

  // 3. Unavailable helper in a lifted contract reports a clear diagnostic naming contract and helper.
  assert.throws(() => resolve(`
import { bump } from "./provider";
//@ requires n >= 0
export function use(n: number): number { return bump(n); }
`, { "provider.ts": provider }), /Cross-file extern 'bump'.*'isPos'.*not emitted as an extern/);

  // 4. Caller-local capture, unrelated third-module import, constant capture, and renamed helper fail closed.
  assert.throws(() => resolve(`
import { bump } from "./provider";
function isPos(n: number): boolean { return n < 0; }
//@ requires n >= 0
export function bad(n: number): number { return bump(n); }
`, { "provider.ts": provider }), /Cross-file extern 'bump'.*'isPos'.*collides with a different binding/);

  assert.throws(() => resolve(`
import { bump } from "./provider";
import { isPos } from "./other";
//@ requires n >= 0
export function bad(n: number): boolean { return isPos(bump(n)); }
`, {
    "provider.ts": provider,
    "other.ts": `export function isPos(n: number): boolean { return n < 0; }`,
  }), /Cross-file extern 'bump'.*'isPos'.*collides with a different binding/);

  const constProvider = `
const LIMIT = 1;
//@ ensures \\result === LIMIT
export function getLimit(): number { return LIMIT; }
`;
  assert.throws(() => resolve(`
import { getLimit } from "./provider";
const LIMIT = 2;
//@ ensures \\result === 2
export function bad(): number { return getLimit(); }
`, { "provider.ts": constProvider }), /Cross-file extern 'getLimit'.*'LIMIT'.*collides with a different binding/);

  assert.throws(() => resolve(`
import { bump, isPos as checkPos } from "./provider";
//@ requires n >= 0
export function bad(n: number): boolean { return checkPos(bump(n)); }
`, { "provider.ts": provider }), /Cross-file extern 'bump'.*'isPos'.*not emitted as an extern/);

  // 5. Built-in spec predicate perm(a, b) remains allowed in lifted contracts.
  {
    const permMod = narrowModule(resolve(`
import { reorder } from "./provider";
//@ ensures perm(\\result, xs)
export function wrap(xs: number[]): number[] { return reorder(xs); }
`, {
      "provider.ts": `
//@ ensures perm(\\result, xs)
export function reorder(xs: number[]): number[] { return xs; }
`,
    }));
    const dafnyOut = transformModuleDafny(permMod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, res.output);
  }

  // 6. Same-declaration opaque predicates (Henri's wellFormed pattern) verify in both call orders.
  const opaquePredicateProvider = `
function elemOk(n: number): boolean { return n >= 0; }
export function wellFormed(xs: number[]): boolean {
  //@ decreases xs.length
  if (xs.length === 0) return true;
  return elemOk(xs[0]) && wellFormed(xs.slice(1));
}
export function initialSeq(): number[] {
  //@ ensures wellFormed(\\result)
  //@ ensures \\result.length === 0
  return [];
}
export function appendSeq(xs: number[], x: number): number[] {
  //@ requires wellFormed(xs)
  //@ requires x >= 0
  //@ ensures wellFormed(\\result)
  return [...xs, x];
}
`;
  for (const [label, source] of [
    ["predicate called before builders", `
import { wellFormed, initialSeq, appendSeq } from "./provider";
export function check(xs: number[]): boolean { return wellFormed(xs); }
//@ requires x >= 0
//@ ensures wellFormed(\\result)
export function step(x: number): number[] { return appendSeq(initialSeq(), x); }
`],
    ["builders called before predicate", `
import { wellFormed, initialSeq, appendSeq } from "./provider";
//@ requires x >= 0
//@ ensures wellFormed(\\result)
export function step(x: number): number[] { return appendSeq(initialSeq(), x); }
export function check(xs: number[]): boolean { return wellFormed(xs); }
`],
  ]) {
    const mod = narrowModule(resolve(source, { "provider.ts": opaquePredicateProvider }));
    assert.ok(mod.externs.some(e => e.flat === "wellFormed"), `${label}: wellFormed must stay an opaque extern`);
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, `${label}:\n${res.output}`);
  }

  // 7. Namespace-qualified helper calls (`predicates.tag(...)`) verify when both files
  //    resolve to the same declaration and fail closed when bound to a different module.
  const nsDeps = {
    "predicates.ts": `export function tag(n: number): boolean { return n >= 0; }`,
    "otherPredicates.ts": `//@ ensures \\result === (n < 0)\nexport function tag(n: number): boolean { return n < 0; }`,
    "provider.ts": `
import * as predicates from "./predicates";
//@ ensures predicates.tag(\\result)
export function read(): number { return 1; }
`,
  };
  for (const [label, body] of [
    ["read before predicates.tag", `const v = read(); return predicates.tag(v) ? v : v;`],
    ["predicates.tag before read", `const _ = predicates.tag(0); return read();`],
  ]) {
    const mod = narrowModule(resolve(`
import * as predicates from "./predicates";
import { read } from "./provider";
//@ ensures predicates.tag(\\result)
export function use(): number { ${body} }
`, nsDeps));
    assert.ok(mod.externs.some(e => e.qualified === "predicates.tag"), `${label}: predicates.tag extern expected`);
    const dafnyOut = transformModuleDafny(mod);
    const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
    const res = verifyDafnyText(dafny);
    assert.equal(res.status, 0, `${label}:\n${res.output}`);
  }
  for (const [label, body] of [
    ["mismatched: read before predicates.tag", `const v = read(); return predicates.tag(v) ? v : v;`],
    ["mismatched: predicates.tag before read", `const _ = predicates.tag(0); return read();`],
  ]) {
    assert.throws(() => resolve(`
import * as predicates from "./otherPredicates";
import { read } from "./provider";
//@ ensures \\result < 0
export function bad(): number { ${body} }
`, nsDeps), /Cross-file extern 'read'.*'predicates\.tag'.*collides with a different/, label);
  }
});
