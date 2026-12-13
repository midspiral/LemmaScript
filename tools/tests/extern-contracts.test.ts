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

function compileBackends(source: string, dependencies: Record<string, string> = {}) {
  const mod = narrowModule(resolve(source, dependencies));
  const dafnyOut = transformModuleDafny(mod);
  const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
  resetLeanModule();
  const leanOut = transformModuleLean(mod);
  const lean = [leanOut.typesFile ? emitLeanFile(leanOut.typesFile) : "", emitLeanFile(leanOut.defFile)].filter(Boolean).join("\n\n");
  return { dafny, lean };
}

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
  for (const name of ["natId", "countId"]) {
    const caller = `
import { ${name} } from "./dep";

//@ ensures \\result >= 0
export function spot(k: number): number {
  return ${name}(k);
}
`;
    const { dafny, lean } = compileBackends(caller, { "dep.ts": dep });
    assert.match(lean, new RegExp(`opaque ${name} \\(n : Nat\\) : Int`), lean);
    assert.match(lean, new RegExp(`@\\[grind\\] axiom ${name}_spec \\(n : Nat\\) :`), lean);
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

//@ ensures \\result >= 0
export function badSameFile(k: number): number {
  return extNat(k) + extCount(k);
}
`;
  const sf = compileBackends(sameFile);
  assert.match(sf.lean, /opaque extNat \(n : Nat\) : Int/, sf.lean);
  assert.match(sf.lean, /opaque extCount \(n : Nat\) : Int/, sf.lean);
  const sfRes = verifyDafnyText(sf.dafny);
  assert.notEqual(sfRes.status, 0, sfRes.output);
  assert.match(sfRes.output, /subset constraints of 'nat'/, sfRes.output);
});

test("cross-file //@ type alias lowering handles compound types and falls back on non-modeled shapes (#469)", () => {
  const dep = `
type LocalKey = string;
//@ type nat
export type Count = number;
export type Count2 = Count;
export type Box<T> = { value: T };

export function mixed(m: Map<LocalKey, Count>, pair: readonly [Count, string], opt?: Count2): Count2 { return pair[0]; }
export function unionWithCount(x: Count | number): number { return x; }
export function genericWithCount(b: Box<Count>): number { return b.value; }
export function inlineObjWithCount(o: { n: Count }): number { return o.n; }
`;
  const caller = `
import { mixed, unionWithCount, genericWithCount, inlineObjWithCount, type Box } from "./dep";

//@ type k nat
export function useAll(m: Map<string, number>, k: number, b: Box<number>, o: { n: number }): number {
  //@ type m Map<string,nat>
  return mixed(m, [k, "a"]) + unionWithCount(k) + genericWithCount(b) + inlineObjWithCount(o);
}
`;
  const { dafny, lean } = compileBackends(caller, { "dep.ts": dep });
  assert.match(lean, /opaque mixed \(m : Std\.HashMap String Nat\) \(pair : Nat × String\) \(opt : Option Nat\) : Nat/, lean);
  assert.match(dafny, /function \{:axiom\} mixed\(m: map<string, nat>, pair: \(nat, string\), opt: Option<nat>\): nat/, dafny);
  assert.match(dafny, /function \{:axiom\} unionWithCount\(x: int\): int/, dafny);
  assert.match(dafny, /function \{:axiom\} genericWithCount\(b: Box<number>\): int/, dafny);
  assert.match(dafny, /function \{:axiom\} inlineObjWithCount\(o: i__type\): int/, dafny);
  assert.doesNotMatch(dafny, /\{ n: Count \}/, dafny);
});
