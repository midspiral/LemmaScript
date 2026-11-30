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
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/defaults.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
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
  const dir = mkdtempSync(join(tmpdir(), "lsc-defaults-"));
  try {
    const p = join(dir, "defaults.dfy");
    writeFileSync(p, compile(tsText, "dafny"));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("default parameter values are applied when undefined is passed (#436)", () => {
  const trueSrc = `//@ verify
//@ ensures x === undefined ==> \\result === 10
function withDefault(x: number | undefined = 10): number {
  return x ?? 0;
}
//@ verify
//@ ensures \\result === 10
export function defaultParamOk(): number {
  return withDefault(undefined);
}`;
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseSrc = `//@ verify
function withDefault(x: number | undefined = 10): number {
  return x ?? 0;
}
//@ verify
//@ ensures \\result === 0
export function defaultParamBug(): number {
  return withDefault(undefined);
}`;
  const bad = verifyDafny(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compile(trueSrc, "lean");
  assert.match(lean, /x := some 10|x := Option\.some 10/, lean);
});

test("object and array destructuring defaults are preserved and distinguish undefined from null (#436)", () => {
  const trueSrc = `interface Cfg { limit?: number; }
interface NullCfg { limit?: number | null; }
//@ verify
//@ requires c.limit === undefined
//@ ensures \\result === 10
export function readLimit(c: Cfg): number {
  const { limit = 10 } = c;
  return limit;
}
//@ verify
//@ requires c.limit === null
//@ ensures \\result === null
export function readNullLimit(c: NullCfg): number | null {
  const { limit = 10 } = c;
  return limit;
}
//@ verify
//@ requires arr.length === 0
//@ ensures \\result === 42
export function readFirstDefault(arr: number[]): number {
  const [first = 42] = arr;
  return first;
}
//@ verify
//@ requires arr.length === 1 && arr[0] === undefined
//@ ensures \\result === 42
export function readOptElemDefault(arr: (number | undefined)[]): number {
  const [first = 42] = arr;
  return first;
}`;
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseSrc = `interface Cfg { limit?: number; }
//@ verify
//@ requires c.limit === undefined
//@ ensures \\result === undefined
export function readLimitFalse(c: Cfg): number | undefined {
  const { limit = 10 } = c;
  return limit;
}`;
  const bad = verifyDafny(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compile(trueSrc, "lean");
  assert.match(lean, /match c\.limit with/, lean);
});

test("array destructuring default preserves in-bounds null on (T | null | undefined)[] (#436)", () => {
  const trueSrc = `//@ verify
//@ requires xs.length === 1 && xs[0] === null
//@ ensures \\result === false
export function nullishArrayPreservesNull(xs: (number | null | undefined)[]): boolean {
  const [x = 42] = xs;
  return x === 42;
}
//@ verify
//@ requires xs.length === 1 && xs[0] === undefined
//@ ensures \\result === true
export function nullishArrayReplacesUndef(xs: (number | null | undefined)[]): boolean {
  const [x = 42] = xs;
  return x === 42;
}
//@ verify
//@ requires xs.length === 0
//@ ensures \\result === true
export function nullishArrayReplacesOob(xs: (number | null | undefined)[]): boolean {
  const [x = 42] = xs;
  return x === 42;
}`;
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseSrc = `//@ verify
//@ requires xs.length === 1 && xs[0] === null
//@ ensures \\result === true
export function nullishArrayFalseClaim(xs: (number | null | undefined)[]): boolean {
  const [x = 42] = xs;
  return x === 42;
}`;
  const bad = verifyDafny(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compile(trueSrc, "lean");
  assert.match(lean, /isUndefined/, lean);
});
