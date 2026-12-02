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
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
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

test("parameter defaults reject dropped-default false postconditions and stay pure (#436)", () => {
  // Exact issue #436 repro #1: pure callee stays transparent, false claim fails, true claim verifies.
  const trueSrc = `//@ verify
function withDefault(x: number | undefined = 10): number {
  return x ?? 0;
}
//@ verify
//@ ensures \\result === 10
export function defaultParamOk(): number {
  return withDefault(undefined);
}
//@ verify
//@ ensures \\result === 10
export function defaultParamOmitted(): number {
  return withDefault();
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

  // Null passed to a nullish defaulted parameter must NOT trigger the default.
  const nullParamFalse = `//@ verify
function keepNull(x: number | null | undefined = 10): number | null {
  return x;
}
//@ verify
//@ ensures \\result === 10
export function nullTriggersDefault(): number | null {
  return keepNull(null);
}`;
  const badNull = verifyDafny(nullParamFalse);
  assert.notEqual(badNull.status, 0, badNull.output);
  assert.match(badNull.output, /Error: a postcondition could not be proved/, badNull.output);
});

test("object destructuring defaults reject false postconditions and preserve null (#436)", () => {
  // Exact issue #436 repro #2.
  const falseUndef = `interface Cfg { limit?: number; }
//@ verify
//@ requires c.limit === undefined
//@ ensures \\result === undefined
export function readLimitFalse(c: Cfg): number | undefined {
  const { limit = 10 } = c;
  return limit;
}`;
  const badUndef = verifyDafny(falseUndef);
  assert.notEqual(badUndef.status, 0, badUndef.output);
  assert.match(badUndef.output, /Error: a postcondition could not be proved/, badUndef.output);

  const falseNull = `interface NullCfg { limit?: number | null; }
//@ verify
//@ requires c.limit === null
//@ ensures \\result === 10
export function readNullLimitFalse(c: NullCfg): number | null {
  const { limit = 10 } = c;
  return limit;
}`;
  const badNull = verifyDafny(falseNull);
  assert.notEqual(badNull.status, 0, badNull.output);
  assert.match(badNull.output, /Error: a postcondition could not be proved/, badNull.output);
});

test("array and tuple destructuring defaults reject false claims on in-bounds null (#436)", () => {
  const nullishArrayFalse = `//@ verify
//@ requires xs.length === 1 && xs[0] === null
//@ ensures \\result === true
export function nullishArrayFalseClaim(xs: (number | null | undefined)[]): boolean {
  const [x = 42] = xs;
  return x === 42;
}`;
  const badNullish = verifyDafny(nullishArrayFalse);
  assert.notEqual(badNullish.status, 0, badNullish.output);
  assert.match(badNullish.output, /Error: a postcondition could not be proved/, badNullish.output);

  const nullableArrayFalse = `//@ verify
//@ requires xs.length === 1 && xs[0] === null
//@ ensures \\result === true
export function nullableArrayFalseClaim(xs: (number | null)[]): boolean {
  const [x = 42] = xs;
  return x === 42;
}`;
  const badNullable = verifyDafny(nullableArrayFalse);
  assert.notEqual(badNullable.status, 0, badNullable.output);
  assert.match(badNullable.output, /Error: a postcondition could not be proved/, badNullable.output);

  const tupleNullFalse = `//@ verify
//@ requires pair[0] === null
//@ ensures \\result === true
export function tupleNullFalseClaim(pair: [number | null | undefined, string]): boolean {
  const [x = 42] = pair;
  return x === 42;
}`;
  const badTuple = verifyDafny(tupleNullFalse);
  assert.notEqual(badTuple.status, 0, badTuple.output);
  assert.match(badTuple.output, /Error: a postcondition could not be proved/, badTuple.output);
});

test("unsupported destructuring defaults fail closed (#436)", () => {
  // Unconstrained generic array element could be instantiated with undefined.
  assert.throws(
    () => compile(`//@ verify
export function genericArr<T>(xs: T[], fallback: T): T {
  const [x = fallback] = xs;
  return x;
}`, "dafny"),
    /nullish reached transform/,
  );

  // for-of destructuring default must not be silently dropped.
  assert.throws(
    () => compile(`//@ verify
export function forOfDefault(pairs: [string, number | undefined][]): number {
  let sum = 0;
  for (const [, v = 1] of pairs) {
    sum = sum + v;
  }
  return sum;
}`, "dafny"),
    /default value in for-of destructuring not yet supported/,
  );
});
