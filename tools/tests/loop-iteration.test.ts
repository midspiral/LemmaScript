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
  const sf = project.createSourceFile("/loops.ts", tsText, { overwrite: true });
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
  const dir = mkdtempSync(join(tmpdir(), "lsc-loops-"));
  try {
    const p = join(dir, "loops.dfy");
    writeFileSync(p, compile(tsText, "dafny"));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("for..in rejects arrays, sets, and Maps while allowing Record objects (#423)", () => {
  const arrForIn = `//@ verify
export function joinKeys(arr: string[]): string {
  let out = "";
  for (const k in arr) {
    out = out + k;
  }
  return out;
}`;
  const mapForIn = `//@ verify
export function mapKeys(m: Map<string, number>): number {
  let n = 0;
  for (const k in m) {
    if (k.length >= 0) n = n + 1;
  }
  return n;
}`;
  const numRecForIn = `//@ verify
//@ ensures \\result === false
export function findsZero(r: Record<number, number>): boolean {
  for (const k in r) {
    if (k) {
      if (-k === 0) return true;
    }
  }
  return false;
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(arrForIn, backend), /Unsupported for\.\.in/);
    assert.throws(() => compile(mapForIn, backend), /Unsupported for\.\.in/);
    assert.throws(() => compile(numRecForIn, backend), /Unsupported for\.\.in.*string keys/);
  }

  const recForIn = `//@ verify
//@ ensures \\result >= 0
export function countKeys(rec: Record<string, number>): number {
  let n = 0;
  for (const k in rec) {
    //@ invariant n >= 0
    if (k.length >= 0) {
      n = n + 1;
    }
  }
  return n;
}
//@ verify
//@ ensures \\result >= 0
export function countAnnotatedKeys(r: Record<string, number>): number {
  //@ type r Record<string,int>
  let n = 0;
  for (const k in r) {
    //@ invariant n >= 0
    if (k.length >= 0) {
      n = n + 1;
    }
  }
  return n;
}`;
  const ok = verifyDafny(recForIn);
  assert.equal(ok.status, 0, ok.output);
});

test("Object.values and Object.entries in for..of reject Map and Array while allowing Record (#424)", () => {
  const mapValues = `//@ verify
export function sumObjValues(m: Map<string, number>): number {
  let sum = 0;
  for (const v of Object.values(m)) {
    sum = sum + (v as number);
  }
  return sum;
}`;
  const mapEntries = `//@ verify
export function sumObjEntries(m: Map<string, number>): number {
  let sum = 0;
  for (const [, v] of Object.entries(m)) {
    sum = sum + (v as number);
  }
  return sum;
}`;
  const arrValues = `//@ verify
export function sumArrValues(arr: number[]): number {
  let sum = 0;
  for (const v of Object.values(arr)) {
    sum = sum + v;
  }
  return sum;
}`;
  const numRecEntries = `//@ verify
export function sumNumRecEntries(r: Record<number, number>): number {
  let sum = 0;
  for (const [, v] of Object.entries(r)) {
    sum = sum + v;
  }
  return sum;
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(mapValues, backend), /Unsupported Object\.values\(\)/);
    assert.throws(() => compile(mapEntries, backend), /Unsupported Object\.entries\(\)/);
    assert.throws(() => compile(arrValues, backend), /Unsupported Object\.values\(\)/);
    assert.throws(() => compile(numRecEntries, backend), /Unsupported Object\.entries\(\).*string keys/);
  }

  const recValues = `//@ verify
//@ requires rec["a"] === 10
//@ ensures \\result >= 0
export function sumRecValues(rec: Record<string, number>): number {
  let sum = 0;
  for (const v of Object.values(rec)) {
    //@ invariant sum >= 0
    if (v >= 0) sum = sum + v;
  }
  return sum;
}
//@ verify
//@ ensures \\result >= 0
export function sumNumRecValues(r: Record<number, number>): number {
  let sum = 0;
  for (const v of Object.values(r)) {
    //@ invariant sum >= 0
    if (v >= 0) sum = sum + v;
  }
  return sum;
}`;
  const ok = verifyDafny(recValues);
  assert.equal(ok.status, 0, ok.output);
});

test("for..of snapshots reassigned collection and rejects in-loop mutation (#439)", () => {
  const reassignTrue = `//@ verify
//@ ensures \\result === 3
export function sumAfterReassign(): number {
  let arr = [1, 2];
  let sum = 0;
  for (const x of arr) {
    //@ invariant _x_idx === 0 ==> sum === 0
    //@ invariant _x_idx === 1 ==> sum === 1
    //@ invariant _x_idx === 2 ==> sum === 3
    sum += x;
    arr = [100, 100];
  }
  return sum;
}`;
  const ok = verifyDafny(reassignTrue);
  assert.equal(ok.status, 0, ok.output);

  const reassignFalse = `//@ verify
//@ ensures \\result === 101
export function sumAfterReassignFalse(): number {
  let arr = [1, 2];
  let sum = 0;
  for (const x of arr) {
    //@ invariant arr.length === 2
    sum += x;
    arr = [100, 100];
  }
  return sum;
}`;
  const bad = verifyDafny(reassignFalse);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const leanSnap = compile(reassignTrue, "lean");
  assert.match(leanSnap, /let _x_iter := arr/, leanSnap);

  const pushInLoop = `//@ verify
export function pushInForOf(): number {
  const arr = [10];
  let count = 0;
  for (const x of arr) {
    count += 1;
    if (x === 10) arr.push(20);
  }
  return count;
}`;
  const setAddInLoop = `//@ verify
export function addInForOfSet(): number {
  const s = new Set<number>([1]);
  let count = 0;
  for (const x of s) {
    count += 1;
    if (x === 1) s.add(2);
  }
  return count;
}`;
  const indexWriteInLoop = `//@ verify
export function mutateElemInForOf(): number {
  const arr = [1, 2];
  let sum = 0;
  for (const x of arr) {
    sum += x;
    arr[1] = 100;
  }
  return sum;
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(pushInLoop, backend), /Cannot mutate iterated collection 'arr' inside a for\.\.of loop/);
    assert.throws(() => compile(setAddInLoop, backend), /Cannot mutate iterated collection 's' inside a for\.\.of loop/);
    assert.throws(() => compile(indexWriteInLoop, backend), /Cannot mutate iterated collection 'arr' inside a for\.\.of loop/);
  }
});
