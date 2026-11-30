import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compile(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/mutating.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  }
  return [typesFile ? emitLeanFile(typesFile) : "", emitLeanFile(defFile)].filter(Boolean).join("\n\n");
}

test("mutating collection calls in expression position and optional chaining fail closed (#431)", () => {
  const exprSetAdd = `//@ verify
export function setAddInExpr(): boolean {
  const init: number[] = [0];
  const s = new Set(init);
  if (s.add(1).has(1)) {
    return s.has(1);
  }
  return true;
}`;
  const optChainAdd = `//@ verify
export function optChainAddBug(flag: boolean): number {
  const s: Set<number> | undefined = flag ? new Set<number>() : undefined;
  const ok = s?.add(1) !== undefined;
  if (ok && s !== undefined) {
    return s.size;
  }
  return -1;
}`;
  const exprPush = `//@ verify
export function pushValue(): number {
  const arr = [1, 2];
  const n = arr.push(3);
  return n;
}`;
  const exprMapSet = `//@ verify
export function mapSetExpr(): boolean {
  const m = new Map<string, number>();
  return m.set("a", 1).has("a");
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(exprSetAdd, backend), /Unsupported mutating collection call.*\.add/);
    assert.throws(() => compile(optChainAdd, backend), /Unsupported mutating collection call.*\.add/);
    assert.throws(() => compile(exprPush, backend), /Unsupported mutating collection call.*\.push/);
    assert.throws(() => compile(exprMapSet, backend), /Unsupported mutating collection call.*\.set/);
  }
});

test("statement-level mutating collection calls and pure record spreads still lower cleanly (#431)", () => {
  const okSrc = `//@ verify
export function validMutations(m: Record<string, number>, k: string): number {
  const s = new Set<number>();
  s.add(1);
  const arr = [10];
  arr.push(20);
  const updated: Record<string, number> = { ...m, [k]: 5 };
  return s.size + arr.length + (updated[k] ?? 0);
}`;
  const dafny = compile(okSrc, "dafny");
  assert.match(dafny, /s := \(s \+ \{1\}\)/, dafny);
  const lean = compile(okSrc, "lean");
  assert.match(lean, /s := s\.insert 1/, lean);
});

test("ghost statements lower in spec context so functional set updates like ghost s = s.add(x) succeed (#431)", () => {
  const ghostSrc = `//@ verify
export function ghostSetUpdate(ids: number[]): number {
  //@ ghost let seen = new Set<number>()
  let count = 0;
  for (const id of ids) {
    count = count + 1;
    //@ ghost seen = seen.add(id)
  }
  return count;
}`;
  const dafny = compile(ghostSrc, "dafny");
  assert.match(dafny, /seen := \(seen \+ \{id\}\)/, dafny);
  const lean = compile(ghostSrc, "lean");
  assert.match(lean, /seen := seen\.insert id/, lean);
});

test("fresh-clone functional Set.add and Map.set expressions are allowed while fresh delete still fails (#431)", () => {
  const okSrc = `interface State { allowed: Set<string>; scores: Map<string, number>; }
//@ verify
export function grant(st: State, cmd: string): State {
  return {
    ...st,
    allowed: new Set(st.allowed).add(cmd),
    scores: new Map(st.scores).set(cmd, 1),
  };
}`;
  const dafny = compile(okSrc, "dafny");
  assert.match(dafny, /\(st\.allowed \+ \{cmd\}\)/, dafny);
  assert.match(dafny, /st\.scores\[cmd := 1\]/, dafny);
  const lean = compile(okSrc, "lean");
  assert.match(lean, /st\.allowed\.insert cmd/, lean);

  const badDelete = `//@ verify
export function badFreshDelete(s: Set<string>, x: string): Set<string> {
  const r = new Set(s).delete(x);
  return r ? s : new Set<string>();
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(badDelete, backend), /Unsupported mutating collection call.*\.delete/);
  }
});
