import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join as pathJoin } from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import {
  EMPTY_FLOW,
  refineVar,
  addPath,
  addInAtoms,
  invalidate,
  join,
  joinAll,
  leaveScope,
  lookupVarFlow,
  lookupPathTy,
  lookupPathVariant,
  hasNarrowedIndex,
} from "../src/flow-facts.ts";
import type { TModule } from "../src/typedir.ts";

function resolveTs(tsText: string, fileName: string): TModule {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  return resolveModule(extractModule(sf));
}

function compileDafny(tsText: string, fileName: string): string {
  const resolved = resolveTs(tsText, fileName);
  const { typesFile, defFile } = transformModuleDafny(narrowModule(resolved));
  const optTypes = typesFile ? peepholeModule(typesFile, "dafny") : null;
  const optDef = peepholeModule(defFile, "dafny");
  return emitDafnyFile({ ...optDef, decls: [...(optTypes?.decls ?? []), ...optDef.decls] }, fileName);
}

function compileLean(tsText: string, fileName: string): string {
  const resolved = resolveTs(tsText, fileName);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(narrowModule(resolved));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function verifyDafny(dfyText: string): { status: number | null; output: string } {
  const dir = mkdtempSync(pathJoin(tmpdir(), "lsc-flow-facts-"));
  try {
    const file = pathJoin(dir, "repro.dfy");
    writeFileSync(file, dfyText);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit:15", file], {
      encoding: "utf8",
      timeout: 60_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: `${res.stdout ?? ""}\n${res.stderr ?? ""}` };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("flow-facts semilattice laws: join/joinAll, invalidate, and leaveScope", () => {
  const pBoxVal = { rootVar: "box", steps: [{ kind: "field" as const, name: "val" }] };
  const pMap = { rootVar: "m", steps: [] };
  const pKey = { rootVar: "k", steps: [] };

  const a = addInAtoms(
    addPath(refineVar(EMPTY_FLOW, "x", { kind: "int" }), { path: pBoxVal, narrowedTy: { kind: "int" } }),
    [{ obj: pMap, idx: pKey }],
  );
  const b = addInAtoms(
    addPath(refineVar(EMPTY_FLOW, "x", { kind: "int" }), { path: pBoxVal, narrowedTy: { kind: "string" } }),
    [{ obj: pMap, idx: pKey }],
  );

  // "terminated" is the identity of join and joinAll.
  assert.equal(join("terminated", a), a);
  assert.equal(join(a, "terminated"), a);
  assert.equal(join("terminated", "terminated"), "terminated");
  assert.equal(joinAll(["terminated", a, "terminated"]), a);
  assert.equal(joinAll(["terminated", "terminated"]), "terminated");

  // join keeps agreed vars/indices and drops disagreeing path types.
  const merged = join(a, b);
  assert.notEqual(merged, "terminated");
  if (merged !== "terminated") {
    assert.deepEqual(lookupVarFlow(merged, "x"), { kind: "int" });
    assert.equal(lookupPathTy(merged, pBoxVal), undefined);
    assert.equal(hasNarrowedIndex(merged, pMap, pKey), true);
  }

  // leaveScope removes all facts mentioning dropped bindings across vars, paths, and indices.
  const scoped = leaveScope(a, ["x", "box", "k"]);
  assert.equal(lookupVarFlow(scoped, "x"), undefined);
  assert.equal(lookupPathTy(scoped, pBoxVal), undefined);
  assert.equal(hasNarrowedIndex(scoped, pMap, pKey), false);

  // invalidate clears vars/paths/indices for whole writes, sub-field writes, and map clear.
  const invAssign = invalidate(a, [{ kind: "assign", target: "box.val", value: { kind: "num", value: 1 }, line: 1 }]);
  assert.deepEqual(lookupVarFlow(invAssign, "x"), { kind: "int" });
  assert.equal(lookupPathTy(invAssign, pBoxVal), undefined);
  assert.equal(hasNarrowedIndex(invAssign, pMap, pKey), true);

  const invClear = invalidate(a, [{
    kind: "expr",
    expr: { kind: "call", fn: { kind: "field", obj: { kind: "var", name: "m" }, field: "clear" }, args: [] },
    line: 2,
  }]);
  assert.equal(hasNarrowedIndex(invClear, pMap, pKey), false);
  assert.deepEqual(lookupVarFlow(invClear, "x"), { kind: "int" });

  // Variant preservation when non-variant narrowing agrees but variants diverge.
  const pSh = { rootVar: "box", steps: [{ kind: "field" as const, name: "sh" }] };
  const shTy = { kind: "user" as const, name: "Shape" };
  const va = addPath(addPath(EMPTY_FLOW, { path: pSh, narrowedTy: shTy }), { path: pSh, narrowedTy: shTy, variant: "circle" });
  const vb = addPath(addPath(EMPTY_FLOW, { path: pSh, narrowedTy: shTy }), { path: pSh, narrowedTy: shTy, variant: "square" });
  const vMerged = join(va, vb);
  assert.notEqual(vMerged, "terminated");
  if (vMerged !== "terminated") {
    assert.deepEqual(lookupPathTy(vMerged, pSh), shTy);
    assert.equal(lookupPathVariant(vMerged, pSh), undefined);
  }
});

test("switch dataflow join narrows across exhaustive unions, string unions, defaults, and terminating arms in Dafny", () => {
  const src = String.raw`
export type Shape =
  | { kind: "circle"; radius: number }
  | { kind: "square"; side: number };

export type Color = "red" | "blue";

//@ ensures sh.kind === "circle" ==> \result === sh.radius + 1
//@ ensures sh.kind === "square" ==> \result === sh.side + 1
export function exhaustiveUnionAssign(sh: Shape, input: number | undefined): number {
  let v = input;
  switch (sh.kind) {
    case "circle":
      v = sh.radius;
      break;
    case "square":
      v = sh.side;
      break;
  }
  return v + 1;
}

//@ ensures c === "red" ==> \result === 11
//@ ensures c === "blue" ==> \result === 21
export function exhaustiveStringUnionAssign(c: Color, input: number | undefined): number {
  let v = input;
  switch (c) {
    case "red":
      v = 10;
      break;
    case "blue":
      v = 20;
      break;
  }
  return v + 1;
}

//@ ensures tag === "a" ==> \result === 2
//@ ensures tag !== "a" ==> \result === 6
export function switchWithDefaultAssign(tag: string, input: number | undefined): number {
  let v = input;
  switch (tag) {
    case "a":
      v = 1;
      break;
    default:
      v = 5;
      break;
  }
  return v + 1;
}

//@ ensures sh.kind === "circle" ==> \result === 0
//@ ensures sh.kind === "square" ==> \result === sh.side + 5
export function switchOneArmReturnsNarrowsRemaining(sh: Shape, input: number | undefined): number {
  let v = input;
  switch (sh.kind) {
    case "circle":
      return 0;
    case "square":
      v = 5;
      break;
  }
  return sh.side + v;
}

//@ ensures sh.kind === "circle" ==> \result === 0
//@ ensures sh.kind === "square" ==> \result === sh.side
export function switchImplicitDefaultRemainingVariant(sh: Shape): number {
  switch (sh.kind) {
    case "circle":
      return 0;
  }
  return sh.side;
}

//@ ensures input === undefined && c === "red" ==> \result === 1
//@ ensures input === undefined && c === "blue" ==> \result === 2
//@ ensures input !== undefined ==> \result === input + 1
export function exhaustiveTerminatingSwitchInsideIf(c: Color, input: number | undefined): number {
  if (input === undefined) {
    switch (c) {
      case "red":
        return 1;
      case "blue":
        return 2;
    }
  }
  return input + 1;
}
`;
  const dfy = compileDafny(src, "switch_flow_join_valid.ts");
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, `${dfy}\n${res.output}`);
});

test("switch dataflow join rejects false postconditions and stays sound on non-exhaustive switches and stale k in m", () => {
  const falseSrc = String.raw`
export type Color = "red" | "blue";
//@ ensures \result === 11
export function f(c: Color, input: number | undefined): number {
  let v = input;
  switch (c) {
    case "red":
      v = 10;
      break;
    case "blue":
      v = 20;
      break;
  }
  return v + 1;
}`;
  const falseDfy = compileDafny(falseSrc, "switch_flow_join_false.ts");
  const falseRes = verifyDafny(falseDfy);
  assert.notEqual(falseRes.status, 0, `should fail:\n${falseDfy}\n${falseRes.output}`);
  assert.match(falseRes.output, /postcondition could not be proved|might not hold/, falseRes.output);

  // Non-exhaustive switch without default must NOT narrow v.
  const nonExhSrc = String.raw`
export function nonExh(tag: string, input: number | undefined): number {
  let v = input;
  switch (tag) {
    case "a":
      v = 1;
      break;
  }
  return v ?? 9;
}`;
  const mod = resolveTs(nonExhSrc, "switch_non_exhaustive.ts");
  const fn = mod.functions.find(f => f.name === "nonExh")!;
  const ret = fn.body[fn.body.length - 1];
  assert.equal(ret?.kind, "return");
  assert.equal(ret.value.kind, "nullish");
  assert.equal(ret.value.left.ty.kind, "optional", "non-exhaustive switch must keep optional type");
  const nonExhDfy = compileDafny(nonExhSrc, "switch_non_exhaustive.ts");
  assert.equal(verifyDafny(nonExhDfy).status, 0, nonExhDfy);

  // Stale k in m invalidated inside a switch arm must NOT leak past the switch.
  const staleMapValid = String.raw`
export type Color = "red" | "blue";
//@ ensures \result === 0 || \result === 7 || (k in m && \result === m[k])
export function f(c: Color, m: Record<string, number>, k: string): number {
  if (!(k in m)) { return 0; }
  switch (c) {
    case "red":
      m = {};
      break;
    case "blue":
      break;
  }
  const v = m[k];
  return v === undefined ? 7 : v;
}`;
  const staleMapFalse = String.raw`
export type Color = "red" | "blue";
//@ ensures \result !== 7
export function f(c: Color, m: Record<string, number>, k: string): number {
  if (!(k in m) || m[k] === 7) { return 0; }
  switch (c) {
    case "red":
      m = {};
      break;
    case "blue":
      break;
  }
  const v = m[k];
  return v === undefined ? 7 : v;
}`;
  assert.equal(verifyDafny(compileDafny(staleMapValid, "switch_stale_map_valid.ts")).status, 0);
  const staleFalseRes = verifyDafny(compileDafny(staleMapFalse, "switch_stale_map_false.ts"));
  assert.notEqual(staleFalseRes.status, 0, staleFalseRes.output);
  assert.match(staleFalseRes.output, /postcondition could not be proved|might not hold/, staleFalseRes.output);
  const lean = compileLean(staleMapValid, "switch_stale_map_lean.ts");
  assert.match(lean, /let v\b[^\n]*\.get\?/, `Lean should emit get? for v:\n${lean}`);
  assert.doesNotMatch(lean, /let v\b[^\n]*\.get!/, `Lean must not emit get! for v:\n${lean}`);
});
