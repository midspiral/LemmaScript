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

  // Variant preservation & associativity when identical variants join before a different variant.
  const pSh = { rootVar: "box", steps: [{ kind: "field" as const, name: "sh" }] };
  const shTy = { kind: "user" as const, name: "Shape" };
  const va1 = addPath(addPath(EMPTY_FLOW, { path: pSh, narrowedTy: shTy }), { path: pSh, narrowedTy: shTy, variant: "circle" });
  const va2 = addPath(addPath(EMPTY_FLOW, { path: pSh, narrowedTy: shTy }), { path: pSh, narrowedTy: shTy, variant: "circle" });
  const vb = addPath(addPath(EMPTY_FLOW, { path: pSh, narrowedTy: shTy }), { path: pSh, narrowedTy: shTy, variant: "square" });
  const leftAssoc = join(join(va1, va2), vb);
  const rightAssoc = join(va1, join(va2, vb));
  assert.notEqual(leftAssoc, "terminated");
  assert.notEqual(rightAssoc, "terminated");
  if (leftAssoc !== "terminated" && rightAssoc !== "terminated") {
    assert.deepEqual(lookupPathTy(leftAssoc, pSh), shTy);
    assert.equal(lookupPathVariant(leftAssoc, pSh), undefined);
    assert.deepEqual(lookupPathTy(rightAssoc, pSh), shTy);
    assert.equal(lookupPathVariant(rightAssoc, pSh), undefined);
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

test("review regressions: collection mutations, ghostAssign, associative path join, partial nullish, while guard/decreases, object-rest copy", () => {
  const rejected: Array<[string, string]> = [
    ["push past a joined xs.length in m", String.raw`
    //@ ensures \result === 0
    export function f(m: Record<number, number>, xs: number[]): number {
      if (xs.length in m) { xs.push(0); } else { return 0; }
      return m[xs.length] === undefined ? 1 : 0;
    }`],
    ["push after an early return", String.raw`
    //@ ensures \result === 0
    export function f(m: Record<number, number>, xs: number[]): number {
      if (!(xs.length in m)) { return 0; }
      xs.push(0);
      return m[xs.length] === undefined ? 1 : 0;
    }`],
    ["Set.add changes s.size", String.raw`
    //@ ensures \result === 0
    export function f(m: Record<number, number>, s: Set<number>): number {
      if (!(s.size in m)) { return 0; }
      s.add(3);
      return m[s.size] === undefined ? 1 : 0;
    }`],
    ["ghost reassignment before a join", String.raw`
    export function f(m: Record<string, number>, k: string, z: string): number {
      //@ requires !(z in m)
      //@ ghost let g = k
      let t = 0;
      if (k in m) {
        //@ assert g in m
        //@ ghost g = z
        t = 1;
      } else { return 0; }
      //@ assert m[g] !== undefined
      return t;
    }`],
    ["ghost reassignment in straight-line code", String.raw`
    export function f(m: Record<string, number>, k: string, z: string): number {
      //@ requires k in m && !(z in m)
      //@ ghost let g = k
      let t = 0;
      //@ assert g in m
      //@ ghost g = z
      t = 1;
      //@ assert m[g] !== undefined
      return t;
    }`],
  ];

  for (const [label, src] of rejected) {
    const dfy = compileDafny(src, "repro.ts");
    const res = verifyDafny(dfy);
    assert.notEqual(res.status, 0, `${label} should fail:\n${dfy}\n${res.output}`);
    assert.match(res.output, /postcondition could not be proved|assertion might not hold|assertion could not be proved/, `${label}:\n${res.output}`);
  }

  const shapeDecls = `type Shape = { kind: "circle"; r: number } | { kind: "square"; s: number };
  interface H { sh?: Shape; xs?: number[] }
  `;
  const verified: Array<[string, string]> = [
    ["presence survives nested joins of equal then different variants", shapeDecls + String.raw`
    export function f(h: H, a: boolean, b: boolean): number {
      if (h.sh === undefined) { return 0; }
      let t = 0;
      if (a) {
        if (b) { if (h.sh.kind !== "circle") { return 1; } t = 1; }
        else { if (h.sh.kind !== "circle") { return 1; } t = 2; }
      } else { if (h.sh.kind !== "square") { return 1; } }
      return h.sh.kind === "circle" ? 1 : 2;
    }`],
    ["presence survives a three-way switch join", shapeDecls + String.raw`
    export function f(h: H, o: "a" | "b" | "c"): number {
      if (h.sh === undefined) { return 0; }
      let t = 0;
      switch (o) {
        case "a": if (h.sh.kind !== "circle") { return 1; } break;
        case "b": if (h.sh.kind !== "circle") { return 1; } t = 1; break;
        case "c": if (h.sh.kind !== "square") { return 1; } break;
      }
      return h.sh.kind === "circle" ? 1 : 2;
    }`],
    ["partial nullish narrowing of a variable", String.raw`
    export function f(x: number | null | undefined): number {
      let t = 0;
      if (x !== null) {
        if (x !== undefined) { t = 1; }
        if (x !== undefined) { return x + t; }
      }
      return 0;
    }`],
    ["partial nullish narrowing of a field", String.raw`
    interface B { v?: number | null }
    export function f(b: B): number {
      let t = 0;
      if (b.v !== null) {
        if (b.v !== undefined) { t = 1; }
        if (b.v !== undefined) { return b.v + t; }
      }
      return 0;
    }`],
    ["invariant k in m reaches the loop guard", String.raw`
    export function f(m: Record<string, number>, ks: string[], k: string): number {
      //@ requires k in m && forall(i, 0 <= i && i < ks.length ==> ks[i] in m)
      let i = 0;
      while (i < ks.length && m[k] + 1 > 0) {
        //@ invariant 0 <= i && i <= ks.length
        //@ invariant k in m
        //@ decreases ks.length - i
        k = ks[i]; i = i + 1;
      }
      return i;
    }`],
    ["invariant k in m reaches decreases", String.raw`
    export function f(m: Record<string, number>, k: string, z: string): number {
      //@ requires k in m && z in m && m[k] === 1 && m[z] === 0
      let i = 0;
      while (i < 1) {
        //@ invariant k in m && z in m
        //@ invariant 0 <= i && i <= 1
        //@ invariant i === 0 ==> k in m && m[k] === 1 && m[z] === 0
        //@ decreases m[k] + 1 - i
        k = z; i = i + 1;
      }
      return i;
    }`],
    ["object rest copies and leaves the source map alone", String.raw`
    export function f(m: Record<string, number>, k: string): number {
      //@ requires k in m
      const { [k]: skipped, ...rest } = m;
      return m[k] + 1;
    }`],
    ["pushing to an optional array field preserves its presence narrowing", shapeDecls + String.raw`
    //@ ensures h.xs === undefined ==> \result === 0
    //@ ensures h.xs !== undefined ==> \result === h.xs.length + 1
    export function f(h: H): number {
      if (h.xs !== undefined) {
        h.xs.push(1);
        return h.xs.length;
      }
      return 0;
    }`],
    ["sorting a fresh copy keeps unrelated k in m facts", String.raw`
    //@ requires k in m
    export function f(m: Record<string, number>, k: string, xs: number[]): number {
      const sorted = [...xs].sort((a, b) => a - b);
      return m[k] + sorted.length;
    }`],
    ["in-place sort preserves xs.length in m", String.raw`
    //@ requires xs.length in m
    export function f(m: Record<number, number>, xs: number[]): number {
      xs.sort((a, b) => a - b);
      return m[xs.length] + 1;
    }`],
    ["separate while invariants propagate k in m to later invariants", String.raw`
    //@ requires k in m && m[k] >= 0
    //@ requires forall(i, 0 <= i && i < ks.length ==> ks[i] in m && m[ks[i]] >= 0)
    export function f(m: Record<string, number>, ks: string[], k: string): number {
      let i = 0;
      while (i < ks.length) {
        //@ invariant 0 <= i && i <= ks.length
        //@ invariant k in m
        //@ invariant m[k] + 1 > 0
        //@ decreases ks.length - i
        k = ks[i];
        i = i + 1;
      }
      return m[k];
    }`],
    ["separate for-of invariants propagate k in m to later invariants", String.raw`
    //@ requires k in m && m[k] >= 0
    //@ requires forall(i, 0 <= i && i < ks.length ==> ks[i] in m && m[ks[i]] >= 0)
    export function f(m: Record<string, number>, ks: string[], k: string): number {
      let sum = 0;
      for (const q of ks) {
        //@ invariant k in m
        //@ invariant m[k] + 1 > 0
        sum = sum + m[k];
        k = q;
      }
      return sum + m[k];
    }`],
    ["separate while invariants keep optional type across non-membership invariants", String.raw`
    //@ requires n >= 0
    export function f(n: number): number {
      let x: number | undefined = 0;
      let i = 0;
      while (i < n) {
        //@ invariant 0 <= i && i <= n
        //@ invariant x !== undefined
        //@ invariant (x || null) === null
        //@ decreases n - i
        x = 0;
        i = i + 1;
      }
      return i;
    }`],
    ["separate for-of invariants keep optional type across non-membership invariants", String.raw`
    export function f(ks: number[]): number {
      let x: number | undefined = 0;
      let sum = 0;
      for (const q of ks) {
        //@ invariant x !== undefined
        //@ invariant (x || null) === null
        x = 0;
        sum = sum + q;
      }
      return sum;
    }`],
    ["b?.xs.push(1) preserves unrelated b.k in m", String.raw`
    type Box = { xs: number[]; k: string };
    //@ requires b.k in m
    export function f(m: Record<string, number>, b: Box): number {
      b?.xs.push(1);
      return m[b.k] + 1;
    }`],
    ["narrowed optional number || null after if verifies", String.raw`
    export function f(x: number | undefined): number | null {
      if (x === undefined) { x = 0; }
      return x || null;
    }`],
    ["narrowed optional number || null after switch verifies", String.raw`
    type U = { kind: "a"; v: number } | { kind: "b"; v: number };
    export function f(u: U): number | null {
      let x: number | undefined = undefined;
      switch (u.kind) {
        case "a": x = u.v; break;
        case "b": x = u.v; break;
      }
      return x || null;
    }`],
    ["chained while invariant with map lookup || null verifies", String.raw`
    //@ requires k in m && m[k] === 0 && n >= 0
    export function f(m: Record<string, number>, k: string, n: number): number {
      let i = 0;
      let cur = k;
      while (i < n) {
        //@ invariant 0 <= i && i <= n
        //@ invariant cur in m
        //@ invariant (m[cur] || null) === null
        //@ decreases n - i
        cur = k;
        i = i + 1;
      }
      return i;
    }`],
    ["chained for-of invariant with map lookup || null verifies", String.raw`
    //@ requires k in m && m[k] === 0
    export function f(m: Record<string, number>, k: string, ks: number[]): number {
      let cur = k;
      let sum = 0;
      for (const q of ks) {
        //@ invariant cur in m
        //@ invariant (m[cur] || null) === null
        cur = k;
        sum = sum + q;
      }
      return sum;
    }`],
  ];

  for (const [label, src] of verified) {
    const dfy = compileDafny(src, "repro.ts");
    const res = verifyDafny(dfy);
    assert.equal(res.status, 0, `${label} should verify:\n${dfy}\n${res.output}`);
  }

  // Soundness: mutations through `!` assertions, chained mutators, and
  // element-reordering `sort` must all invalidate affected facts.
  const rejectedSoundness: [string, string][] = [
    ["sort must invalidate xs[0] !== undefined", String.raw`
    //@ requires xs.length >= 2
    //@ ensures \result === 0
    export function f(xs: (number | undefined)[]): number {
      if (xs[0] !== undefined) {
        xs.sort((a, b) => (a === undefined ? -1 : b === undefined ? 1 : a - b));
        return xs[0] === undefined ? 1 : 0;
      }
      return 0;
    }`],
    ["delete m![k] must invalidate k in m", String.raw`
    //@ ensures \result === 0
    export function f(m: Record<string, number>, k: string): number {
      if (k in m) {
        delete m![k];
      } else {
        return 0;
      }
      return m[k] === undefined ? 1 : 0;
    }`],
    ["xs!.push(0) must invalidate xs.length in m", String.raw`
    //@ ensures \result === 0
    export function f(m: Record<number, number>, xs: number[]): number {
      if (xs.length in m) {
        xs!.push(0);
      } else {
        return 0;
      }
      return m[xs.length] === undefined ? 1 : 0;
    }`],
    ["xs.push!(0) must invalidate xs.length in m", String.raw`
    //@ ensures \result === 0
    export function f(m: Record<number, number>, xs: number[]): number {
      if (xs.length in m) {
        xs.push!(0);
      } else {
        return 0;
      }
      return m[xs.length] === undefined ? 1 : 0;
    }`],
    ["xs?.push!(0) must invalidate xs.length in m", String.raw`
    //@ ensures \result === 0
    export function f(m: Record<number, number>, xs: number[]): number {
      if (xs.length in m) {
        xs?.push!(0);
      } else {
        return 0;
      }
      return m[xs.length] === undefined ? 1 : 0;
    }`],
    ["b?.xs.push(1) must invalidate b.xs.length in m", String.raw`
    type Box = { xs: number[]; k: string };
    //@ ensures \result === 0
    export function f(m: Record<number, number>, b: Box): number {
      if (b.xs.length in m) {
        b?.xs.push(1);
      } else {
        return 0;
      }
      return m[b.xs.length] === undefined ? 1 : 0;
    }`],
  ];
  for (const [label, src] of rejectedSoundness) {
    const dfy = compileDafny(src, "soundness.ts");
    const res = verifyDafny(dfy);
    assert.notEqual(res.status, 0, `${label}:\n${dfy}\n${res.output}`);
  }

  // Lean done_with must NOT assume loop-invariant `k in m` (both `break` and
  // early `return` lower to loop exits that skip the invariant check).
  const doneWithCases: [string, string][] = [
    ["while-break", String.raw`
    //@ requires start in m && !(other in m)
    export function f(m: Record<string, number>, start: string, other: string): number {
      let k = start;
      while (true) {
        //@ invariant k in m
        //@ done_with m[k] !== undefined
        k = other;
        break;
      }
      return 0;
    }`],
    ["for-break", String.raw`
    //@ requires start in m && !(other in m)
    export function f(m: Record<string, number>, ks: string[], start: string, other: string): number {
      let k = start;
      for (let i = 0; i < ks.length; i = i + 1) {
        //@ invariant 0 <= i && i <= ks.length
        //@ invariant k in m
        //@ done_with m[k] !== undefined
        k = other;
        break;
      }
      return 0;
    }`],
    ["while-return", String.raw`
    //@ requires start in m && !(other in m)
    export function f(m: Record<string, number>, start: string, other: string): number {
      let k = start;
      while (true) {
        //@ invariant k in m
        //@ done_with m[k] !== undefined
        k = other;
        return 1;
      }
      return 0;
    }`],
    ["for-return", String.raw`
    //@ requires start in m && !(other in m)
    export function f(m: Record<string, number>, ks: string[], start: string, other: string): number {
      let k = start;
      for (let i = 0; i < ks.length; i = i + 1) {
        //@ invariant 0 <= i && i <= ks.length
        //@ invariant k in m
        //@ done_with m[k] !== undefined
        k = other;
        return 1;
      }
      return 0;
    }`],
  ];
  for (const [label, src] of doneWithCases) {
    const lean = compileLean(src, `done_with_${label}.ts`);
    assert.doesNotMatch(lean, /done_with\s+\(?true\b/, `${label} done_with must not erase to true:\n${lean}`);
    assert.match(lean, /done_with[^\n]*\.get\?/, `${label} done_with should preserve checked get?:\n${lean}`);
  }
});
