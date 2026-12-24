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
  const dir = mkdtempSync(join(tmpdir(), "lsc-if-flow-join-"));
  try {
    const file = join(dir, "repro.dfy");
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

test("post-if flow join verifies optional and nullish narrowing patterns in Dafny", () => {
  const src = String.raw`
export interface Box { val?: number }

//@ ensures input === undefined ==> \result === 9
//@ ensures input !== undefined ==> \result === input + 3
export function singleBranchAssign(input: number | undefined): number {
  let v = input;
  if (v === undefined) {
    v = 6;
  }
  return v + 3;
}

//@ ensures flag ==> \result === 11
//@ ensures !flag ==> \result === 12
export function twoBranchAssign(input: number | undefined, flag: boolean): number {
  let v = input;
  if (flag) {
    v = 1;
  } else {
    v = 2;
  }
  return v + 10;
}

//@ ensures input === undefined ==> \result === 10
//@ ensures input !== undefined ==> \result === input + 1
export function preservedThenAssignedElse(input: number | undefined): number {
  let v = input;
  let seen = 0;
  if (v !== undefined) {
    seen = v;
  } else {
    v = 9;
  }
  return seen >= 0 ? v + 1 : v + 1;
}

//@ ensures input === undefined ==> \result === 0
//@ ensures input !== undefined ==> \result === input + 1
export function elseTerminates(input: number | undefined): number {
  let v = input;
  if (v !== undefined) {
    v = v;
  } else {
    return 0;
  }
  return v + 1;
}

//@ ensures flag ==> \result === 0
//@ ensures !flag ==> \result === 6
export function thenTerminatesElseAssigns(input: number | undefined, flag: boolean): number {
  let v = input;
  if (flag) {
    return 0;
  } else {
    v = 5;
  }
  return v + 1;
}

//@ ensures input === undefined && flag ==> \result === 0
//@ ensures input === undefined && !flag ==> \result === 1
//@ ensures input !== undefined ==> \result === input + 1
export function nestedTerminatingIf(input: number | undefined, flag: boolean): number {
  if (input === undefined) {
    if (flag) {
      return 0;
    } else {
      return 1;
    }
  }
  return input + 1;
}

//@ ensures input === undefined && flag ==> \result === 2
//@ ensures input === undefined && !flag ==> \result === 3
//@ ensures input !== undefined ==> \result === input + 1
export function nestedDefiniteAssign(input: number | undefined, flag: boolean): number {
  let v = input;
  if (v === undefined) {
    if (flag) {
      v = 1;
    } else {
      v = 2;
    }
  }
  return v + 1;
}

//@ ensures input.val === undefined ==> \result === 6
//@ ensures input.val !== undefined ==> \result === input.val + 1
export function dottedOptionalFieldAssign(input: Box): number {
  let box = input;
  if (box.val === undefined) {
    box.val = 5;
  }
  return box.val + 1;
}

//@ ensures input === undefined ==> \result === 0
//@ ensures input !== undefined && flag ==> \result === 8
//@ ensures input !== undefined && !flag ==> \result === input + 1
export function reassignNonOptionalKeepsNarrowing(input: number | undefined, flag: boolean): number {
  let v = input;
  if (v === undefined) {
    return 0;
  }
  if (flag) {
    v = 7;
  }
  return v + 1;
}

//@ ensures (input === null || input === undefined) ==> \result === 5
//@ ensures (input !== null && input !== undefined) ==> \result === input + 1
export function nullishOrAssign(input: number | null | undefined): number {
  let v = input;
  if (v === null || v === undefined) {
    v = 4;
  }
  return v + 1;
}
`;
  const dfy = compileDafny(src, "if_flow_join_optionals.ts");
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, `${dfy}\n${res.output}`);
});

test("post-if flow join verifies synth array-union narrowing patterns in Dafny", () => {
  const src = String.raw`
export interface Hunk { lines: string[] }
export interface Patch { hunks: Hunk[] }

//@ ensures \result === false || \result === true
export function isUnixLike(patch: Patch | Patch[]): boolean {
  if (!Array.isArray(patch)) {
    patch = [patch];
  }
  return !patch.some(index => index.hunks.some(hunk =>
    hunk.lines.some((line, i) => !line.startsWith("\\") && line.endsWith("\r") && !hunk.lines[i + 1]?.startsWith("\\"))
  ));
}

//@ ensures \result >= 1
export function normalizeToNonArray(x: number | number[]): number {
  if (Array.isArray(x)) {
    x = 0;
  }
  return x >= 0 ? x + 1 : 1;
}

//@ ensures flag ==> \result === 1
//@ ensures !flag ==> \result === 2
export function twoBranchArrayAssign(x: number | number[], flag: boolean): number {
  if (flag) {
    x = [10];
  } else {
    x = [20, 30];
  }
  return x.length;
}

//@ ensures \result >= 0
export function preservedThenWrappedElse(x: number | number[]): number {
  let seen = 0;
  if (Array.isArray(x)) {
    seen = x.length;
  } else {
    x = [x];
  }
  return seen >= 0 ? x.length : 0;
}

//@ ensures \result >= 0
export function arrayElseTerminates(x: number | number[]): number {
  if (Array.isArray(x)) {
    x = x;
  } else {
    return 0;
  }
  return x.length;
}
`;
  const dfy = compileDafny(src, "if_flow_join_synth_array.ts");
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, `${dfy}\n${res.output}`);
});

test("post-if flow join verifies discriminated-union narrowing patterns in Dafny", () => {
  const src = String.raw`
export type Shape =
  | { kind: "circle"; radius: number }
  | { kind: "square"; side: number };

export interface Holder { sh?: Shape }

//@ ensures s.kind === "circle" ==> \result === 3
//@ ensures s.kind === "square" ==> \result === s.side
export function coerceToSquare(s: Shape): number {
  let sh = s;
  if (sh.kind === "circle") {
    sh = { kind: "square", side: 3 };
  }
  return sh.side;
}

//@ ensures flag ==> \result === 2
//@ ensures !flag ==> \result === 5
export function twoBranchSameVariant(s: Shape, flag: boolean): number {
  let sh = s;
  if (flag) {
    sh = { kind: "square", side: 2 };
  } else {
    sh = { kind: "square", side: 5 };
  }
  return sh.side;
}

//@ ensures h.sh === undefined ==> \result === 0
//@ ensures h.sh !== undefined ==> \result === 1 || \result === 2
export function optionalUnionFieldPreservesPresenceAcrossVariantSplit(h: Holder): number {
  if (h.sh !== undefined) {
    let acc = 0;
    if (h.sh.kind === "circle") {
      acc = h.sh.radius;
    } else {
      acc = h.sh.side;
    }
    return acc >= 0 ? (h.sh.kind === "circle" ? 1 : 2) : (h.sh.kind === "circle" ? 1 : 2);
  }
  return 0;
}
`;
  const dfy = compileDafny(src, "if_flow_join_union.ts");
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, `${dfy}\n${res.output}`);
});

test("post-if flow join rejects false postconditions in Dafny", () => {
  const falseCases: Array<[string, string]> = [
    [
      "optional-two-branch-false",
      String.raw`
      //@ ensures \result === 11
      export function f(input: number | undefined, flag: boolean): number {
        let v = input;
        if (flag) {
          v = 1;
        } else {
          v = 2;
        }
        return v + 10;
      }`,
    ],
    [
      "synth-array-false",
      String.raw`
      //@ ensures \result === 2
      export function f(x: number | number[]): number {
        if (!Array.isArray(x)) {
          x = [x];
        }
        return x.length;
      }`,
    ],
    [
      "union-coerce-false",
      String.raw`
      export type Shape =
        | { kind: "circle"; radius: number }
        | { kind: "square"; side: number };
      //@ ensures \result === 3
      export function f(s: Shape): number {
        let sh = s;
        if (sh.kind === "circle") {
          sh = { kind: "square", side: 3 };
        }
        return sh.side;
      }`,
    ],
  ];

  for (const [label, src] of falseCases) {
    const dfy = compileDafny(src, `${label}.ts`);
    const res = verifyDafny(dfy);
    assert.notEqual(res.status, 0, `${label} should fail verification!\n${dfy}\n${res.output}`);
    assert.match(res.output, /postcondition could not be proved|might not hold/, `${label}:\n${res.output}`);
  }
});

test("post-if flow join does not unsoundly narrow on partial assignment, shadowing, clear, source ArrayBranch, or loop break", () => {
  const src = String.raw`
export function ArrayBranch(n: number): number | number[] {
  return n;
}

export function partialSynthAssign(x: number | number[], flag: boolean): number {
  if (!Array.isArray(x)) {
    if (flag) {
      x = [x];
    }
  }
  return Array.isArray(x) ? x.length : x;
}

export function shadowedSynthLet(x: number | number[]): number {
  if (!Array.isArray(x)) {
    const x: number[] = [1];
    const n = x.length;
    if (n < 0) return 0;
  }
  return Array.isArray(x) ? x.length : x;
}

export function shadowedOptionalLet(input: number | undefined): number {
  let v = input;
  if (v === undefined) {
    const v = 5;
    if (v < 0) return 0;
  }
  return v ?? 0;
}

export function clearedAfterNarrow(input: number | undefined, flag: boolean): number {
  let v = input;
  if (v === undefined) {
    return 0;
  }
  if (flag) {
    v = undefined;
  }
  return v ?? 9;
}

export function userArrayBranchCall(x: number | number[]): number {
  if (!Array.isArray(x)) {
    x = ArrayBranch(x);
  }
  return Array.isArray(x) ? x.length : x;
}

export function overwriteWithUnnarrowedUnion(x: number | number[], other: number | number[]): number {
  if (!Array.isArray(x)) {
    x = [x];
    x = other;
  }
  return Array.isArray(x) ? x.length : x;
}

export function loopBreakDoesNotTerminateEnclosingIf(input: number | undefined, flag: boolean): number {
  let v = input;
  if (v === undefined) {
    while (flag) {
      break;
    }
  }
  return v ?? 42;
}
`;
  // Check resolved return expressions stay unnarrowed (union/optional storage type)
  const mod = resolveTs(src, "if_flow_join_soundness.ts");
  for (const name of ["partialSynthAssign", "shadowedSynthLet", "userArrayBranchCall", "overwriteWithUnnarrowedUnion"]) {
    const fn = mod.functions.find(f => f.name === name);
    assert.ok(fn, `missing ${name}`);
    const ret = fn.body[fn.body.length - 1];
    assert.equal(ret?.kind, "return");
    assert.equal(ret.value.kind, "conditional");
    // In `Array.isArray(x) ? ...`, `x` must still have the union storage type (user), NOT array.
    assert.equal(ret.value.cond.kind, "call");
    assert.equal(ret.value.cond.args[0]?.ty.kind, "user", `${name} should keep synth union type after if`);
  }
  for (const name of ["shadowedOptionalLet", "clearedAfterNarrow", "loopBreakDoesNotTerminateEnclosingIf"]) {
    const fn = mod.functions.find(f => f.name === name);
    assert.ok(fn, `missing ${name}`);
    const ret = fn.body[fn.body.length - 1];
    assert.equal(ret?.kind, "return");
    assert.equal(ret.value.kind, "nullish");
    assert.equal(ret.value.left.ty.kind, "optional", `${name} should keep optional type after if`);
  }

  // Also verify all of them compile and verify cleanly in Dafny
  const dfy = compileDafny(src, "if_flow_join_soundness.ts");
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, `${dfy}\n${res.output}`);
});

test("stale k in m facts are invalidated on map/key reassignment, delete, and loop mutations", () => {
  const cases: Array<[string, string, string]> = [
    [
      "reassign-map",
      String.raw`
      export function f(m: Record<string, number>, k: string): number {
        //@ ensures \result === 0 || \result === 7
        if (k in m && m[k] !== 7) { m = {}; } else { return 0; }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
      String.raw`
      export function f(m: Record<string, number>, k: string): number {
        //@ ensures \result !== 7
        if (k in m && m[k] !== 7) { m = {}; } else { return 0; }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
    ],
    [
      "reassign-key",
      String.raw`
      export function f(m: Record<string, number>, k: string, other: string): number {
        //@ ensures \result === 0 || \result === 7 || (other in m && \result === m[other])
        if (k in m && m[k] !== 7) { k = other; } else { return 0; }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
      String.raw`
      export function f(m: Record<string, number>, k: string, other: string): number {
        //@ ensures \result !== 7
        if (k in m && m[k] !== 7) { k = other; } else { return 0; }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
    ],
    [
      "delete-entry",
      String.raw`
      export function f(m: Record<string, number>, k: string): number {
        //@ ensures \result === 0 || \result === 7
        if (k in m && m[k] !== 7) { delete m[k]; } else { return 0; }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
      String.raw`
      export function f(m: Record<string, number>, k: string): number {
        //@ ensures \result !== 7
        if (k in m && m[k] !== 7) { delete m[k]; } else { return 0; }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
    ],
    [
      "loop-reassign-key",
      String.raw`
      export function f(m: Record<string, number>, k: string, other: string): number {
        //@ ensures \result === 0 || \result === 7 || (other in m && \result === m[other])
        if (k in m && m[k] !== 7) {
          let i = 0;
          while (i < 1) {
            //@ invariant 0 <= i && i <= 1
            //@ invariant i === 1 ==> k === other
            k = other;
            i = i + 1;
          }
        } else {
          return 0;
        }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
      String.raw`
      export function f(m: Record<string, number>, k: string, other: string): number {
        //@ ensures \result !== 7
        if (k in m && m[k] !== 7) {
          let i = 0;
          while (i < 1) {
            //@ invariant 0 <= i && i <= 1
            k = other;
            i = i + 1;
          }
        } else {
          return 0;
        }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
    ],
    [
      "loop-entry-invalidation",
      String.raw`
      export function f(m: Record<string, number>, k: string, other: string): number {
        //@ ensures \result >= 0 || \result < 0
        let last = 0;
        if (k in m) {
          let i = 0;
          while (i < 2) {
            //@ invariant 0 <= i && i <= 2
            const v = m[k];
            last = v === undefined ? 7 : v;
            k = other;
            i = i + 1;
          }
        }
        return last;
      }`,
      String.raw`
      export function f(m: Record<string, number>, k: string, other: string): number {
        //@ ensures \result !== 7
        let last = 0;
        if (k in m && m[k] !== 7) {
          let i = 0;
          while (i < 2) {
            //@ invariant 0 <= i && i <= 2
            const v = m[k];
            last = v === undefined ? 7 : v;
            k = other;
            i = i + 1;
          }
        }
        return last;
      }`,
    ],
  ];

  for (const [label, validSrc, falseSrc] of cases) {
    // Valid contract must verify cleanly in Dafny (not fail with "element might not be in domain").
    const validDfy = compileDafny(validSrc, `${label}_valid.ts`);
    const validRes = verifyDafny(validDfy);
    assert.equal(validRes.status, 0, `${label} valid should verify:\n${validDfy}\n${validRes.output}`);

    // False contract must be rejected in Dafny.
    const falseDfy = compileDafny(falseSrc, `${label}_false.ts`);
    const falseRes = verifyDafny(falseDfy);
    assert.notEqual(falseRes.status, 0, `${label} false should fail:\n${falseDfy}\n${falseRes.output}`);
    assert.match(falseRes.output, /postcondition could not be proved|might not hold/, `${label}:\n${falseRes.output}`);

    // Lean must emit checked lookup `get?` (not `get!`) for `const v = m[k]`.
    const lean = compileLean(validSrc, `${label}_lean.ts`);
    assert.match(lean, /let v\b[^\n]*\.get\?/, `${label} Lean should emit get? for v:\n${lean}`);
    assert.doesNotMatch(lean, /let v\b[^\n]*\.get!/, `${label} Lean must not emit get! for v:\n${lean}`);
  }

  // Positive check: when neither m nor k is invalidated, k in m still flows past the if.
  const preservedSrc = String.raw`
  export function readPresent(m: Record<string, number>, k: string): number {
    //@ ensures !(k in m) ==> \result === 0
    //@ ensures (k in m) ==> \result === m[k] + 1
    if (!(k in m)) { return 0; }
    return m[k] + 1;
  }`;
  const preservedDfy = compileDafny(preservedSrc, "k_in_m_preserved.ts");
  const preservedRes = verifyDafny(preservedDfy);
  assert.equal(preservedRes.status, 0, `${preservedDfy}\n${preservedRes.output}`);
});

test("loop invariant k in m flows into for-of/while bodies and after normal exit, but not past break", () => {
  const validLoopsSrc = String.raw`
  //@ requires k in next
  //@ requires forall(i: int, 0 <= i && i < ks.length ==> ks[i] in next)
  //@ requires forall(key: string, key in next ==> next[key] >= 0)
  //@ ensures \result >= 0
  export function sumForOf(next: Record<string, number>, ks: string[], k: string): number {
    let t = 0;
    for (const q of ks) {
      //@ invariant k in next
      //@ invariant t >= 0
      t = t + next[k];
      k = q;
    }
    return t + next[k];
  }

  //@ requires k in next
  //@ requires forall(i: int, 0 <= i && i < ks.length ==> ks[i] in next)
  //@ requires forall(key: string, key in next ==> next[key] >= 0)
  //@ ensures \result >= 0
  export function sumWhile(next: Record<string, number>, ks: string[], k: string): number {
    let t = 0;
    let i = 0;
    while (i < ks.length) {
      //@ invariant 0 <= i && i <= ks.length
      //@ invariant k in next
      //@ invariant t >= 0
      t = t + next[k];
      k = ks[i];
      i = i + 1;
    }
    return t + next[k];
  }`;
  const validLoopsDfy = compileDafny(validLoopsSrc, "loop_inv_k_in_m_valid.ts");
  const validLoopsRes = verifyDafny(validLoopsDfy);
  assert.equal(validLoopsRes.status, 0, `${validLoopsDfy}\n${validLoopsRes.output}`);

  // When a loop can `break` after mutating `k`, the invariant may be skipped —
  // `k in m` must NOT be restored after the loop.
  const breakCases: Array<[string, string, string]> = [
    [
      "while-break-skips-invariant",
      String.raw`
      //@ requires k in m
      //@ ensures \result === 7 || (other in m && \result === m[other])
      export function f(m: Record<string, number>, k: string, other: string): number {
        let i = 0;
        while (i < 1) {
          //@ invariant 0 <= i && i <= 1
          //@ invariant k in m
          //@ done_with true
          k = other;
          break;
        }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
      String.raw`
      //@ requires k in m && m[k] !== 7
      //@ ensures \result !== 7
      export function f(m: Record<string, number>, k: string, other: string): number {
        let i = 0;
        while (i < 1) {
          //@ invariant 0 <= i && i <= 1
          //@ invariant k in m
          //@ done_with true
          k = other;
          break;
        }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
    ],
    [
      "forof-break-skips-invariant",
      String.raw`
      //@ requires k in m && ks.length > 0
      //@ requires forall(key: string, key in m ==> m[key] >= 0)
      //@ ensures \result >= 0
      export function f(m: Record<string, number>, ks: string[], k: string, other: string): number {
        for (const q of ks) {
          //@ invariant k in m
          //@ done_with true
          k = other;
          if (q.length >= 0) { break; }
        }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
      String.raw`
      //@ requires k in m && m[k] !== 7 && ks.length > 0
      //@ ensures \result !== 7
      export function f(m: Record<string, number>, ks: string[], k: string, other: string): number {
        for (const q of ks) {
          //@ invariant k in m
          //@ done_with true
          k = other;
          if (q.length >= 0) { break; }
        }
        const v = m[k];
        return v === undefined ? 7 : v;
      }`,
    ],
  ];

  for (const [label, validSrc, falseSrc] of breakCases) {
    const validDfy = compileDafny(validSrc, `${label}_valid.ts`);
    const validRes = verifyDafny(validDfy);
    assert.equal(validRes.status, 0, `${label} valid should verify:\n${validDfy}\n${validRes.output}`);

    const falseDfy = compileDafny(falseSrc, `${label}_false.ts`);
    const falseRes = verifyDafny(falseDfy);
    assert.notEqual(falseRes.status, 0, `${label} false should fail:\n${falseDfy}\n${falseRes.output}`);
    assert.match(falseRes.output, /postcondition could not be proved|might not hold/, `${label}:\n${falseRes.output}`);

    const lean = compileLean(validSrc, `${label}_lean.ts`);
    assert.match(lean, /let v\b[^\n]*\.get\?/, `${label} Lean should emit get? for v:\n${lean}`);
    assert.doesNotMatch(lean, /let v\b[^\n]*\.get!/, `${label} Lean must not emit get! for v:\n${lean}`);
  }
});

test("!Array.isArray early return narrows continuation to ArrayBranch, not NonArrayBranch", () => {
  const validSrc = String.raw`
  //@ ensures !Array.isArray(x) ==> \result === 7
  //@ ensures \result >= 0
  export function earlyLen(x: number | number[]): number {
    if (!Array.isArray(x)) { return 7; }
    return x.length;
  }

  //@ ensures !Array.isArray(x) ==> \result === -1
  //@ ensures Array.isArray(x) && x.length > 0 ==> \result === x[0]
  //@ ensures Array.isArray(x) && x.length === 0 ==> \result === 0
  export function earlyFirst(x: number | number[]): number {
    if (!Array.isArray(x)) { return -1; }
    return x.length > 0 ? x[0] : 0;
  }`;
  const validDfy = compileDafny(validSrc, "not_is_array_early_valid.ts");
  const validRes = verifyDafny(validDfy);
  assert.equal(validRes.status, 0, `${validDfy}\n${validRes.output}`);

  const falseCases: Array<[string, string]> = [
    [
      "swapped-array-returns-7",
      String.raw`
      //@ ensures Array.isArray(x) ==> \result === 7
      export function f(x: number | number[]): number {
        if (!Array.isArray(x)) { return 7; }
        return x.length;
      }`,
    ],
    [
      "swapped-nonarray-returns-99",
      String.raw`
      //@ ensures !Array.isArray(x) ==> \result === 99
      export function f(x: number | number[]): number {
        if (!Array.isArray(x)) { return 7; }
        return x.length;
      }`,
    ],
  ];
  for (const [label, src] of falseCases) {
    const dfy = compileDafny(src, `${label}.ts`);
    const res = verifyDafny(dfy);
    assert.notEqual(res.status, 0, `${label} should fail verification!\n${dfy}\n${res.output}`);
    assert.match(res.output, /postcondition could not be proved|might not hold/, `${label}:\n${res.output}`);
  }
});
