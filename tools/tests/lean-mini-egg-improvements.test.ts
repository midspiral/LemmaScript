import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileLean(
  tsText: string,
  fileName: string,
  extraFiles?: Record<string, string>,
  leanImports?: string[],
): { types: string; def: string; full: string } {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
    useInMemoryFileSystem: true,
  });
  if (extraFiles) {
    for (const [name, content] of Object.entries(extraFiles)) {
      project.createSourceFile(name, content, { overwrite: true });
    }
  }
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(
    narrowModule(resolveModule(extractModule(sf))),
    undefined,
    undefined,
    leanImports,
  );
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  const types = optTypes ? emitLeanFile(optTypes) : "";
  const def = emitLeanFile(optDef);
  return { types, def, full: [types, def].filter(Boolean).join("\n\n") };
}

test("discriminated unions derive DecidableEq, while Map/Set/nested-recursive/fn types drop it cleanly", () => {
  const { types } = compileLean(`
type Expr =
  | { tag: "lit"; val: number }
  | { tag: "add"; left: Expr; right: Expr };

type Rule = { lhs: Expr; rhs: Expr };

type CacheState = {
  parent: number[];
  hashcons: Map<string, number>;
};

type Tree = { tag: "leaf"; v: number } | { tag: "node"; children: Tree[] };

type WithCallback = { cb: (x: number) => number };

export function touch(e: Expr, r: Rule, c: CacheState, t: Tree, w: WithCallback): number {
  return c.parent.length + (e.tag === "lit" ? e.val : 0) + (t.tag === "leaf" ? t.v : 0) + (r.lhs.tag === "lit" ? 1 : 0) + w.cb(1);
}
`, "dec_eq_taint.ts");

  assert.match(types, /inductive Expr where[\s\S]*?deriving Repr, Inhabited, DecidableEq/, types);
  assert.match(types, /structure Rule where[\s\S]*?deriving Repr, Inhabited, DecidableEq/, types);
  // Map-containing struct keeps Repr and Inhabited, drops DecidableEq.
  assert.match(types, /structure CacheState where[\s\S]*?deriving Repr, Inhabited\n/, types);
  assert.doesNotMatch(types, /structure CacheState where[\s\S]*?DecidableEq/, types);
  // Nested recursive Array Self keeps Repr and Inhabited, drops DecidableEq.
  assert.match(types, /inductive Tree where[\s\S]*?deriving Repr, Inhabited\n/, types);
  assert.doesNotMatch(types, /inductive Tree where[\s\S]*?DecidableEq/, types);
  // Function-bearing struct drops BOTH Repr and DecidableEq even after resetLeanModule().
  assert.match(types, /structure WithCallback where[\s\S]*?deriving Inhabited\n/, types);
  assert.doesNotMatch(types, /structure WithCallback where[\s\S]*?(Repr|DecidableEq)/, types);
});

test("lean-import imports another Lean module's types and pure functions without duplicates or axioms", () => {
  const { types, def } = compileLean(
    `
//@ lean-import baseMod
import { type Expr, exprCost } from "./baseMod.js";

export type Wrapper = { expr: Expr; cost: number };

//@ pure
export function wrapExpr(e: Expr): Wrapper {
  //@ ensures \\result.cost === exprCost(e)
  return { expr: e, cost: exprCost(e) };
}
`,
    "consumer.ts",
    {
      "baseMod.ts": `
export type Expr =
  | { tag: "lit"; val: number }
  | { tag: "neg"; inner: Expr };

//@ pure
export function exprCost(e: Expr): number {
  switch (e.tag) {
    case "lit": return 1;
    case "neg": return 1 + exprCost(e.inner);
  }
}
`,
    },
    ["baseMod"],
  );

  assert.match(types, /import «baseMod\.types»/, types);
  assert.doesNotMatch(types, /inductive Expr/, types);
  assert.doesNotMatch(types, /opaque exprCost/, types);
  assert.doesNotMatch(types, /axiom exprCost/, types);
  assert.match(types, /Pure\.exprCost e/, types);
  assert.match(def, /ensures ensures_1: \(res\.cost = Pure\.exprCost e : Prop\)/, def);
  assert.doesNotMatch(def, /opaque exprCost/, def);
  assert.doesNotMatch(def, /axiom exprCost/, def);
});

test("pure functions lower functional Map/Set/Array updates to shadowing let bindings on Lean", () => {
  const { types } = compileLean(`
//@ pure
export function updateAll(m: Map<string, number>, s: Set<string>, xs: number[]): number {
  const m2 = new Map(m);
  m2.set("k", 42);
  m2.delete("old");
  const s2 = new Set(s);
  s2.add("k");
  s2.delete("old");
  const xs2 = [...xs];
  xs2.push(7);
  return xs2.length + (m2.get("k") ?? 0) + (s2.has("k") ? 1 : 0);
}
`, "pure_collections.ts");

  assert.match(types, /let m2 := m2\.insert "k" 42/, types);
  assert.match(types, /let m2 := m2\.erase "old"/, types);
  assert.match(types, /let s2 := s2\.insert "k"/, types);
  assert.match(types, /let s2 := s2\.erase "old"/, types);
  assert.match(types, /let xs2 := Array\.push xs2 7/, types);
});

test("array literals and pure let bindings coerce guaranteed Nat values to Int when typed as number", () => {
  const { types } = compileLean(`
//@ pure
export function appendLen(parent: number[]): number[] {
  const id = parent.length;
  return [...parent, id];
}

//@ pure
export function literalLen(xs: number[]): number[] {
  return [-1, xs.length];
}
`, "nat_int_coerce.ts");

  assert.match(types, /let id : Int := parent\.size/, types);
  assert.match(types, /\(xs\.size : Int\)/, types);
});

test("short-circuit && with monadic RHS preserves dependent guard for checked unwrap in then-branch", () => {
  const { def } = compileLean(`
function checkPair(a: number, b: number): boolean {
  //@ ensures \\result === (a === b)
  let eq = false;
  let i = 0;
  while (i < 1) {
    //@ invariant 0 <= i && i <= 1
    //@ invariant i === 1 ==> eq === (a === b)
    //@ decreases 1 - i
    eq = a === b;
    i = i + 1;
  }
  return eq;
}

export function testGuard(existing: number | undefined, target: number): number {
  let out = 0;
  if (existing !== undefined && checkPair(existing, target)) {
    out = existing;
  } else {
    out = -1;
  }
  return out;
}
export function testGuardRhsOnly(existing: number | undefined, target: number): number {
  let hit = 0;
  if (existing !== undefined && checkPair(existing, target)) {
    hit = 1;
  } else {
    hit = -1;
  }
  return hit;
}
`, "dependent_and.ts");

  // Must nest `if _h : (match existing ...) = true then` around the monadic RHS and then-branch
  // instead of flattening through a mutable `_branch` boolean that erases `existing.isSome`.
  assert.doesNotMatch(def, /let mut _branch/, def);
  assert.match(def, /if _h\d+ : \(\(match existing with \| \.some _ => true \| \.none => false\)\) = true then[\s\S]*?← checkPair \(\(existing\)\.get \(by grind\)\) target[\s\S]*?out := \(\(existing\)\.get \(by grind\)\)/, def);
  assert.match(def, /method testGuardRhsOnly[\s\S]*?if _h\d+ : \(\(match existing with \| \.some _ => true \| \.none => false\)\) = true then[\s\S]*?← checkPair \(\(existing\)\.get \(by grind\)\) target[\s\S]*?hit := 1/, def);
});

test("pure wrapper methods emit ensures_pure without shifting user ensures indices", () => {
  const { def } = compileLean(`
//@ pure
export function addOne(x: number): number {
  //@ ensures \\result === x + 1
  return x + 1;
}
`, "ensures_pure.ts");

  assert.match(def, /ensures ensures_1: \(res = x \+ 1 : Prop\)/, def);
  assert.match(def, /ensures ensures_pure: \(res = Pure\.addOne x : Prop\)/, def);
});
