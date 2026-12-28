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

test("Nat -> Int coercion preserves native Nat on let bindings for slice while coercing Array<int> boundaries", () => {
  const { types } = compileLean(`
//@ pure
export function appendLen(parent: number[]): number[] {
  const id = parent.length;
  return [...parent, id];
}

//@ pure
export function trim(xs: number[], ys: number[]): number[] {
  const n = xs.length;
  return ys.slice(n);
}

//@ pure
export function prepend(xs: number[]): number[] {
  const ys = [...xs];
  ys.unshift(xs.length);
  return ys;
}

//@ pure
export function literalLen(xs: number[]): number[] {
  return [-1, xs.length];
}
`, "nat_int_coerce.ts");

  assert.match(types, /let id := parent\.size\n\s+parent \+\+ #\[\(id : Int\)\]/, types);
  assert.match(types, /let n := xs\.size\n\s+ys\.extract n ys\.size/, types);
  assert.match(types, /\(#\[\(xs\.size : Int\)\] \+\+ ys\)/, types);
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

test("lean-import preserves binding identity across renamed imports, callback shadowing, spec-only imports, and imported constants", () => {
  const baseMod = `
//@ pure
export function plus(x: number): number { return x + 1; }
//@ pure
export function minus(x: number): number { return x - 1; }
export const nums: number[] = [1, 2];
export type Pair = { a: number; b: number };
`;

  // Renamed import `plus as minus` must qualify as `Pure.plus`, not `Pure.minus`.
  const aliasOut = compileLean(
    `
//@ lean-import baseMod
import { plus as minus } from "./baseMod.js";
//@ pure
export function callAliased(x: number): number { return minus(x); }
`,
    "use_alias.ts",
    { "baseMod.ts": baseMod },
    ["baseMod"],
  );
  assert.match(aliasOut.types, /Pure\.plus x/, aliasOut.types);
  assert.doesNotMatch(aliasOut.types, /Pure\.minus/, aliasOut.types);

  // Callback parameter shadowing an imported function must call the parameter, not Pure.plus.
  const shadowOut = compileLean(
    `
//@ lean-import baseMod
import { plus } from "./baseMod.js";
//@ pure
export function imported(x: number): number { return plus(x); }
//@ pure
export function shadowed(plus: (x: number) => number, x: number): number { return plus(x); }
`,
    "use_shadow.ts",
    { "baseMod.ts": baseMod },
    ["baseMod"],
  );
  assert.match(shadowOut.types, /def imported[\s\S]*?Pure\.plus x/, shadowOut.types);
  assert.match(shadowOut.types, /def shadowed \(plus : Int → Int\) \(x : Int\) : Int :=\n  plus x/, shadowOut.types);

  // Spec-only imported pure helper emits Pure.plus without opaque/axiom stubs.
  const specOut = compileLean(
    `
//@ lean-import baseMod
import { plus } from "./baseMod.js";
//@ pure
export function checkSpec(x: number): number {
  //@ ensures plus(\\result) > 0
  return 1;
}
`,
    "use_spec.ts",
    { "baseMod.ts": baseMod },
    ["baseMod"],
  );
  assert.doesNotMatch(specOut.types, /opaque plus/, specOut.types);
  assert.doesNotMatch(specOut.types, /axiom plus/, specOut.types);
  assert.match(specOut.def, /Pure\.plus res/, specOut.def);

  // Imported constant array is not redeclared under //@ lean-import.
  const constOut = compileLean(
    `
//@ lean-import baseMod
import { nums, plus } from "./baseMod.js";
//@ pure
export function total(x: number): number { return nums.length + plus(x); }
`,
    "use_const.ts",
    { "baseMod.ts": baseMod },
    ["baseMod"],
  );
  assert.doesNotMatch(constOut.types, /def nums/, constOut.types);
  assert.match(constOut.types, /Pure\.plus x/, constOut.types);

  // Renamed type and constant imports fail closed under //@ lean-import.
  assert.throws(
    () =>
      compileLean(
        `
//@ lean-import baseMod
import { type Pair as Duo } from "./baseMod.js";
//@ pure
export function getA(p: Duo): number { return p.a; }
`,
        "use_renamed_type.ts",
        { "baseMod.ts": baseMod },
        ["baseMod"],
      ),
    /Renamed type import 'Pair as Duo' is not supported/,
  );
  assert.throws(
    () =>
      compileLean(
        `
//@ lean-import baseMod
import { nums as other } from "./baseMod.js";
//@ pure
export function len(): number { return other.length; }
`,
        "use_renamed_const.ts",
        { "baseMod.ts": baseMod },
        ["baseMod"],
      ),
    /Renamed constant import 'nums as other' is not supported/,
  );
});

test("pure collection updates reject narrowed optional binders and aliased parameters, and annotate fresh empty Maps", () => {
  // Narrowed optional binder (`someMatch`) must fail closed (cannot write back to outer `xs`).
  assert.throws(
    () =>
      compileLean(
        `
//@ pure
export function bump(flag: boolean): number {
  const xs = flag ? [0] : undefined;
  if (xs !== undefined) xs.push(42);
  return xs === undefined ? 1 : xs.length;
}
`,
        "bump.ts",
      ),
    /function by method is not supported for Lean backend/,
  );

  // Aliased parameter mutation must fail closed (mutating `b` would mutate caller's `a` in JS).
  assert.throws(
    () =>
      compileLean(
        `
//@ pure
export function aliasParam(a: number[]): number {
  const b = a;
  b.push(42);
  return b.length;
}
`,
        "alias_param.ts",
      ),
    /function by method is not supported for Lean backend/,
  );

  // Fresh empty Map gets an explicit type annotation so Lean resolves `.insert`.
  const emptyOut = compileLean(
    `
//@ pure
export function table(k: number, v: number): Map<number, number> {
  const m = new Map<number, number>();
  m.set(k, v);
  return m;
}
`,
    "empty_map.ts",
  );
  assert.match(emptyOut.types, /let m : Std\.HashMap Int Int := ∅\n\s+let m := m\.insert k v/, emptyOut.types);
});

test("short-circuit && handles exhaustive returning branches cleanly and avoids exponential transformation work", () => {
  const guardOut = compileLean(
    `
function chk(a: number): boolean {
  let b = false;
  b = a > 0;
  return b;
}
export function ex(x: number | undefined, y: number): number {
  if (y > 0 && chk(y)) {
    if (x !== undefined && y > 0) return x;
    else return 0;
  } else {
    return -1;
  }
}
`,
    "guard_return.ts",
  );
  // Exhaustive returning then-branch emits `return -1` directly in tail position, no `_else` flag.
  assert.doesNotMatch(guardOut.def, /_else/, guardOut.def);
  assert.match(guardOut.def, /return -1\s*$/, guardOut.def);

  // 14 nested monadic conjunctions must stay linear (largest _t index == 13, not exponential).
  const nestedBody = "if (y > 0 && chk(y)) {\n".repeat(14) + "return 1;\n" + "}\n".repeat(14);
  const nestedOut = compileLean(
    `
function chk(a: number): boolean {
  let b = false;
  b = a > 0;
  return b;
}
export function nested(y: number): number {
${nestedBody}
  return 0;
}
`,
    "nested_and.ts",
  );
  const tIndices = [...nestedOut.def.matchAll(/_t(\d+) ← chk/g)].map(m => Number(m[1]));
  assert.equal(tIndices.length, 14, nestedOut.def);
  assert.ok(Math.max(...tIndices) < 20, `expected linear _t allocation, got max=${Math.max(...tIndices)}`);
});
