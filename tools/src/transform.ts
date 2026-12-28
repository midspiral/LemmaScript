/**
 * Transform — Typed IR → Backend IR.
 *
 * Consumes resolved types and classifications.
 * No type lookups, no string parsing, no re-inference.
 */

import type { TExpr, TStmt, TModule, Ty } from "./typedir.js";
import { isNullishStorageTy, anyTExpr, asTAccessPath, containsNat, forEachTExprChild, forEachTStmtChild, forEachTyChild, isBigInt, optAbsent, replacePathInTExpr, replacePathInTStmts, tyEqual, unwrapAlias } from "./typedir.js";
import type { Expr, Stmt, Decl, Module, FnDef, FnDefByMethod, FnMethod, MatchArm, ConstDecl, MatchPattern } from "./ir.js";
import { anyExpr, anyExprInStmts, bindsNameInStmts, forEachExprChild, forEachStmtChild, mapExpr, mapStmt, mapStmtChildren, pWild, pCtor, pLiteral, patternBinders, patternCtor, usesNameInStmts } from "./ir.js";
import type { TypeDeclInfo, VariantInfo } from "./types.js";
import { freshName, freshNameWhere, isUserName } from "./names.js";
import { builtinSpec } from "./builtins.js";
import { lowerIndexedCallback } from "./callback-lowering.js";
import { excludesUndefined, isFalsyCapableTy } from "./condition-facts.js";
import { coversAllVariants, declOf, declOfKind, declOfTy, unionDeclOfTy, tyBaseName, remainingVariant, isAlwaysTruthyTy } from "./typedecls.js";
import {
  buildNestedFieldExpr,
  collectAssignedIrTargets,
  describeReceiver,
  emitWriteBacksForTarget,
  findActiveUnwrapFrame,
  isArrayMutatorWithResult,
  isMutatingCollectionMethod,
  makeUnwrapFrame,
  resolveWriteTargetThroughFrames,
  type WriteBackFrame,
} from "./place-lowering.js";

// ── IR variable-renaming helpers ────────────────────────────

const varE = (name: string): Expr => ({ kind: "var", name });

/** Map `f` over a lambda body unless a parameter rebinds `name`. `mapExpr`
 *  doesn't descend into lambda bodies, so substitutions that must reach
 *  closures call this. Statement binders are tracked only at the body's top
 *  level: a `let`/`let-bind`/`ghostLet` of `name` shadows it for the rest of
 *  the body, and a `for-in` index of `name` shadows it inside that loop. */
function mapLambdaBody(x: Expr & { kind: "lambda" }, name: string, f: (e: Expr) => Expr | null): Expr {
  if (x.params.some(p => p.name === name)) return x;
  const body: Stmt[] = [];
  let shadowed = false;
  for (const s of x.body) {
    if (shadowed) { body.push(s); continue; }
    body.push(s.kind === "forin" && s.idx === name
      ? { ...s, bound: mapExpr(s.bound, f) }
      : mapStmt(s, f));
    if ((s.kind === "let" || s.kind === "declare" || s.kind === "let-bind" || s.kind === "ghostLet") && s.name === name) shadowed = true;
  }
  return { ...x, body };
}

/** Rename free occurrences of `from` to `to`, stopping at every construct that
 *  rebinds `from` — lambda params, `let`/`let-bind`/`ghostLet` (shadows the
 *  rest of the block), `match` arm patterns, `forall`/`exists`, and `for-in`
 *  indices. Capture-avoiding: a nested scope that reintroduces `from` keeps its
 *  own binding untouched. Lambda bodies are walked by `mapLambdaBody`. */
function renameFreeVar(e: Expr, from: string, to: string): Expr {
  const f = (x: Expr): Expr | null => {
    if (x.kind === "var") return x.name === from ? { ...x, name: to } : x;
    // let-expression: `value` is in the outer scope (rename), `body` sees the
    // rebound `from` (leave it), so handle the recursion here to stop descent.
    if (x.kind === "let" && x.name === from) return { ...x, value: mapExpr(x.value, f) };
    if ((x.kind === "forall" || x.kind === "exists") && x.var === from) return x;
    if (x.kind === "match") {
      return { ...x, scrutinee: mapExpr(x.scrutinee, f), arms: x.arms.map(a =>
        patternBinders(a.pattern).includes(from) ? a : { ...a, body: mapExpr(a.body, f) }) };
    }
    if (x.kind === "lambda") return mapLambdaBody(x, from, f);
    return null;
  };
  return mapExpr(e, f);
}

// ── Backend configuration ───────────────────────────────────

export type Backend = "lean" | "dafny";

export interface TransformOptions {
  backend: Backend;
  monadic: boolean;
}

export const LEAN_OPTIONS: TransformOptions = {
  backend: "lean",
  monadic: true,
};

export const DAFNY_OPTIONS: TransformOptions = {
  backend: "dafny",
  monadic: false,
};

/** Active options — set before each transform call. */
let _opts: TransformOptions = DAFNY_OPTIONS;

/** Type declarations — set once per module transform for discriminated union handling. */
let _typeDecls: TypeDeclInfo[] = [];

/** Class names and declared fields in the current module (instances are always objects, hence truthy). */
let _classNames: Set<string> = new Set();
let _classFields: Map<string, readonly { name: string; ty: Ty }[]> = new Map();

function isKnownAlwaysTruthy(ty: Ty): boolean {
  return isAlwaysTruthyTy(ty, _typeDecls, _classNames);
}

function isFunctionTy(ty: Ty, seen: Set<string> = new Set()): boolean {
  if (ty.kind === "fn") return true;
  if (ty.kind !== "user") return false;
  const base = tyBaseName(ty.name);
  if (seen.has(base)) return false;
  seen.add(base);
  const decl = declOf(_typeDecls, base);
  if (decl?.kind === "alias" && decl.aliasOfTy) {
    return isFunctionTy(decl.aliasOfTy, seen);
  }
  return false;
}

/** Constant JS truthiness for always-falsy (`null` / literal `undefined`) and
 *  known always-truthy expressions, or `null` when truthiness depends on the
 *  runtime value. Arbitrary `void` expressions do not fold because TypeScript
 *  allows `() => T` to inhabit `() => void`, so a `void`-typed result may be
 *  truthy at runtime. Logical `&&`/`||` never fold as a whole because `resolve`
 *  types them by their RHS even when the LHS can short-circuit to falsy.
 *  Function values fold only for bound variables (`fs[0]` may be `undefined`). */
function constantTruthiness(e: TExpr): boolean | null {
  if (e.kind === "binop" && (e.op === "&&" || e.op === "||")) return null;
  if (e.ty.kind === "null" || (e.kind === "var" && e.name === "undefined")) return false;
  if (!isKnownAlwaysTruthy(e.ty)) return null;
  return !isFunctionTy(e.ty) || e.kind === "var" ? true : null;
}

/** Names of functions that get a `Pure.` mirror (Lean). A bare reference to one
 *  in a higher-order position resolves to the monadic method, so it must be
 *  redirected to the pure mirror. Set once per module transform. */
let _pureDefNames: Set<string> = new Set();
/** Immutable pure locals bound without `: Int` whose initializer is a non-literal
 *  Lean `Nat` term (e.g. `const id = xs.length` → `let id := xs.size`). Tracked so
 *  downstream `Array<int>` concats/unshift/mixed literals coerce `(id : Int)` while
 *  `Nat`-expecting calls like `ys.slice(id)` and all-`Nat` arrays keep native `Nat`. */
let _leanPureNatVars: ReadonlySet<string> = new Set();
/** Pure locals bound to an all-`Nat` array literal (e.g. `const lengths = [xs.length]`)
 *  whose Lean type is `Array Nat` rather than `Array Int`. */
let _leanPureNatArrayVars: ReadonlySet<string> = new Set();
/** Lean `while`-condition lowering (#465): same-file top-level declarations
 *  that actually emitted a `Pure` mirror (safe to emit as `Pure.<fn>` in a
 *  Velvet `while` guard). As with other Lean `Pure.` call sites (lambdas, HOFs,
 *  pure callers — see #491), `Pure.<fn>` mirrors do not re-check `//@ requires`. */
let _leanWhilePureMirrors: Set<string> = new Set();
let _inWhileCond = false;

/** Verify that every resolved same-file call inside a Lean `while` condition
 *  has an emitted `Pure` mirror. Runs on the original typed guard *before*
 *  `asCondition` so truthiness folding (e.g. array/record-returning helpers)
 *  cannot silently erase an un-mirrored method call. */
function checkLeanWhileCondCalls(cond: TExpr): void {
  anyTExpr(cond, e => {
    if (e.kind === "call" && e.topLevelFn && e.fn.kind === "var" && !_leanWhilePureMirrors.has(e.fn.name)) {
      throw new Error(
        `Lean: cannot call '${e.fn.name}' directly in a while condition because it has no Lean Pure mirror (it is emitted only as a Velvet method). ` +
        `For a simple guard \`while (${e.fn.name}(...))\`, rewrite as \`while (true)\`, evaluate \`${e.fn.name}(...)\` at the top of each iteration, and \`break\` when it returns false (with a \`//@ done_with\` clause on Lean); for a compound guard, keep the call on its original short-circuit path.`,
      );
    }
    return false;
  }, true);
}

/** Discriminated unions whose tag is read as a *value* (`x.kind` compared
 *  to another union's tag, passed as an argument, …). Each gets a generated
 *  `<Union>_<disc>` discriminator function beside its datatype, returning
 *  the source tag strings. Narrowing consumes discriminant *checks*, so this
 *  fires only for surviving reads. Populated during body transforms; drained
 *  into the types file. */
let _neededKindHelpers = new Map<string, TypeDeclInfo>();

function kindHelperName(decl: TypeDeclInfo): string {
  return freshName(`${decl.name}_${decl.discriminant}`);
}

function kindHelperDecl(decl: TypeDeclInfo): Decl {
  return {
    kind: "def",
    name: kindHelperName(decl),
    typeParams: [],
    params: [{ name: "t", type: { kind: "user", name: decl.name } }],
    returnType: { kind: "string" },
    requires: [], ensures: [], decreases: null,
    body: {
      kind: "match", scrutinee: varE("t"),
      arms: decl.variants!.map(v => ({
        pattern: { kind: "ctor" as const, ctor: v.name, binders: v.fields.map((_, i) => `_${i}`) },
        body: { kind: "str" as const, value: v.name },
      })),
    },
  };
}

/** Prefix match-bound field names to avoid capturing user variables.
 *  When prefix is given (the scrutinee name), include it to avoid
 *  collisions in nested matches on different variables. `freshName` closes
 *  the residual gap: a user variable literally named `_value`/`_x_field` in an
 *  arm body would still be captured, so prime on any module-wide collision.
 *  Deterministic, so the pattern binder and its body substitutions agree.
 *  `taken` adds names the arm already reads, such as an outer narrowing's
 *  binder substituted into the arm before this match was lowered. */
function matchBinder(fieldName: string, prefix?: string, taken?: (name: string) => boolean): string {
  const safePrefix = prefix === "\\result"
    ? "result"
    : prefix?.replace(/[^A-Za-z0-9_]/g, "_");
  const base = safePrefix ? `_${safePrefix}_${fieldName}` : `_${fieldName}`;
  return taken ? freshNameWhere(base, n => isUserName(n) || taken(n)) : freshName(base);
}

/** Build a match arm pattern like `.VariantName _v_field1 _v_field2` from variant info. */
function buildMatchPattern(variantName: string, fields: { name: string }[], scopePrefix?: string,
                           taken?: (name: string) => boolean): MatchPattern {
  return pCtor(variantName, ...fields.map(f => matchBinder(f.name, scopePrefix, taken)));
}

/** Build a binder-free wildcard match pattern like `.VariantName _ _` for
 *  imperative union matches that read and update live storage directly (#405). */
function buildWildcardMatchPattern(variantName: string, fields: { name: string }[]): MatchPattern {
  return pCtor(variantName, ...fields.map(() => "_"));
}

const _forofCounters = new Map<string, number>();
function isNat(ty: Ty): boolean { return ty.kind === "nat"; }
function isIntegral(ty: Ty): boolean { return ty.kind === "int" || ty.kind === "nat"; }

/** Coerce an operand to signed `Int` in Lean so subtraction/negation never
 *  elaborates in truncating `Nat`. Idempotent via `(e : Int)` emission; skip
 *  re-wrapping an existing `toInt` or signed subtraction. */
function asLeanInt(e: Expr): Expr {
  if (e.kind === "toInt" || (e.kind === "binop" && e.op === "-")) return e;
  return { kind: "toInt", expr: e };
}
function isArray(ty: Ty): boolean { return ty.kind === "array"; }
function isUser(ty: Ty): boolean { return ty.kind === "user"; }
function classFieldsOfTy(ty: Ty): readonly { name: string; ty: Ty }[] | undefined {
  const resolved = unwrapAlias(ty, resolveAliasInModule);
  return resolved.kind === "user" ? _classFields.get(tyBaseName(resolved.name)) : undefined;
}

/** Truthiness test for a *lowered* value of source type `ty`, used by `||`
 *  and optional/nullish truthiness lowering. Returns null only for known
 *  always-truthy types (records, arrays, classes, etc.) so callers can unwrap
 *  directly. Undeclared/opaque user types return `value` un-folded so the
 *  backend rejects them with a type error (fail closed) instead of assuming
 *  they are always truthy. */
function valueTruthyCond(value: Expr, ty: Ty): Expr | null {
  if (isKnownAlwaysTruthy(ty)) return null;
  if (!isFalsyCapableTy(ty)) return value;
  switch (ty.kind) {
    case "int": case "nat":
      return { kind: "binop", op: "≠", left: value, right: { kind: "num", value: 0 } };
    case "string":
      return { kind: "binop", op: ">", left: { kind: "field", obj: value, field: "length", intrinsic: true }, right: { kind: "num", value: 0 } };
    case "bool":
      return value;
    default:
      return value;
  }
}

// Pure locals can retain Lean's Nat even when the TS type is number.
// Use the same test for bindings and array elements, including aliases.
function isLeanNatElement(e: TExpr): boolean {
  if (e.kind === "var" && _leanPureNatVars.has(e.name)) return true;
  if (e.kind === "binop" && (e.op === "+" || e.op === "*") && e.ty.kind === "int") {
    return isLeanNatElement(e.left) && isLeanNatElement(e.right);
  }
  return isNat(e.ty) || isGuaranteedLeanNat(e);
}

function isLeanNatTerm(e: TExpr): boolean {
  return e.kind !== "num" && isLeanNatElement(e);
}

/** True when `e` is a non-empty array literal whose elements are all Lean `Nat`
 *  (non-negative literals, `.length`/`.size`, `nat` terms, or `_leanPureNatVars`),
 *  so Lean elaborates it as `Array Nat` unless coerced into an `Array Int` context. */
function isAllLeanNatArrayLiteral(e: TExpr): boolean {
  return e.kind === "arrayLiteral" && e.elems.length > 0 &&
    e.elems.every(isLeanNatElement);
}

function isPureNatArray(e: TExpr): boolean {
  if (isAllLeanNatArrayLiteral(e)) return true;
  if (e.kind === "call" && e.builtinId === "array.slice" && e.fn.kind === "field") return isPureNatArray(e.fn.obj);
  if (e.kind === "var" && _leanPureNatArrayVars.has(e.name)) return true;
  if (e.kind === "binop" && e.op === "arrayConcat") return isPureNatArray(e.left) && isPureNatArray(e.right);
  return false;
}

/** True when `e` is an unowned temporary Map/Set copy (`new Map(m)`, `new Set(s)`,
 *  `new Map()`, `new Set()`, or a `.set`/`.add` chain on one) with no other owner. */
function isUnownedFreshCollection(e: TExpr): boolean {
  if ("freshClone" in e && e.freshClone) return true;
  if (e.kind === "arrayLiteral" && (e.ty.kind === "map" || e.ty.kind === "set")) return true;
  if (e.kind === "call" && e.intrinsic === true && e.fn.kind === "var" && e.fn.name === "SetFromSeq") return true;
  if (e.kind === "call" && e.fn.kind === "field" &&
      ((e.fn.obj.ty.kind === "map" && e.fn.field === "set") || (e.fn.obj.ty.kind === "set" && e.fn.field === "add"))) {
    return isUnownedFreshCollection(e.fn.obj);
  }
  return false;
}

function hasMutatingCollectionCall(e: TExpr): boolean {
  return anyTExpr(e, x => {
    if (x.kind !== "call" || x.nonMutating || x.fn.kind !== "field") return false;
    const { obj, field } = x.fn;
    // Map.set and Set.add return the updated collection; when applied to an
    // unowned temporary copy (e.g. `new Map(m).set(k, v)`), no write-back is needed.
    if (isUnownedFreshCollection(obj) &&
        ((obj.ty.kind === "map" && field === "set") || (obj.ty.kind === "set" && field === "add"))) {
      return false;
    }
    return isMutatingCollectionMethod(obj.ty, field) || isArrayMutatorWithResult(obj.ty, field);
  }, true, true);
}

/** True for JS immutable value types (numbers, booleans, strings, and optionals
 *  wrapping them) that cannot hold a mutable reference or closure alias. */
function isPureValueTy(ty: Ty, resolveAlias: (name: string) => Ty | undefined): boolean {
  const u = unwrapAlias(ty, resolveAlias);
  if (u.kind === "int" || u.kind === "nat" || u.kind === "bool" || u.kind === "string") return true;
  if (u.kind === "optional" || u.kind === "nullish") return isPureValueTy(u.inner, resolveAlias);
  return false;
}

/** Evict any variable in `mutLocals` referenced by `e` (including inside lambdas),
 *  because `e` is being stored in a non-value binding or collection where later
 *  shadowing mutations would diverge from JS aliasing semantics. */
function evictReferencedVars(e: TExpr, mutLocals: Set<string>): void {
  if (mutLocals.size === 0) return;
  for (const v of [...mutLocals]) {
    if (anyTExpr(e, x => x.kind === "var" && x.name === v, true, true)) {
      mutLocals.delete(v);
    }
  }
}

function tyContainsUnknown(ty: Ty): boolean {
  if (ty.kind === "unknown") return true;
  let hit = false;
  forEachTyChild(ty, c => { if (tyContainsUnknown(c)) hit = true; });
  return hit;
}

function stmtsAlwaysReturn(stmts: Stmt[]): boolean {
  if (stmts.length === 0) return false;
  const last = stmts[stmts.length - 1];
  if (last.kind === "return") return true;
  if (last.kind === "if") return stmtsAlwaysReturn(last.then) && stmtsAlwaysReturn(last.else);
  if (last.kind === "match") return last.arms.length > 0 && last.arms.every(a => stmtsAlwaysReturn(a.body));
  return false;
}

/** Check if transformed lambda body contains monadic binds. */
function isMonadicBody(stmts: Stmt[]): boolean {
  let hit = false;
  const walk = (s: Stmt): void => {
    if (hit) return;
    if (s.kind === "let-bind" || s.kind === "bind") { hit = true; return; }
    forEachStmtChild(s, undefined, walk, false);
  };
  stmts.forEach(walk);
  return hit;
}


// ── Transform expressions ────────────────────────────────────

/** Prop-valued operators (for specs/invariants). */
const OP_MAP: Record<string, string> = {
  "===": "=", "!==": "≠", ">=": "≥", "<=": "≤", ">": ">", "<": "<",
  "&&": "∧", "||": "∨", "+": "+", "-": "-", "*": "*", "/": "/", "%": "%",
  "==": "=", "!=": "≠", "<==>": "↔",
};

/** Relational operators with their operands swapped (`a < b` ≡ `b > a`). */
const MIRROR_OP: Record<string, string> = { "<": ">", "<=": ">=", ">": "<", ">=": "<=" };

/** Bool-valued operators (for code-level conditions needing Decidable). */
const BOOL_OP_MAP: Record<string, string> = {
  ...OP_MAP, "===": "==", "!==": "!=",
};

/** Arithmetic + comparison ops eligible for int→real operand coercion. */
const NUMERIC_OPS = new Set(["+", "-", "*", "/", "===", "!==", ">=", "<=", ">", "<"]);

function transformExpr(e: TExpr): Expr { return lowerExpr(e, null); }

/** Reduce an if/let/return-shaped statement body to a single expression, for
 *  expression-only lambda bodies. Returns null for shapes that can't be a pure
 *  expression (loops, assignments, bare side effects), so callers leave the
 *  body as statements. A `return` is terminal — statements after it are
 *  unreachable and dropped.
 *    [return e]                          → e
 *    [let x = e, …rest]                  → Expr.let(x, e, flatten(rest))
 *    [if (c) thenStmts elseStmts, …rest] → Expr.if(c, …) where each branch
 *        absorbs `rest` if it doesn't already terminate with a return. */
function flattenLambdaBody(stmts: Stmt[]): Expr | null {
  if (stmts.length === 0) return null;
  const first = stmts[0]!;
  const rest = stmts.slice(1);
  if (first.kind === "return") return first.value;
  if (first.kind === "let" && !first.mutable) {
    const body = flattenLambdaBody(rest);
    return body === null ? null : { kind: "let", name: first.name, value: first.value, body };
  }
  if (first.kind === "if") {
    const thenTerminates = flattenLambdaBody(first.then);
    if (thenTerminates !== null) {
      // then-branch yields a value (ends in return) → `rest` is the else path.
      const elseExpr = flattenLambdaBody(first.else.length > 0 ? [...first.else, ...rest] : rest);
      return elseExpr === null ? null : { kind: "if", cond: first.cond, then: thenTerminates, else: elseExpr };
    }
    // then-branch falls through → both branches continue into `rest`.
    const thenExpr = flattenLambdaBody([...first.then, ...rest]);
    const elseExpr = flattenLambdaBody(first.else.length > 0 ? [...first.else, ...rest] : rest);
    return thenExpr === null || elseExpr === null ? null : { kind: "if", cond: first.cond, then: thenExpr, else: elseExpr };
  }
  // A `switch` lowered to a match-statement: reduce each arm's body to an
  // expression (an arm that doesn't return falls through into `rest`), giving a
  // match-expression — same reduction the `if` case does, one level wider.
  if (first.kind === "match") {
    const arms: MatchArm[] = [];
    for (const arm of first.arms) {
      const armExpr = flattenLambdaBody([...arm.body, ...rest]);
      if (armExpr === null) return null;
      arms.push({ pattern: arm.pattern, body: armExpr });
    }
    return { kind: "match", scrutinee: first.scrutinee, arms };
  }
  return null;
}

/**
 * Lower a typed expression to Backend IR.
 *
 * When `binds` is non-null, embedded method calls are extracted into
 * `let ← ` binds (monadic lifting / selective ANF).  Lifting propagates
 * through binop, unop, and call arguments — the expression kinds where
 * a method call can appear inline in TS.  It does NOT propagate into
 * field, index, record, forall, or exists sub-expressions.
 */

/** JS truthiness coercion for `if`/`while`/`?:` conditions.
 *  Dafny requires bool; coerce number→`!== 0`, string→non-empty, array→`true`
 *  (every array, even `[]`, is truthy in JS).
 *
 *  Rewrites the typed tree, before lowering, and distributes over `&&`/`||`:
 *  each operand of a logical connective is itself in condition position, and the
 *  operands need not share a type — `i >= 0 && carry`, with `carry` an int, is a
 *  bool conjoined with a number. A conjunction takes its type from its right
 *  operand (resolve), so coercing the whole expression by its type would emit
 *  `((i >= 0) && carry) != 0`, which is not well-typed.
 *
 *  Optional conds never arrive here — narrow.ts rewrites them to someMatch. */
function asCondition(e: TExpr): TExpr {
  const bool: Ty = { kind: "bool" };
  if (e.kind === "binop" && (e.op === "&&" || e.op === "||"))
    return { ...e, left: asCondition(e.left), right: asCondition(e.right), ty: bool };
  if (e.ty.kind === "bool") return e;
  if (e.ty.kind === "int" || e.ty.kind === "nat")
    return { kind: "binop", op: "!==", left: e, right: { kind: "num", value: 0, ty: e.ty }, ty: bool };
  if (e.ty.kind === "string")
    return { kind: "binop", op: ">",
      left: { kind: "field", obj: e, field: "length", ty: { kind: "nat" } },
      right: { kind: "num", value: 0, ty: { kind: "nat" } }, ty: bool };
  // Nullish<T> and indexed Option<T> truthiness in `if (x)` / `while (x)` /
  // `x ? a : b` / `x ==> b`: lower as `!(!x)` so `lowerExpr`'s double-negation
  // truthiness rule handles both falsy-capable and always-truthy inners uniformly.
  if (e.ty.kind === "nullish" || e.ty.kind === "optional")
    return { kind: "unop", op: "!", expr: { kind: "unop", op: "!", expr: e, ty: bool }, ty: bool };
  // Constant-truthiness types (`void`/`null` → false; arrays, records, classes,
  // discriminated unions, maps, sets, tuples, non-empty string-literal unions → true).
  // Undeclared/opaque user types stay un-folded so verification fails closed.
  // Preserve expressions with preconditions (calls, indexing, etc.) via `!(!e)`
  // so lowering still verifies them on the selected branch.
  const truthy = constantTruthiness(e);
  if (truthy !== null)
    return hasPreconditionExpr(e)
      ? { kind: "unop", op: "!", expr: { kind: "unop", op: "!", expr: e, ty: bool }, ty: bool }
      : { kind: "bool", value: truthy, ty: bool };
  return e;
}

const asBoolLogical = (e: TExpr): TExpr =>
  e.kind === "binop" && (e.op === "||" || e.op === "&&") ? asCondition(e) : e;

/** Evaluate a constant-truthiness operand for its preconditions/side effects
 *  before yielding its boolean truthiness (`truthy` for `!!e`, `!truthy` for `!e`). */
function lowerConstantTruthy(e: TExpr, result: boolean, binds: Stmt[] | null): Expr {
  const val: Expr = { kind: "bool", value: result };
  const bindsBefore = binds?.length ?? 0;
  const lowered = lowerExpr(e, binds);
  if (!hasPreconditionExpr(e) || (binds && binds.length > bindsBefore && lowered.kind === "var")) return val;
  return { kind: "let", name: freshName(`_truthy${_liftCounter++}`), value: lowered, body: val };
}

function optionMatch(scrutinee: Expr, binder: string, someBody: Expr, noneBody: Expr): Expr {
  return {
    kind: "match", scrutinee,
    arms: [
      { pattern: pCtor("some", binder), body: someBody },
      { pattern: pCtor("none"), body: noneBody },
    ],
  };
}

/** 3-arm `match` on `Nullish<T>` when `Null` and `Undefined` share the same result. */
function nullishMatch(scrutinee: Expr, binder: string, valueBody: Expr, absentBody: Expr): Expr {
  return {
    kind: "match", scrutinee,
    arms: [
      { pattern: pCtor("nullishValue", binder), body: valueBody },
      { pattern: pCtor("nullishNull"), body: absentBody },
      { pattern: pCtor("nullishUndefined"), body: absentBody },
    ],
  };
}

/** Narrow `Nullish<T>` to `Option<T>` (`Value(v) → Some(v)`, `Null`/`Undefined → None`). */
function nullishToOptionMatch(scrutinee: Expr): Expr {
  const bound = matchBinder("value");
  return nullishMatch(
    scrutinee,
    bound,
    { kind: "constructor", name: "some", type: "Option", args: [{ kind: "var", name: bound }] },
    { kind: "constructor", name: "none", type: "Option", args: [] },
  );
}

/** Widen `Option<T>` to `Nullish<T>` (`Some(v) → Value(v)`, `None → Null`/`Undefined`). */
function optionToNullishMatch(scrutinee: Expr, absent: "null" | "undefined"): Expr {
  const bound = matchBinder("value");
  const noneCtor = absent === "null" ? "nullishNull" : "nullishUndefined";
  return optionMatch(scrutinee, bound,
    { kind: "constructor", name: "nullishValue", type: "Nullish", args: [varE(bound)] },
    { kind: "constructor", name: noneCtor, type: "Nullish", args: [] });
}

/** Lower `!x` (`negated = true`) or `!!x` (`negated = false`, synthesized by
 *  `asCondition`) for `Option<T>` and `Nullish<T>` operands. */
function lowerNullableTruthy(inner: TExpr, negated: boolean, binds: Stmt[] | null): Expr {
  const innerExpr = lowerExpr(inner, binds);
  const bound = matchBinder("value");
  const innerTy = inner.ty as Extract<Ty, { kind: "optional" | "nullish" }>;
  const truthy = valueTruthyCond(varE(bound), innerTy.inner);
  if (innerTy.kind === "nullish" && !truthy) {
    const isVal: Expr = { kind: "methodCall", obj: innerExpr, objTy: innerTy, method: "isValue", args: [], monadic: false };
    return negated ? { kind: "unop", op: "¬", expr: isVal } : isVal;
  }
  const present: Expr = truthy
    ? (negated ? { kind: "unop", op: "¬", expr: truthy } : truthy)
    : { kind: "bool", value: !negated };
  const match = innerTy.kind === "nullish" ? nullishMatch : optionMatch;
  return match(innerExpr, bound, present, { kind: "bool", value: negated });
}

/** True for a pure variable or non-union field path that emits cleanly inline
 *  without duplicating complex expressions (such as matches or checked unwraps). */
function isSimpleScrutinee(e: Expr): boolean {
  if (e.kind === "var") return true;
  if (e.kind === "field" && !e.fromUnion) return isSimpleScrutinee(e.obj);
  return false;
}

/** Bind a complex statement-match scrutinee once before matching so multi-use
 *  emitters (e.g. Lean's `if h : (x).isSome then (x).get h`) never duplicate a
 *  match/unwrap expression, while keeping simple var/field paths byte-stable. */
function bindScrutinee(scrutinee: Expr, scrutTy: Ty, binds: Stmt[]): Expr {
  if (isSimpleScrutinee(scrutinee)) return scrutinee;
  const scrutName = freshName(`_scrut${_liftCounter++}`);
  binds.push({ kind: "let", name: scrutName, type: scrutTy, mutable: false, value: scrutinee });
  return varE(scrutName);
}

/** Lean returns a typed result locally. Dafny declares an uninitialized local
 *  and assigns it on every path (checked statically by definite assignment). */
function liftBranch(
  resTy: Ty,
  binds: Stmt[],
  buildStmt: (finish: (arm: LoweredExpr) => Stmt[]) => Stmt,
): Expr {
  const name = freshName(`_branch${_branchCounter++}`);
  if (_opts.backend === "lean") {
    binds.push({
      kind: "let-bind", name,
      value: { kind: "doBlock", type: resTy, body: [buildStmt(arm => [...arm.binds, { kind: "return", value: arm.expr }])] },
    });
    return varE(name);
  }
  binds.push({ kind: "declare", name, type: resTy });
  binds.push(buildStmt(arm => assignArm(name, arm)));
  return varE(name);
}

function lowerIf(cond: Expr, yes: LoweredExpr, no: LoweredExpr, resTy: Ty, binds: Stmt[] | null): Expr {
  if (binds && (yes.binds.length || no.binds.length)) {
    return liftBranch(resTy, binds, finish => ({ kind: "if", cond, then: finish(yes), else: finish(no) }));
  }
  return { kind: "if", cond, then: yes.expr, else: no.expr };
}

/** Scalar fallback. Nullable payloads are handled by narrow as someMatch. */
function lowerValueOr(e: TExpr & { kind: "binop" }, binds: Stmt[] | null): Expr {
  const { left, right, ty } = e;
  const absent = right.kind === "var" && (right.name === "undefined" || right.name === "null");
  const present = (v: Expr) => ty.kind === "optional" || ty.kind === "nullish" || absent
    ? wrapCheckedUnwrapValue(v, ty) : v;

  if (left.kind === "index" && left.obj.ty.kind === "map") {
    const map = lowerExpr(left.obj, binds);
    const key = lowerExpr(left.idx, binds);
    const value: Expr = { kind: "index", arr: map, idx: key };
    const inMap: Expr = { kind: "binop", op: "in", left: key, right: map };
    const truthy = valueTruthyCond(value, left.obj.ty.value);
    const cond: Expr = truthy ? { kind: "if", cond: inMap, then: truthy, else: { kind: "bool", value: false } } : inMap;
    return lowerIf(cond, pureArm(present(value)), lowerArm(right, binds), ty, binds);
  }
  const value = lowerExpr(left, binds);
  if (left.ty.kind === "array") return value;
  if (left.ty.kind === "bool" && absent)
    return { kind: "if", cond: value, then: present(value), else: varE("undefined") };
  if (left.ty.kind === "string" || isIntegral(left.ty) || (left.ty.kind === "user" && right.ty.kind === "string")) {
    const fallback = lowerArm(right, binds);
    const ref = binds && fallback.binds.length ? bindScrutinee(value, left.ty, binds) : value;
    const cond: Expr = left.ty.kind === "user"
      ? { kind: "binop", op: ">", left: { kind: "field", obj: ref, field: "size", intrinsic: true }, right: { kind: "num", value: 0 } }
      : valueTruthyCond(ref, left.ty)!;
    return lowerIf(cond, pureArm(present(ref)), fallback, ty, binds);
  }
  return { kind: "binop", op: OP_MAP[e.op], left: value, right: lowerExpr(right, binds) };
}

/** Lower one-sided `Nullish<T>` or `Option<T>` comparisons against a sentinel
 *  (`null`/`undefined`) or a concrete value, hoisting precondition-bearing
 *  non-nullable operands into `let _cmpN` before matching (#304, #349). */
function lowerNullableComparison(
  rawOp: string,
  left: TExpr,
  right: TExpr,
  nullableKind: "nullish" | "optional",
  binds: Stmt[] | null,
): Expr {
  const isLeftNullable = left.ty.kind === nullableKind;
  const [nullSide, valSide] = isLeftNullable ? [left, right] : [right, left];
  const nullExpr = lowerExpr(nullSide, binds);

  // Sentinel comparison: `x === undefined`, `x === null`, `x == null`, etc.
  if (valSide.kind === "var" && (valSide.name === "undefined" || valSide.name === "null")) {
    const isLoose = rawOp === "==" || rawOp === "!=";
    const isEq = rawOp === "===" || rawOp === "==";
    if (nullableKind === "nullish") {
      const nulTy = nullSide.ty as Extract<Ty, { kind: "nullish" }>;
      if (isLoose) {
        const isVal: Expr = { kind: "methodCall", obj: nullExpr, objTy: nulTy, method: "isValue", args: [], monadic: false };
        return isEq ? { kind: "unop", op: "¬", expr: isVal } : isVal;
      }
      const pred: Expr = {
        kind: "methodCall", obj: nullExpr, objTy: nulTy,
        method: valSide.name === "null" ? "isNull" : "isUndefined", args: [], monadic: false,
      };
      return isEq ? pred : { kind: "unop", op: "¬", expr: pred };
    }
    const optTy = nullSide.ty as Extract<Ty, { kind: "optional" }>;
    // Strict comparison against the OTHER sentinel (`x: T | undefined; x === null`
    // or `x: T | null; x === undefined`) is always false (and `!==` is always true).
    if (!isLoose && valSide.name !== optAbsent(optTy)) {
      return { kind: "bool", value: !isEq };
    }
    return optionMatch(nullExpr, "_", { kind: "bool", value: !isEq }, { kind: "bool", value: isEq });
  }

  // A string literal compared against an optional/nullish user type is the variant
  // constructor (`o === "red"` → `Some(v) => v == Color.red`).
  const innerTy = (nullSide.ty as Extract<Ty, { kind: "optional" | "nullish" }>).inner;
  const valExpr: Expr = valSide.kind === "str" && innerTy.kind === "user"
    ? { kind: "constructor", name: valSide.value, type: innerTy.name, args: [] }
    : lowerExpr(valSide, binds);
  const op = isLeftNullable ? rawOp : MIRROR_OP[rawOp] ?? rawOp;
  const cmpOp = BOOL_OP_MAP[op] ?? op;
  const absentVal = (rawOp === "!==" || rawOp === "!=") ? true : false;
  const bound = matchBinder("value");
  const makeMatch = (rhs: Expr): Expr => {
    const cmpBody: Expr = { kind: "binop", op: cmpOp, left: { kind: "var", name: bound }, right: rhs };
    const absentBody: Expr = { kind: "bool", value: absentVal };
    const match = nullableKind === "nullish" ? nullishMatch : optionMatch;
    return match(nullExpr, bound, cmpBody, absentBody);
  };
  // Precondition preservation (#349): JavaScript evaluates BOTH operands of
  // `===`, `!==`, `<`, `<=`, `>`, `>=` unconditionally. When `valSide` can
  // carry preconditions (calls, indexing, checked reads, div/mod), bind
  // `valExpr` in a `let` BEFORE matching so every precondition is checked even
  // on absent values while keeping Z3's sequence/map triggers unwrapped.
  if (!_inSpec && valExpr.kind !== "var" && hasPreconditionExpr(valSide)) {
    const tmp = freshName(`_cmp${_cmpCounter++}`);
    return { kind: "let", name: tmp, value: valExpr, body: makeMatch({ kind: "var", name: tmp }) };
  }
  return makeMatch(valExpr);
}

/** Wrap an expression in Some/None for optional-typed conditionals.
 *  If the raw TExpr is `undefined`/`null`, emit `.none`; otherwise wrap in `Some`. */
function wrapOptionalBranch(expr: Expr, raw: TExpr): Expr {
  // Set type: "Option" so Lean emits `Option.some`/`Option.none` (qualified).
  // The dotted form `.some`/`.none` would be ambiguous in expression positions
  // like the scrutinee of an outer match. Dafny treats `Option.Some` and bare
  // `Some` equivalently — the qualification is harmless there.
  if (raw.kind === "var" && (raw.name === "undefined" || raw.name === "null")) return { kind: "constructor", name: "none", type: "Option", args: [] };
  if (raw.ty.kind === "nullish" || (raw.ty.kind === "optional" && raw.ty.fromNullish)) {
    return nullishToOptionMatch(expr);
  }
  if (raw.ty.kind === "optional") return expr;  // already Option<T>, don't double-wrap
  return { kind: "constructor", name: "some", type: "Option", args: [expr] };
}

/** Wrap an expression in Nullish.Undefined / Nullish.Null / Nullish.Value for
 *  nullish-typed conditionals and matches (#304). */
function wrapNullishBranch(expr: Expr, raw: TExpr): Expr {
  if (raw.kind === "var" && raw.name === "undefined") {
    return { kind: "constructor", name: "nullishUndefined", type: "Nullish", args: [] };
  }
  if (raw.kind === "var" && raw.name === "null") {
    return { kind: "constructor", name: "nullishNull", type: "Nullish", args: [] };
  }
  if (raw.ty.kind === "nullish" || (raw.ty.kind === "optional" && raw.ty.fromNullish)) return expr;
  if (expr.kind === "if" && raw.kind === "conditional" && raw.ty.kind !== "optional") {
    return { ...expr, then: wrapNullishBranch(expr.then, raw.then), else: wrapNullishBranch(expr.else, raw.else) };
  }
  if (raw.ty.kind === "void" || raw.ty.kind === "null") {
    const ctor = raw.ty.kind === "null" ? "nullishNull" : "nullishUndefined";
    return {
      kind: "let",
      name: freshName(`_nullish${_liftCounter++}`),
      value: expr,
      body: { kind: "constructor", name: ctor, type: "Nullish", args: [] },
    };
  }
  if (raw.ty.kind === "optional") {
    return optionToNullishMatch(expr, optAbsent(raw.ty));
  }
  return { kind: "constructor", name: "nullishValue", type: "Nullish", args: [expr] };
}

/** Wrap using the source arm's type, even when path substitution changed it. */
function wrapBranch(expr: Expr, raw: TExpr, ty: Ty): Expr {
  if (ty.kind === "optional") return wrapOptionalBranch(expr, raw);
  if (ty.kind === "nullish") return wrapNullishBranch(expr, raw);
  return expr;
}

function wrapCheckedUnwrapValue(expr: Expr, storageTy: Ty): Expr {
  if (storageTy.kind === "nullish") {
    return { kind: "constructor", name: "nullishValue", type: "Nullish", args: [expr] };
  }
  return { kind: "app", fn: "Some", args: [expr], intrinsic: true };
}

/** Lean needs `let mut` for any local that is later reassigned. A const local
 *  whose collection field is mutated (`b.items.push(v)` → `b := b.(items := …)`)
 *  becomes an assign in the lowered body, so scan for assign targets and flip
 *  matching lets to mutable. Harmless on Dafny (method locals are `var`); and an
 *  assigned let already forces a method, so purity is unaffected. */
function promoteAssignedLets(stmts: Stmt[]): Stmt[] {
  const assigned = new Set<string>();
  const collect = (s: Stmt): void => {
    if (s.kind === "assign") assigned.add(s.target);
    forEachStmtChild(s, undefined, collect, false);
  };
  stmts.forEach(collect);
  if (assigned.size === 0) return stmts;
  const id = (e: Expr) => e;
  const fix = (ss: Stmt[]): Stmt[] => ss.map(s =>
    mapStmtChildren(
      s.kind === "let" && !s.mutable && assigned.has(s.name) ? { ...s, mutable: true } : s,
      id, fix, false,
    ),
  );
  return fix(stmts);
}

/** Lower an in-place write assigning `newVal` to any writable Place receiver
 *  (`var`, `field` chain, or `checkedUnwrap` around either). */
function buildPlaceWrite(recv: TExpr, newVal: Expr): { target: string; value: Expr } | null {
  if (recv.kind === "var") return { target: recv.name, value: newVal };
  if (recv.kind === "field") {
    const upd = buildNestedFieldUpdate(recv, newVal);
    return upd ? { target: upd.root, value: upd.value } : null;
  }
  if (recv.kind === "checkedUnwrap") {
    const wrapped = wrapCheckedUnwrapValue(newVal, recv.expr.ty);
    return buildPlaceWrite(recv.expr, wrapped);
  }
  return null;
}

/** Reject an in-place mutating call whose receiver is not a variable or field path. */
function unsupportedInPlaceMutation(recv: TExpr, method: string): never {
  throw new Error(
    `Cannot mutate \`${describeReceiver(recv)}.${method}(...)\` in place: ` +
    `receiver must be a variable or field path (bind it to a variable first).`,
  );
}

/** Root variable of a writable Place receiver (`var`, `field` chain, or `checkedUnwrap`). */
function placeRootVar(recv: TExpr): string | null {
  if (recv.kind === "var") return recv.name;
  if (recv.kind === "field") return placeRootVar(recv.obj);
  if (recv.kind === "checkedUnwrap") return placeRootVar(recv.expr);
  return null;
}

/** Build a nested record-update assigning `newVal` to a field-path receiver
 *  rooted at a var: `b.a.items` → `b := b.(a := b.a.(items := newVal))`.
 *  Handles `checkedUnwrap` hops along the path by wrapping the updated record
 *  in `Some(...)`. Returns null if the path isn't a chain of field accesses
 *  (with optional checked unwraps) ending at a var. */
function buildNestedFieldUpdate(recv: TExpr, newVal: Expr): { root: string; value: Expr } | null {
  if (recv.kind !== "field") return null;
  const objTy = recv.obj.ty.kind === "optional" || recv.obj.ty.kind === "nullish" ? recv.obj.ty.inner : recv.obj.ty;
  const unionBase = objTy.kind === "user" && declOfKind(_typeDecls, tyBaseName(objTy.name), "discriminated-union")
    ? tyBaseName(objTy.name)
    : undefined;
  const upd: Expr = {
    kind: "record",
    spread: lowerExpr(recv.obj, null),
    fields: [{ name: recv.field, value: newVal }],
    ...(unionBase ? { ctor: recv.ofVariant, ctorOf: unionBase } : {}),
  };
  if (recv.obj.kind === "var") return { root: recv.obj.name, value: upd };
  if (recv.obj.kind === "field") return buildNestedFieldUpdate(recv.obj, upd);
  if (recv.obj.kind === "checkedUnwrap") {
    const wrapped: Expr = wrapCheckedUnwrapValue(upd, recv.obj.expr.ty);
    if (recv.obj.expr.kind === "var") return { root: recv.obj.expr.name, value: wrapped };
    if (recv.obj.expr.kind === "field") return buildNestedFieldUpdate(recv.obj.expr, wrapped);
  }
  return null;
}

/** Promote every spread segment before concatenation, preserving evaluation
 *  order. A seq<int> needs elementwise conversion; it cannot be cast to real. */
function lowerMinMaxSequence(e: TExpr, real: boolean, binds: Stmt[] | null): Expr {
  if (e.kind === "binop" && e.op === "arrayConcat") {
    return { kind: "binop", op: "arrayConcat",
      left: lowerMinMaxSequence(e.left, real, binds),
      right: lowerMinMaxSequence(e.right, real, binds) };
  }
  if (e.kind === "arrayLiteral") {
    return { kind: "arrayLiteral", elems: e.elems.map(el => {
      const value = lowerExpr(el, binds);
      if (real && isIntegral(el.ty)) return { kind: "toReal", expr: value };
      return _opts.backend === "lean" && isNat(el.ty) ? { kind: "toInt", expr: value } : value;
    }) };
  }
  const value = lowerExpr(e, binds);
  if (_opts.backend === "lean" && e.ty.kind === "array" && isNat(e.ty.elem)) {
    return { kind: "app", fn: "Array.map", args: [{ kind: "var", name: "Int.ofNat" }, value], intrinsic: true };
  }
  return real && e.ty.kind === "array" && isIntegral(e.ty.elem)
    ? { kind: "app", fn: "SeqIntToReal", args: [value] } : value;
}

/** Lower a call argument, narrowing signed `int` → `nat` with a nonnegativity
 *  obligation on Lean when the callee parameter is declared `nat` (including
 *  named `nat` aliases).
 *  - Inside imperative Velvet method bodies (`binds` present), emit an
 *    `assertGadget (0 ≤ arg)` WP obligation + `Int.toNat arg` so `requires`,
 *    loop invariants, and `if` branches can all discharge it.
 *  - Inside pure defs and specs (`binds === null`), emit `checkedToNat arg`
 *    whose `0 ≤ arg` proof obligation is discharged from enclosing dependent
 *    guards (`if _h : ...`, `∀ (_h : ...)`). */
function lowerCallArg(arg: TExpr, paramTy: Ty | undefined, binds: Stmt[] | null): Expr {
  const lowered = lowerExpr(arg, binds);
  if (
    _opts.backend === "lean" &&
    paramTy &&
    unwrapAlias(paramTy, resolveAliasInModule).kind === "nat" &&
    unwrapAlias(arg.ty, resolveAliasInModule).kind === "int"
  ) {
    if (binds) {
      binds.push({ kind: "assert", expr: { kind: "binop", op: "≤", left: { kind: "num", value: 0 }, right: lowered } });
      return { kind: "app", fn: "_root_.Int.toNat", args: [lowered], intrinsic: true };
    }
    return { kind: "checkedToNat", expr: lowered };
  }
  return lowered;
}

interface LoweredExpr { binds: Stmt[]; expr: Expr }

function pureArm(expr: Expr): LoweredExpr {
  return { binds: [], expr };
}

/** Each arm collects its own statements. A pure context disables lifting. */
function lowerArm(e: TExpr, outer: Stmt[] | null): LoweredExpr {
  return outer ? liftMethodCalls(e) : { binds: [], expr: transformExpr(e) };
}

/** Boolean connectives initialize their branch temporary with the left operand. */
function branchTemp(binds: Stmt[], type: Ty, value: Expr): string {
  const name = freshName(`_branch${_branchCounter++}`);
  binds.push({ kind: "let", name, type, mutable: true, value });
  return name;
}

function assignArm(target: string, arm: LoweredExpr): Stmt[] {
  return [...arm.binds, { kind: "assign", target, value: arm.expr }];
}

function lowerExpr(e: TExpr, binds: Stmt[] | null): Expr {
  // Lean spreads are checked Option operations. Lift even a syntactically pure
  // call so total correctness requires the combined array to be nonempty.
  if (_opts.backend === "lean" && e.kind === "call" && e.fn.kind === "var" &&
      (e.fn.name === "MaxOfSeq" || e.fn.name === "MinOfSeq") && e.args.length === 1) {
    const name = binds ? freshName(`_t${_liftCounter++}`) : null;
    const value: Expr = { kind: "app",
      fn: e.fn.name === "MaxOfSeq" ? "LemmaScript.maxOfArray" : "LemmaScript.minOfArray",
      args: [lowerMinMaxSequence(e.args[0], e.ty.kind === "real", binds)], intrinsic: true };
    if (binds && name) {
      binds.push({ kind: "let-bind", name, value });
      return { kind: "var", name };
    }
    return value;
  }

  // Monadic lifting: extract embedded method calls to let-binds.
  // `callKind: "method"` means a global var-fn call (classifyCall returns
  // "method" only for `fn.kind === "var"`). Receiver method calls have
  // callKind "unknown" and fall through to the regular case below where
  // they become `methodCall`.
  if (binds && e.kind === "call" && e.callKind === "method" && e.fn.kind === "var") {
    const name = freshName(`_t${_liftCounter++}`);
    const args = e.args.map((a, i) => lowerCallArg(a, e.paramTys?.[i], binds));
    binds.push({ kind: "let-bind", name, value: { kind: "app", fn: e.fn.name, args } });
    return { kind: "var", name };
  }

  switch (e.kind) {
    case "var":
      if (e.name === "undefined") {
        if (e.ty.kind === "nullish") return { kind: "constructor", name: "nullishUndefined", type: "Nullish", args: [] };
        return { kind: "var", name: "undefined" };
      }
      if (e.name === "null") {
        if (e.ty.kind === "nullish") return { kind: "constructor", name: "nullishNull", type: "Nullish", args: [] };
        return { kind: "var", name: "undefined" };
      }
      return { kind: "var", name: e.name };
    case "num": {
      const literal: Expr = { kind: "num", value: e.value };
      return e.ty.kind === "real" && Number.isInteger(e.value)
        ? { kind: "toReal", expr: literal } : literal;
    }
    case "bigint": return { kind: "bigint", value: e.value };
    case "bool": return { kind: "bool", value: e.value };

    case "str":
      if (e.ty.kind === "user") return { kind: "constructor", name: e.value, type: e.ty.name, args: [] };
      return { kind: "str", value: e.value };

    case "unop":
      // Only `num` folds. A `bigint` payload is a string, so negating it here
      // would coerce through `Number` and round: `-9007199254740993n` stays a
      // structural `unop("-", bigint(...))` and is negated by the emitter.
      // Keep the resolved type so a contextually real literal retains its cast.
      if (e.op === "-" && e.expr.kind === "num")
        return lowerExpr({ ...e.expr, value: -e.expr.value, ty: e.ty }, binds);
      // Double-negated / negated logical connective: distribute condition coercion over operands.
      if (e.op === "!" && e.expr.kind === "unop" && e.expr.op === "!" &&
          e.expr.expr.kind === "binop" && (e.expr.expr.op === "||" || e.expr.expr.op === "&&"))
        return lowerExpr(asCondition(e.expr.expr), binds);
      if (e.op === "!" && e.expr.kind === "binop" && (e.expr.op === "||" || e.expr.op === "&&"))
        return { kind: "unop", op: "¬", expr: lowerExpr(asCondition(e.expr), binds) };
      // String truthiness: !str → str == ""
      if (e.op === "!" && e.expr.ty.kind === "string")
        return { kind: "binop", op: "=", left: lowerExpr(e.expr, binds), right: { kind: "str", value: "" } };
      // Double negation / negation of Nullish<T> or Option<T> truthiness.
      if (e.op === "!" && e.expr.kind === "unop" && e.expr.op === "!" &&
          (e.expr.expr.ty.kind === "nullish" || e.expr.expr.ty.kind === "optional")) {
        return lowerNullableTruthy(e.expr.expr, false, binds);
      }
      if (e.op === "!" && (e.expr.ty.kind === "nullish" || e.expr.ty.kind === "optional")) {
        return lowerNullableTruthy(e.expr, true, binds);
      }
      // Number truthiness: !n → n == 0
      if (e.op === "!" && (e.expr.ty.kind === "int" || e.expr.ty.kind === "nat"))
        return { kind: "binop", op: "=", left: lowerExpr(e.expr, binds), right: { kind: "num", value: 0 } };
      // Constant-truthiness types (`void`/`null` → false; arrays, records, classes,
      // discriminated unions, maps, sets, tuples → true), preserving any preconditions
      // or lifted side effects on the operand.
      if (e.op === "!" && e.expr.kind === "unop" && e.expr.op === "!") {
        const truthy = constantTruthiness(e.expr.expr);
        if (truthy !== null) return lowerConstantTruthy(e.expr.expr, truthy, binds);
      }
      if (e.op === "!") {
        const truthy = constantTruthiness(e.expr);
        if (truthy !== null) return lowerConstantTruthy(e.expr, !truthy, binds);
      }
      const inner = lowerExpr(e.expr, binds);
      if (_opts.backend === "lean" && e.op === "-" && e.ty.kind === "int" && e.expr.kind !== "bigint") {
        return { kind: "unop", op: "-", expr: asLeanInt(inner) };
      }
      return { kind: "unop", op: e.op === "!" ? "¬" : e.op, expr: inner };

    case "binop": {
      // Implication: flatten (A && B) ==> C → implies [A, B] C
      // Spec-only — no lifting through premises/conclusion.
      if (e.op === "==>") {
        const { premises, conclusion } = flattenImpl(e);
        return {
          kind: "implies",
          premises: premises.map(p => transformExpr(p.ty.kind === "optional" || p.ty.kind === "nullish" ? asCondition(p) : asBoolLogical(p))),
          conclusion: transformExpr(conclusion),
        };
      }
      // Boolean connectives evaluate the RHS only if the left operand selects
      // it. Keep lifted calls in that branch instead of hoisting them eagerly.
      if ((e.op === "&&" || e.op === "||") && e.left.ty.kind === "bool" && e.right.ty.kind === "bool") {
        const left = lowerExpr(e.left, binds);
        const right = lowerArm(e.right, binds);
        if (binds && right.binds.length) {
          const name = branchTemp(binds, { kind: "bool" }, left);
          const value = varE(name);
          binds.push({ kind: "if", cond: e.op === "&&" ? value : { kind: "unop", op: "¬", expr: value },
            then: assignArm(name, right), else: [] });
          return value;
        }
        return { kind: "binop", op: OP_MAP[e.op], left, right: right.expr };
      }
      if (e.op === "||") return lowerValueOr(e, binds);
      // Discriminant check: x.discriminant === "foo" → x = .foo (before generic string literal comparison)
      if ((e.op === "===" || e.op === "!==") && e.left.kind === "field" && e.left.isDiscriminant && e.right.kind === "str") {
        const objTy = e.left.obj.ty.kind === "user" ? e.left.obj.ty.name : undefined;
        return {
          kind: "binop",
          op: e.op === "===" ? "=" : "≠",
          left: transformExpr(e.left.obj),
          right: { kind: "constructor", name: e.right.value, type: objTy, args: [] },
        };
      }
      // Literal null/undefined comparison (e.g. `null === undefined` → false,
      // `null == undefined` → true, `null === null` → true).
      if (["===", "!==", "==", "!="].includes(e.op) &&
          e.left.kind === "var" && (e.left.name === "null" || e.left.name === "undefined") &&
          e.right.kind === "var" && (e.right.name === "null" || e.right.name === "undefined")) {
        const isLoose = e.op === "==" || e.op === "!=";
        const eq = isLoose ? true : e.left.name === e.right.name;
        const res = (e.op === "===" || e.op === "==") ? eq : !eq;
        return { kind: "bool", value: res };
      }
      // String literal comparison — constructor if user type, string literal if string.
      // Skip when the left is optional/nullish: fall through to the nullable-comparison rules,
      // which unwrap and compare the inner value (`Some(v) => v == ""`).
      if ((e.op === "===" || e.op === "!==") && e.right.kind === "str" &&
          e.left.ty.kind !== "optional" && e.left.ty.kind !== "nullish") {
        const left = lowerExpr(e.left, binds);
        const leftTy = e.left.ty.kind === "user" ? e.left.ty.name : undefined;
        const right: Expr = isUser(e.left.ty)
          ? { kind: "constructor", name: e.right.value, type: leftTy, args: [] }
          : { kind: "str", value: e.right.value };
        return { kind: "binop", op: e.op === "===" ? "=" : "≠", left, right };
      }
      // Two-sided nullable equality/inequality rules (#304):
      //   1. Opposite-sentinel Option<T> (`T | null` vs `T | undefined`) under ===/!==:
      //      None vs None is false for === (null !== undefined).
      //   2. Nullish<T> vs Nullish<T> under loose ==/!=:
      //      Null vs Undefined is true for == (null == undefined).
      //   3. Nullish<T> vs Option<T> under ===/!==/==/!=:
      //      Nested match comparing Value/Some, plus sentinel match on Null/Undefined vs None.
      if (["===", "!==", "==", "!="].includes(e.op)) {
        const isLoose = e.op === "==" || e.op === "!=";
        const isEq = e.op === "===" || e.op === "==";
        const cmpOp = isEq ? "=" : "≠";
        if (!isLoose && e.left.ty.kind === "optional" && e.right.ty.kind === "optional" &&
            optAbsent(e.left.ty) !== optAbsent(e.right.ty)) {
          const lExpr = lowerExpr(e.left, binds);
          const rExpr = lowerExpr(e.right, binds);
          const lv = matchBinder("lv");
          const rv = matchBinder("rv");
          return {
            kind: "match", scrutinee: lExpr,
            arms: [
              { pattern: pCtor("some", lv), body: {
                kind: "match", scrutinee: rExpr,
                arms: [
                  { pattern: pCtor("some", rv), body: { kind: "binop", op: cmpOp, left: { kind: "var", name: lv }, right: { kind: "var", name: rv } } },
                  { pattern: pCtor("none"), body: { kind: "bool", value: !isEq } },
                ],
              } },
              { pattern: pCtor("none"), body: { kind: "bool", value: !isEq } },
            ],
          };
        }
        if (isLoose && e.left.ty.kind === "nullish" && e.right.ty.kind === "nullish") {
          const lExpr = lowerExpr(e.left, binds);
          const rExpr = lowerExpr(e.right, binds);
          const lv = matchBinder("lv");
          const rv = matchBinder("rv");
          const absentArm: Expr = {
            kind: "match", scrutinee: rExpr,
            arms: [
              { pattern: pCtor("nullishValue", "_"), body: { kind: "bool", value: !isEq } },
              { pattern: pCtor("nullishNull"), body: { kind: "bool", value: isEq } },
              { pattern: pCtor("nullishUndefined"), body: { kind: "bool", value: isEq } },
            ],
          };
          return {
            kind: "match", scrutinee: lExpr,
            arms: [
              { pattern: pCtor("nullishValue", lv), body: {
                kind: "match", scrutinee: rExpr,
                arms: [
                  { pattern: pCtor("nullishValue", rv), body: { kind: "binop", op: cmpOp, left: { kind: "var", name: lv }, right: { kind: "var", name: rv } } },
                  { pattern: pCtor("nullishNull"), body: { kind: "bool", value: !isEq } },
                  { pattern: pCtor("nullishUndefined"), body: { kind: "bool", value: !isEq } },
                ],
              } },
              { pattern: pCtor("nullishNull"), body: absentArm },
              { pattern: pCtor("nullishUndefined"), body: absentArm },
            ],
          };
        }
        if ((e.left.ty.kind === "nullish" && e.right.ty.kind === "optional") ||
            (e.left.ty.kind === "optional" && e.right.ty.kind === "nullish")) {
          const [nulSide, optSide] = e.left.ty.kind === "nullish" ? [e.left, e.right] : [e.right, e.left];
          const nulExpr = lowerExpr(nulSide, binds);
          const optExpr = lowerExpr(optSide, binds);
          const optAbs = optAbsent(optSide.ty as Extract<Ty, { kind: "optional" }>);
          const nv = matchBinder("nv");
          const ov = matchBinder("ov");
          const nullMatchesNone = isLoose || optAbs === "null";
          const undefMatchesNone = isLoose || optAbs === "undefined";
          const makeAbsentArm = (matchesNone: boolean): Expr => ({
            kind: "match", scrutinee: optExpr,
            arms: [
              { pattern: pCtor("some", "_"), body: { kind: "bool", value: !isEq } },
              { pattern: pCtor("none"), body: { kind: "bool", value: isEq ? matchesNone : !matchesNone } },
            ],
          });
          return {
            kind: "match", scrutinee: nulExpr,
            arms: [
              { pattern: pCtor("nullishValue", nv), body: {
                kind: "match", scrutinee: optExpr,
                arms: [
                  { pattern: pCtor("some", ov), body: { kind: "binop", op: cmpOp, left: { kind: "var", name: nv }, right: { kind: "var", name: ov } } },
                  { pattern: pCtor("none"), body: { kind: "bool", value: !isEq } },
                ],
              } },
              { pattern: pCtor("nullishNull"), body: makeAbsentArm(nullMatchesNone) },
              { pattern: pCtor("nullishUndefined"), body: makeAbsentArm(undefMatchesNone) },
            ],
          };
        }
      }
      // One-sided Nullish<T> or Option<T> comparison against null/undefined/value (#304, #349).
      if (["===", "!==", "==", "!=", ">=", "<=", ">", "<"].includes(e.op)) {
        const oneNullish = (e.left.ty.kind === "nullish") !== (e.right.ty.kind === "nullish");
        const oneOptional = !oneNullish && (e.left.ty.kind === "optional") !== (e.right.ty.kind === "optional");
        if (oneNullish || oneOptional) {
          return lowerNullableComparison(e.op, e.left, e.right, oneNullish ? "nullish" : "optional", binds);
        }
      }
      // Definite non-nullable value compared against `null` or `undefined`
      // (e.g. `x === null` inside a `someMatch` body where `x` was already unwrapped
      // to `int`): constant-fold to `false` (for ===/==) or `true` (for !==/!=)
      // while preserving any side-effecting lifts in the non-sentinel operand.
      if (["===", "!==", "==", "!="].includes(e.op)) {
        const isSentinel = (x: TExpr) => x.kind === "var" && (x.name === "null" || x.name === "undefined");
        if (isSentinel(e.left) !== isSentinel(e.right)) {
          const sentinel = isSentinel(e.left) ? e.left : e.right;
          const other = isSentinel(e.left) ? e.right : e.left;
          const k = other.ty.kind;
          if (k === "user" && _typeParams.has(tyBaseName(other.ty.name))) {
            throw new Error(`Cannot compare unconstrained type parameter '${tyBaseName(other.ty.name)}' against ${sentinel.kind === "var" ? sentinel.name : "null/undefined"}`);
          }
          if (k !== "optional" && k !== "nullish" && k !== "unknown" && k !== "void" && k !== "null" &&
              excludesUndefined(other, _typeDecls, _typeParams)) {
            lowerExpr(other, binds);
            return { kind: "bool", value: e.op === "!==" || e.op === "!=" };
          }
        }
      }
      // String concatenation: `+` with a string operand. Stringify int/nat
      // operands (Dafny NatToString, Lean toString) and join with arrayConcat
      // (rendered `+` in Dafny, `++` in Lean).
      if (e.op === "+" && (e.left.ty.kind === "string" || e.right.ty.kind === "string")) {
        const strify = (o: TExpr): Expr => {
          if (o.ty.kind !== "int" && o.ty.kind !== "nat") return lowerExpr(o, binds);
          // Lean `toString` handles any Int; Dafny needs IntToString for signed
          // ints (NatToString is nat-only).
          const fn = _opts.backend !== "dafny" ? "ToString" : o.ty.kind === "nat" ? "NatToString" : "IntToString";
          return { kind: "app", fn, args: [lowerExpr(o, binds)], intrinsic: true };
        };
        return { kind: "binop", op: "arrayConcat", left: strify(e.left), right: strify(e.right) };
      }
      // JS `%` is truncated (sign of the dividend); a signed `int` differs from the
      // Euclidean `%` of Dafny/Lean, so route it through JSRem (Lean: `Int.tmod`).
      if (e.op === "%" && e.left.ty.kind === "int") {
        return { kind: "app", fn: "JSRem", args: [lowerExpr(e.left, binds), lowerExpr(e.right, binds)], intrinsic: true };
      }
      // JS bigint `/` truncates toward zero (`-3n / 2n === -1n`); it differs from the
      // floored `/` of Dafny/Lean, so route it through JSTruncDiv (Lean: `Int.tdiv`).
      if (e.op === "/" && e.ty.kind === "int") {
        return { kind: "app", fn: "JSTruncDiv", args: [lowerExpr(e.left, binds), lowerExpr(e.right, binds)], intrinsic: true };
      }
      // JS string ordering is lexicographic vs Dafny's seq prefix order, so route
      // through JSStringLt. Dafny-only: Lean's native `<` is already lexicographic.
      if (_opts.backend === "dafny" && ["<", "<=", ">", ">="].includes(e.op) && e.left.ty.kind === "string") {
        const l = lowerExpr(e.left, binds), r = lowerExpr(e.right, binds);
        const lt = (x: Expr, y: Expr): Expr => ({ kind: "app", fn: "JSStringLt", args: [x, y] });
        const not = (x: Expr): Expr => ({ kind: "unop", op: "¬", expr: x });
        if (e.op === "<") return lt(l, r);
        if (e.op === ">") return lt(r, l);
        if (e.op === "<=") return not(lt(r, l));
        return not(lt(l, r));  // >=
      }
      // Numeric int→real coercion. After resolve, `/` is always real, and any
      // arithmetic/comparison mixing real and integral operands is real-valued.
      // Lift each integral operand to `real` so the backend sees homogeneous
      // real operations (Dafny `as real`, Lean Int→Float).
      if (NUMERIC_OPS.has(e.op)) {
        const realCtx = e.ty.kind === "real" || e.left.ty.kind === "real" || e.right.ty.kind === "real";
        if (realCtx) {
          const lift = (operand: TExpr): Expr => {
            const lowered = lowerExpr(operand, binds);
            return isIntegral(operand.ty) ? { kind: "toReal", expr: lowered } : lowered;
          };
          return { kind: "binop", op: OP_MAP[e.op] ?? e.op, left: lift(e.left), right: lift(e.right) };
        }
        // Preserve signed subtraction in Lean: without Int operand casts, Lean
        // elaborates `Nat - Nat` (and un-ascribed locals/array literals that
        // defaulted to Nat) as saturating `Nat.sub` (#429).
        if (_opts.backend === "lean" && e.op === "-" && e.ty.kind === "int") {
          return {
            kind: "binop",
            op: "-",
            left: asLeanInt(lowerExpr(e.left, binds)),
            right: asLeanInt(lowerExpr(e.right, binds)),
          };
        }
      }
      if (_opts.backend === "lean" && e.op === "arrayConcat" &&
          e.ty.kind === "array" && e.ty.elem.kind === "int" &&
          (!isPureNatArray(e.left) || !isPureNatArray(e.right))) {
        const lowerConcatSide = (side: TExpr): Expr => {
          if (side.kind === "arrayLiteral") {
            return {
              kind: "arrayLiteral",
              elems: side.elems.map(el => {
                const lowered = lowerExpr(el, binds);
                return isLeanNatTerm(el) ? asLeanInt(lowered) : lowered;
              }),
            };
          }
          if (side.kind === "binop" && side.op === "arrayConcat") {
            return { kind: "binop", op: "arrayConcat", left: lowerConcatSide(side.left), right: lowerConcatSide(side.right) };
          }
          return lowerExpr(side, binds);
        };
        return { kind: "binop", op: "arrayConcat", left: lowerConcatSide(e.left), right: lowerConcatSide(e.right) };
      }
      return {
        kind: "binop",
        op: OP_MAP[e.op] ?? e.op,
        left: lowerExpr(e.left, binds),
        right: lowerExpr(e.right, binds),
      };
    }

    case "field": {
      const objTy = unwrapAlias(e.obj.ty, resolveAliasInModule);
      if (e.field === "length" && isArray(objTy))
        return { kind: "field", obj: transformExpr(e.obj), field: "size", intrinsic: true };
      if (e.field === "length" && objTy.kind === "string")
        return { kind: "field", obj: transformExpr(e.obj), field: "length", intrinsic: true };
      if (e.field === "size" && (objTy.kind === "map" || objTy.kind === "set"))
        return { kind: "field", obj: transformExpr(e.obj), field: "collectionSize", intrinsic: true };
      if (_inSpec && e.field === "keys" && objTy.kind === "map")
        return { kind: "field", obj: transformExpr(e.obj), field: "keys", intrinsic: true };
      if (e.field === "toNat" && (isIntegral(objTy) || (_inSpec && objTy.kind === "unknown")))
        return { kind: "toNat", expr: transformExpr(e.obj) };
      if (e.intrinsicField)
        return { kind: "field", obj: transformExpr(e.obj), field: e.intrinsicField, intrinsic: true };
      if (_inSpec && objTy.kind === "unknown" &&
          (e.field === "length" || e.field === "size" || e.field === "keys"))
        return { kind: "field", obj: transformExpr(e.obj), field: e.field, intrinsic: true };
      // Boolean discriminant bare access: `result.ok` where Result has variants
      // {ok: true, ...} | {ok: false, ...}. String discriminants are always used via
      // comparison (x.kind === 'Foo' → x.Foo?), but boolean discriminants are used
      // as bare truthiness checks. Emit as the Dafny discriminator predicate for the
      // 'true' variant: result.ok → result.true_?
      if (e.isDiscriminant && objTy.kind === "user") {
        const decl = unionDeclOfTy(_typeDecls, objTy);
        if (decl?.variants?.some(v => v.name === "true")) {
          return { kind: "field", obj: transformExpr(e.obj), field: "true_?", intrinsic: true };
        }
        // Surviving string-discriminant read (`x.kind` used as a value —
        // compared against another union's tag, passed as an argument, …):
        // lower to the generated per-union discriminator function, which
        // returns the source tag strings. Narrowing consumes discriminant
        // *checks*; this catches reads that survive as values.
        if (decl?.variants && decl.discriminant && decl.discriminant !== "__isArray__") {
          _neededKindHelpers.set(decl.name, decl);
          return { kind: "app", fn: kindHelperName(decl), args: [lowerExpr(e.obj, binds)] };
        }
      }
      // Union destructor: `x.field` where x is a discriminated union and `field`
      // is a data field of one of its variants. Dafny reads the destructor
      // directly; Lean has no field projection on a multi-ctor inductive, so tag
      // the node with the union's base name and let the Lean emitter `match`.
      if (objTy.kind === "user") {
        const baseName = tyBaseName(objTy.name);
        const decl = declOfKind(_typeDecls, baseName, "discriminated-union");
        const owners = decl?.variants?.filter(v => v.fields.some(f => f.name === e.field)) ?? [];
        if (owners.length > 0) {
          // Shared field name with differing declared types: those destructors
          // are renamed per-constructor (e.g. `value` → `value_a`, `value_a` →
          // `value_a_a`), so falling through to plain `sh.<field>` can resolve to
          // a different renamed destructor and verify a false contract. Require a
          // known variant (`e.ofVariant`) for mixed-type union projections.
          const ownerTy = (v: VariantInfo) => v.fields.find(f => f.name === e.field)?.type;
          const differ = owners.some(v => {
            const a = ownerTy(v), b = ownerTy(owners[0]);
            return a && b && !tyEqual(a, b);
          });
          if (differ && !e.ofVariant) {
            throw new Error(
              `cannot read '${e.field}' on '${baseName}' without narrowing to a variant first (variants give '${e.field}' different types)`,
            );
          }
          const ctor = e.ofVariant;
          return { kind: "field", obj: transformExpr(e.obj), field: e.field, fromUnion: baseName, ctor };
        }
      }
      return { kind: "field", obj: transformExpr(e.obj), field: e.field };
    }

    case "index": {
      if (e.obj.ty.kind === "string") {
        return { kind: "stringIndex", str: lowerExpr(e.obj, binds), idx: lowerExpr(e.idx, binds) };
      }
      const idx = transformExpr(e.idx);
      if (e.obj.ty.kind === "tuple") {
        // resolve guarantees a numeric-literal index here; project at that slot.
        return { kind: "tupleProj", obj: transformExpr(e.obj), index: (e.idx as { value: number }).value, arity: e.obj.ty.elems.length };
      }
      if (e.obj.ty.kind === "map") {
        // Mirrors the .get() → .getDirect switch below: when resolve has
        // narrowed the key (via `k in m`), or the result type is already
        // non-optional/non-nullish, emit direct access; otherwise emit `get`.
        const method = (e.narrowedMapKey || (e.ty.kind !== "optional" && e.ty.kind !== "nullish")) ? "getDirect" : "get";
        return { kind: "methodCall", obj: transformExpr(e.obj), objTy: e.obj.ty, method, args: [idx], monadic: false };
      }
      const wrappedIdx = isArray(e.obj.ty) && !isNat(e.idx.ty) ? { kind: "toNat" as const, expr: idx } : idx;
      return { kind: "index", arr: transformExpr(e.obj), idx: wrappedIdx };
    }

    case "call": {
      if (_opts.backend === "dafny" && e.fn.kind === "var" &&
          (e.fn.name === "MaxOfSeq" || e.fn.name === "MinOfSeq") && e.args.length === 1) {
        const real = e.ty.kind === "real";
        return { kind: "app", fn: real ? `${e.fn.name}Real` : e.fn.name,
          args: [lowerMinMaxSequence(e.args[0], real, binds)] };
      }
      // Array.isArray(x) on a synth array-union (discriminant "__isArray__")
      // → constructor predicate `x.ArrayBranch?`. Used in spec ensures and
      // anywhere `Array.isArray` escapes the narrowing rule (narrow rewrites
      // top-level if-cond Array.isArray uses; this catches the rest).
      if (e.fn.kind === "field" && e.fn.obj.kind === "var" && e.fn.obj.name === "Array" &&
          e.fn.field === "isArray" && e.args.length === 1) {
        const arg = e.args[0];
        if (arg.ty.kind === "user") {
          const decl = declOfTy(_typeDecls, arg.ty);
          if (decl?.kind === "discriminated-union" && decl.discriminant === "__isArray__") {
            return {
              kind: "binop", op: "=",
              left: lowerExpr(arg, binds),
              right: { kind: "constructor", name: "ArrayBranch", type: arg.ty.name, args: [] },
            };
          }
        }
      }
      // String.fromCharCode(n) → preamble function (inverse of charCodeAt,
      // which lowers to `(s[i] as int)`).
      if (e.fn.kind === "field" && e.fn.obj.kind === "var" && e.fn.obj.name === "String" &&
          e.fn.field === "fromCharCode" && e.args.length === 1) {
        return { kind: "app", fn: "StringFromCharCode", args: [lowerExpr(e.args[0], binds)] };
      }
      // Number.isSafeInteger(n) on an integer: a bigint is never a safe integer
      // in JS, so the result is false. A `number` is an unbounded integer in the
      // model, so the JS bound -(2^53 - 1) <= n <= 2^53 - 1 must be stated.
      if (e.fn.kind === "field" && e.fn.obj.kind === "var" && e.fn.obj.name === "Number" &&
          e.fn.field === "isSafeInteger" && e.args.length === 1 && isIntegral(e.args[0].ty)) {
        if (isBigInt(e.args[0].ty)) {
          // The result is false, but JS still evaluates the argument. Keep
          // lifted method calls and pure expressions' proof obligations.
          const value = lowerExpr(e.args[0], binds);
          const result: Expr = { kind: "bool", value: false };
          if (value.kind === "var" || value.kind === "bigint") return result;
          const name = freshName("_safeIntegerArg");
          if (binds) {
            binds.push({ kind: "let", name, type: e.args[0].ty, mutable: false, value });
            return result;
          }
          return { kind: "let", name, type: e.args[0].ty, value, body: result };
        }
        const n = lowerExpr(e.args[0], binds);
        const max = 9007199254740991;
        return {
          kind: "binop", op: "∧",
          left: { kind: "binop", op: "≤", left: { kind: "num", value: -max }, right: n },
          right: { kind: "binop", op: "≤", left: n, right: { kind: "num", value: max } },
        };
      }
      // Number.isSafeInteger(x) on a real: check integrality and safe range via
      // a preamble predicate.
      if (e.fn.kind === "field" && e.fn.obj.kind === "var" && e.fn.obj.name === "Number" &&
          e.fn.field === "isSafeInteger" && e.args.length === 1 && e.args[0].ty.kind === "real") {
        return { kind: "app", fn: "IsSafeIntegerReal", args: [lowerExpr(e.args[0], binds)] };
      }
      // Math.abs/min/max preserve the resolved numeric type. Mixed operands
      // need explicit int/nat→real coercions, just like real binary operations.
      if (e.fn.kind === "field" && e.fn.obj.kind === "var" && e.fn.obj.name === "Math") {
        const minMax = (e.fn.field === "min" || e.fn.field === "max") && e.args.length >= 1;
        const fn = e.fn.field === "abs" && e.args.length === 1 ? "MathAbs"
          : minMax ? (e.fn.field === "min" ? "MathMin" : "MathMax") : null;
        if (fn) {
          const real = e.ty.kind === "real";
          const args = e.args.map((arg): Expr => {
            const lowered = lowerExpr(arg, binds);
            if (real && isIntegral(arg.ty)) return { kind: "toReal", expr: lowered };
            return _opts.backend === "lean" && minMax && e.ty.kind === "int" && isNat(arg.ty)
              ? { kind: "toInt", expr: lowered } : lowered;
          });
          const helper = real ? `${fn}Real` : _opts.backend === "lean" && minMax
            ? `${e.fn.field === "min" ? "Min" : "Max"}.${e.fn.field}` : fn;
          // Unary min/max is identity. Fold positional arguments through the
          // binary helpers so scalar bounds need no sequence/index proofs.
          return minMax
            ? args.slice(1).reduce<Expr>((acc, arg) => ({ kind: "app", fn: helper, args: [acc, arg], intrinsic: true }), args[0])
            : { kind: "app", fn: helper, args, intrinsic: true };
        }
      }
      // Math.ceil(x): CeilReal on real args, identity on int
      if (e.fn.kind === "field" && e.fn.field === "ceil" && e.fn.obj.kind === "var" && e.fn.obj.name === "Math" && e.args.length === 1) {
        const arg = e.args[0];
        if (arg.ty.kind === "real")
          return { kind: "app", fn: "CeilReal", args: [lowerExpr(arg, binds)] };
        return lowerExpr(arg, binds);
      }
      // Math.floor(x):
      //   - a / b on integral operands → integer floor division, kept in
      //     integer arithmetic (JSFloorDiv on Dafny; on Lean, native `/` is
      //     Euclidean `Int.ediv` which matches floor division only when the
      //     divisor is non-negative, so signed/negative divisors emit
      //     qualified `Int.fdiv` directly to avoid colliding with a user
      //     function named `JSFloorDiv`). Checked first: after resolve, `a / b`
      //     is typed `real`, so the real branch below would otherwise drag it
      //     into real arithmetic.
      //   - real arg → FloorReal (Dafny's .Floor)
      //   - int arg → identity
      if (e.fn.kind === "field" && e.fn.field === "floor" && e.fn.obj.kind === "var" && e.fn.obj.name === "Math" && e.args.length === 1) {
        const arg = e.args[0];
        if (arg.kind === "binop" && arg.op === "/" && isIntegral(arg.left.ty) && isIntegral(arg.right.ty)) {
          const l = lowerExpr(arg.left, binds), r = lowerExpr(arg.right, binds);
          if (_opts.backend === "dafny") {
            return { kind: "app", fn: "JSFloorDiv", args: [l, r] };
          }
          const nonnegDivisor = isNat(arg.right.ty) ||
            (arg.right.kind === "num" && arg.right.value > 0) ||
            (arg.right.kind === "bigint" && BigInt(arg.right.value) > 0n);
          return nonnegDivisor
            ? { kind: "binop", op: "/", left: l, right: r }
            : { kind: "app", fn: "Int.fdiv", args: [l, r], intrinsic: true };
        }
        if (arg.ty.kind === "real")
          return { kind: "app", fn: "FloorReal", args: [lowerExpr(arg, binds)] };
        return lowerExpr(arg, binds);
      }
      // Math.trunc(x) / Math.round(x):
      //   - trunc(a / b) on integral operands → JSTruncDiv (Lean: Int.tdiv),
      //     checked first for the same reason as the floor case above
      //   - integral arg → identity
      //   - real arg (Dafny only) → TruncReal(x) / FloorReal(x + 0.5); JS
      //     rounds halfway ties toward +Infinity
      // A bigint argument (a JS TypeError) would otherwise lower to the
      // identity, and a Lean real argument has no lowering, so both are
      // rejected. Other calls fall through to the unsupported-call error.
      if (e.fn.kind === "field" && (e.fn.field === "trunc" || e.fn.field === "round") &&
          e.fn.obj.kind === "var" && e.fn.obj.name === "Math" && e.args.length === 1 &&
          (isIntegral(e.args[0].ty) || e.args[0].ty.kind === "real")) {
        const name = `Math.${e.fn.field}`;
        const arg = e.args[0];
        if (isBigInt(arg.ty))
          throw new Error(`${name} does not accept a bigint argument (JavaScript throws TypeError)`);
        if (e.fn.field === "trunc" && arg.kind === "binop" && arg.op === "/" &&
            isIntegral(arg.left.ty) && isIntegral(arg.right.ty)) {
          return { kind: "app", fn: "JSTruncDiv", args: [lowerExpr(arg.left, binds), lowerExpr(arg.right, binds)], intrinsic: true };
        }
        if (isIntegral(arg.ty)) return lowerExpr(arg, binds);
        if (_opts.backend !== "dafny")
          throw new Error("real arithmetic is not supported by the Lean backend (needs noncomputable ℝ / Mathlib).");
        const x = lowerExpr(arg, binds);
        if (e.fn.field === "trunc") return { kind: "app", fn: "TruncReal", args: [x] };
        return {
          kind: "app", fn: "FloorReal",
          args: [{ kind: "binop", op: "+", left: x, right: { kind: "num", value: 0.5 } }],
        };
      }
      // Method call: receiver.method(args) → methodCall node
      if (e.fn.kind === "field") {
        if (e.builtinId === "array.splice") {
          throw new Error("Array.splice() is only supported as a statement or direct let/assignment/return");
        }
        const recv = lowerExpr(e.fn.obj, binds);
        let method = e.fn.field;
        const spec = e.builtinId !== undefined ? builtinSpec(e.builtinId) : null;
        // Lambda-taking array builtins (registry `hof`, comparator excluded —
        // mirrors the historical HOF_METHODS set).
        const isHOF = spec?.hof !== undefined && spec.hof.shape !== "comparator";
        const recvObjTy = e.fn.obj.ty;
        const recvIsIntArray = recvObjTy.kind === "array" && recvObjTy.elem.kind === "int" && !isPureNatArray(e.fn.obj);
        const args = e.args.map((a, i) => {
          const lowered = lowerExpr(a, binds);
          // Lean: a pure fn passed to a HOF by name resolves to the monadic
          // method; redirect to its pure `Pure.` mirror.
          if (_opts.backend === "lean" && isHOF &&
              lowered.kind === "var" && _pureDefNames.has(lowered.name)) {
            return { kind: "var" as const, name: `Pure.${lowered.name}` };
          }
          // Array index args must be nat in Lean: `with`'s index (0), includes/indexOf `from` (1)
          // — registry `intArgPositions`.
          const isArrIdxArg = spec?.intArgPositions !== undefined && spec.intArgPositions.includes(i);
          if (isArrIdxArg && !isNat(a.ty)) return { kind: "toNat" as const, expr: lowered };
          // Array append/prepend element args (`push`, `unshift`) on an `Array Int` receiver
          // need explicit `(e : Int)` when the element elaborates as Lean `Nat` (avoiding
          // `HAppend (Array Nat) (Array Int)` on `unshift` without touching `Array Nat` receivers).
          if (_opts.backend === "lean" && recvIsIntArray &&
              (method === "push" || method === "unshift") && isLeanNatTerm(a)) {
            return asLeanInt(lowered);
          }
          return lowered;
        });
        // arr.concat(...args): each array arg is spread, each value arg appended.
        if (method === "concat" && e.fn.obj.ty.kind === "array") {
          let acc = recv;
          for (let k = 0; k < args.length; k++) {
            let elemArg = args[k];
            if (_opts.backend === "lean" && recvIsIntArray &&
                e.args[k].ty.kind !== "array" && isLeanNatTerm(e.args[k])) {
              elemArg = asLeanInt(elemArg);
            }
            const piece: Expr = e.args[k].ty.kind === "array" ? elemArg : { kind: "arrayLiteral", elems: [elemArg] };
            acc = { kind: "binop", op: "arrayConcat", left: acc, right: piece };
          }
          return acc;
        }
        // Spec-context map get always uses direct lookup (`m[k]`, SPEC.md) even
        // when the map's value type is itself optional or nullish; in executable
        // code, non-optional/non-nullish result types (e.g. `m.get(k)!`) also
        // select direct access.
        if (method === "get" && e.fn.obj.ty.kind === "map" &&
            (_inSpec || (e.ty.kind !== "optional" && e.ty.kind !== "nullish"))) {
          method = "getDirect";
        }
        // map.set(k, v): if v is an Optional-wrapped map get, unwrap to getDirect
        // (the desugared spread { ...m, [k]: m2[k] } becomes m.set(k, m2.get(k)),
        // but the value should be direct access, not Optional) — only when the
        // target map's value type is itself non-optional/non-nullish.
        if (method === "set" && e.fn.obj.ty.kind === "map" && args.length === 2 &&
            e.fn.obj.ty.value.kind !== "optional" && e.fn.obj.ty.value.kind !== "nullish") {
          const val = args[1];
          if (val.kind === "methodCall" && val.method === "get" && val.objTy.kind === "map") {
            args[1] = { ...val, method: "getDirect" };
          }
        }
        // Check if any lambda arg has monadic body
        const needsMonadic = _opts.monadic && args.some(a => a.kind === "lambda" && isMonadicBody(a.body));
        const indexed = spec?.hof ? lowerIndexedCallback(recv, e.fn.obj.ty, method, args,
          spec.hof.shape, needsMonadic, _callbackCounter++) : null;
        const isFnField = !!e.fnField;
        const result: Expr = indexed ?? {
          kind: "methodCall", obj: recv, objTy: e.fn.obj.ty, method, args, monadic: needsMonadic,
          ...(isFnField ? { fnField: true as const } : {}),
        };
        // Monadic HOF call is itself monadic — lift via binds like a method call
        if (_opts.monadic && needsMonadic && binds) {
          const name = freshName(`_t${_liftCounter++}`);
          binds.push({ kind: "let-bind", name, value: result });
          return { kind: "var", name };
        }
        return result;
      }
      if (e.fn.kind !== "var")
        throw new Error(`Unsupported call expression: ${e.fn.kind}`);
      // Synthetic Nullish<T> constructors and widening/narrowing helpers (#304).
      if (e.intrinsic && e.fn.name === "NullishValue" && e.args.length === 1) {
        return { kind: "constructor", name: "nullishValue", type: "Nullish", args: [lowerExpr(e.args[0], binds)] };
      }
      if (e.intrinsic && (e.fn.name === "__optUndefToNullish" || e.fn.name === "__optNullToNullish") && e.args.length === 1) {
        return optionToNullishMatch(lowerExpr(e.args[0], binds), e.fn.name === "__optNullToNullish" ? "null" : "undefined");
      }
      if (e.intrinsic && e.fn.name === "__nullishToOption" && e.args.length === 1) {
        return nullishToOptionMatch(lowerExpr(e.args[0], binds));
      }
      let prefix = e.callKind === "spec-pure" && _opts.backend === "lean" ? "Pure." : "";
      if (_inWhileCond && _opts.backend === "lean" && e.topLevelFn && _leanWhilePureMirrors.has(e.fn.name)) {
        prefix = "Pure.";
      }
      const paramTys = e.paramTys ?? (e.fn.ty.kind === "fn" ? e.fn.ty.params : undefined);
      const callArgs = e.args.map((a, i) => lowerCallArg(a, paramTys?.[i], binds));
      // Zero-parameter closures are emitted as `fun () => ...` in Lean (`Unit → T`),
      // so calling one must supply `()`. Top-level 0-arg defs/methods do not carry
      // a `fn` variable type and stay bare names.
      if (_opts.backend === "lean" && callArgs.length === 0 && e.fn.ty.kind === "fn" && e.fn.ty.params.length === 0) {
        callArgs.push({ kind: "var", name: "()" });
      }
      return { kind: "app", fn: prefix + e.fn.name, args: callArgs,
        ...(e.ctorOf ? { ctorOf: e.ctorOf } : {}),
        ...(e.intrinsic ? { intrinsic: true as const } : {}) };
    }

    case "record": {
      const lowerTypedField = (rawVal: TExpr, declaredTy: Ty | undefined): Expr => {
        const fieldValue = declaredTy && rawVal.ty.kind === "unknown"
          ? ({ ...rawVal, ty: declaredTy } as TExpr)
          : rawVal;
        let value = lowerExpr(fieldValue, binds);
        if (declaredTy?.kind === "optional") {
          const isUndef = rawVal.kind === "var" && (rawVal.name === "undefined" || rawVal.name === "null");
          if (rawVal.ty.kind !== "optional" && !isUndef) {
            value = { kind: "app", fn: "Some", args: [value], intrinsic: true };
          }
        } else if (declaredTy?.kind === "nullish") {
          value = wrapNullishBranch(value, rawVal);
        }
        return value;
      };
      const buildVariantCtor = (
        variantName: string,
        tyName: string,
        baseName: string,
        variant: VariantInfo,
        resolveArg: (vf: { name: string; type?: Ty }) => Expr,
      ): Expr => {
        // Bare-constructor shortcut only when the variant truly has no fields —
        // a variant with only optional fields still needs its argument list.
        if (variant.fields.length === 0) {
          return { kind: "constructor", name: variantName, type: tyName, args: [] };
        }
        // Constructor with args: match variant field order. Emit a bare `app`
        // (Dafny renders `variantName(args)`) tagged with `ctorOf` so Lean
        // qualifies it as `BaseType.variantName args` (using the base name).
        return { kind: "app", fn: variantName, args: variant.fields.map(resolveArg), ctorOf: baseName };
      };

      // Discriminated union: { kind: 'NoOp' } → constructor NoOp
      if (e.ty.kind === "user" && !e.spread) {
        const tyName = e.ty.name;
        // Match base type name (strip generic args: "Result<Model, Err>" → "Result")
        const baseName = tyBaseName(tyName);
        const decl = declOfKind(_typeDecls, baseName, "discriminated-union", "string-union");
        if (decl && decl.discriminant) {
          const discField = e.fields.find(f => f.name === decl.discriminant);
          if (discField && (discField.value.kind === "str" || discField.value.kind === "bool")) {
            const variantName = String(discField.value.value);
            const variant = decl.variants?.find(v => v.name === variantName);
            if (variant) {
              const nonDiscFields = e.fields.filter(f => f.name !== decl.discriminant);
              return buildVariantCtor(variantName, tyName, baseName, variant, vf => {
                const ef = nonDiscFields.find(f => f.name === vf.name);
                if (ef) return lowerExpr(ef.value, binds);
                if (vf.type?.kind === "nullish") {
                  return { kind: "constructor" as const, name: "nullishUndefined", type: "Nullish", args: [] };
                }
                return { kind: "var" as const, name: "undefined" };
              });
            }
          }
        }
      }
      // For spread records, propagate declared field types and wrap optionals
      if (e.spread) {
        const spreadTy = e.spread.ty.kind === "optional" ? e.spread.ty.inner : e.spread.ty;
        const structName = spreadTy.kind === "user" ? spreadTy.name : undefined;
        const baseName = structName ? tyBaseName(structName) : undefined;
        const structDecl = baseName ? declOfKind(_typeDecls, baseName, "record") : undefined;
        // Also check discriminated-union variants for field types
        const unionDecl = baseName ? declOfKind(_typeDecls, baseName, "discriminated-union") : undefined;
        // Tag-overriding spread on a discriminated union (`{ ...sh, kind: "b", ... }`):
        // once a spread explicitly overrides the discriminant, ordinary field update
        // is the wrong operation (it can silently write a colliding renamed payload
        // destructor such as `value_a` and preserve the old constructor). Either
        // construct the target variant faithfully or reject with a diagnostic.
        if (unionDecl?.discriminant) {
          const discField = e.fields.find(f => f.name === unionDecl.discriminant);
          if (discField) {
            if (discField.value.kind !== "str" && discField.value.kind !== "bool") {
              throw new Error(
                `spread on '${unionDecl.name}' must set '${unionDecl.discriminant}' to a literal tag`,
              );
            }
            const variantName = String(discField.value.value);
            const targetVariant = unionDecl.variants?.find(v => v.name === variantName);
            if (!targetVariant) {
              throw new Error(
                `unknown '${unionDecl.name}' variant '${variantName}' in spread`,
              );
            }
            const sourceVariant = e.spreadOfVariant
              ? unionDecl.variants?.find(v => v.name === e.spreadOfVariant)
              : undefined;
            const possibleSources = sourceVariant ? [sourceVariant] : (unionDecl.variants ?? []);
            const spreadExpr = lowerExpr(e.spread, binds);
            const overriddenByName = new Map<string, Expr>();
            for (const f of e.fields) {
              if (f.name === unionDecl.discriminant) continue;
              const declaredTy = targetVariant.fields.find(vf => vf.name === f.name)?.type;
              overriddenByName.set(f.name, lowerTypedField(f.value, declaredTy));
            }
            return buildVariantCtor(variantName, structName!, baseName!, targetVariant, vf => {
              const explicit = overriddenByName.get(vf.name);
              if (explicit !== undefined) return explicit;
              for (const sv of possibleSources) {
                const sf = sv.fields.find(f => f.name === vf.name);
                if (!sf?.type || !vf.type || !tyEqual(sf.type, vf.type)) {
                  throw new Error(
                    `cannot change '${unionDecl.name}' from '${sv.name}' to '${variantName}' via spread: pass '${vf.name}' explicitly`,
                  );
                }
              }
              return {
                kind: "field" as const,
                obj: spreadExpr,
                field: vf.name,
                fromUnion: baseName,
                ctor: sourceVariant?.name,
              };
            });
          }
        }
        const pinnedVariant = unionDecl && e.ofVariant
          ? unionDecl.variants?.find(v => v.name === e.ofVariant)
          : undefined;
        // Un-narrowed union spread where an overridden field has differing types
        // across variants (e.g. `a.value: number` vs `b.value: number | undefined`):
        // expand to a per-variant `match` so each constructor receives the right
        // coercion (`5` vs `Some(5)`) and destructor in both Dafny and Lean.
        if (unionDecl?.variants && !pinnedVariant) {
          const hasMixedField = e.fields.some(f => {
            const tys = unionDecl.variants!
              .map(v => v.fields.find(vf => vf.name === f.name)?.type)
              .filter((t): t is Ty => t !== undefined);
            return tys.length > 1 && tys.some(t => !tyEqual(t, tys[0]!));
          });
          if (hasMixedField) {
            const spreadExpr = lowerExpr(e.spread, binds);
            const baseFieldExprs = new Map(e.fields.map(f => [f.name, lowerExpr(f.value, binds)]));
            const rawFieldByName = new Map(e.fields.map(f => [f.name, f.value]));
            const arms = unionDecl.variants.map(v => {
              const binders: string[] = [];
              const fieldExprs = new Map<string, Expr>();
              v.fields.forEach((vf, idx) => {
                const rawVal = rawFieldByName.get(vf.name);
                if (rawVal !== undefined) {
                  binders.push("_");
                  let val = baseFieldExprs.get(vf.name)!;
                  if (vf.type?.kind === "optional") {
                    const isUndef = rawVal.kind === "var" && (rawVal.name === "undefined" || rawVal.name === "null");
                    if (rawVal.ty.kind !== "optional" && !isUndef) {
                      val = { kind: "app", fn: "Some", args: [val], intrinsic: true };
                    }
                  } else if (vf.type?.kind === "nullish") {
                    val = wrapNullishBranch(val, rawVal);
                  }
                  fieldExprs.set(vf.name, val);
                } else {
                  const bv = freshName(`_sp${idx}`);
                  binders.push(bv);
                  fieldExprs.set(vf.name, { kind: "var", name: bv });
                }
              });
              const body = buildVariantCtor(v.name, structName!, baseName!, v, vf => fieldExprs.get(vf.name)!);
              return { pattern: { kind: "ctor" as const, ctor: v.name, binders }, body };
            });
            return { kind: "match", scrutinee: spreadExpr, arms };
          }
        }
        const loweredFields = e.fields.map(f => {
          const fieldDecl = structDecl?.fields?.find(sf => sf.name === f.name);
          let declaredTy: Ty | undefined;
          if (fieldDecl) {
            declaredTy = fieldDecl.type;
          } else if (pinnedVariant) {
            declaredTy = pinnedVariant.fields.find(vf => vf.name === f.name)?.type;
          } else if (unionDecl?.variants) {
            for (const v of unionDecl.variants) {
              const vf = v.fields.find(vf => vf.name === f.name);
              if (vf) { declaredTy = vf.type; break; }
            }
          }
          return { name: f.name, value: lowerTypedField(f.value, declaredTy) };
        });
        return {
          kind: "record",
          spread: lowerExpr(e.spread, binds),
          fields: loweredFields,
          ...(unionDecl && baseName ? { ctor: e.ofVariant, ctorOf: baseName } : {}),
        };
      }
      // Empty record with map type → empty map
      if (e.fields.length === 0 && !e.spread && e.ty.kind === "map") {
        return { kind: "emptyMap" };
      }
      // Non-empty record literal with map type — emit as a flat Dafny map
      // literal `map[k1 := v1, k2 := v2, ...]`. (A chain of `m["k" := v]`
      // works for a handful of entries but Dafny's type resolver stack-
      // overflows on hundreds; the flat form is fine at any size.)
      if (e.fields.length > 0 && !e.spread && e.ty.kind === "map") {
        return {
          kind: "mapLiteral",
          entries: e.fields.map(f => ({
            key: { kind: "str" as const, value: f.name },
            value: lowerExpr(f.value, binds),
          })),
        };
      }
      // Carry the resolved record type so the emitter can pick the right
      // constructor when two datatypes share a field-name set (Event vs
      // SparseEvent) — structural matching alone would take the first-declared.
      const recName = e.ty.kind === "user" ? tyBaseName(e.ty.name) : undefined;
      const ctor = recName && declOfKind(_typeDecls, recName, "record") ? recName : undefined;
      return { kind: "record", spread: null, ctor, fields: e.fields.map(f => ({ name: f.name, value: lowerExpr(f.value, binds) })) };
    }

    case "arrayLiteral":
      if (e.ty.kind === "map" && e.elems.length === 0) return { kind: "emptyMap" };
      if (e.ty.kind === "set" && e.elems.length === 0) return { kind: "emptySet" };
      // Set with initial elements: new Set([a, b]) → {a, b}
      if (e.ty.kind === "set") return { kind: "app", fn: "SetLiteral", args: e.elems.map(el => lowerExpr(el, binds)) };
      if (e.ty.kind === "tuple") return { kind: "tupleLiteral", elems: e.elems.map(el => lowerExpr(el, binds)) };
      // Only coerce Nat elements inside a mixed `Array<int>` literal (e.g. `[-1, xs.length]`);
      // keep all-Nat literals (`[xs.length, ys.length]`, `[n]`) as native `Array Nat`.
      const coerceMixedNat = _opts.backend === "lean" && e.ty.kind === "array" && e.ty.elem.kind === "int" &&
        !isAllLeanNatArrayLiteral(e);
      return { kind: "arrayLiteral", elems: e.elems.map(el => {
        const lowered = lowerExpr(el, binds);
        if (coerceMixedNat && isLeanNatTerm(el)) {
          return asLeanInt(lowered);
        }
        return lowered;
      }) };

    case "lambda": {
      if (e.params.some(p => p.rest || p.defaultValue)) {
        throw new Error("lambda rest/default bindings require a known callback argument list");
      }
      // Pass the module typeDecls (not []), so type lookups inside the lambda
      // body — e.g. a `switch`'s variant fields — resolve. A bare `[]` left a
      // discriminated-union switch in a lambda with binderless patterns.
      const prevInWhileCond = _inWhileCond;
      _inWhileCond = false;
      let body: Stmt[];
      try {
        body = transformStmts(e.body, _typeDecls);
      } finally {
        _inWhileCond = prevInWhileCond;
      }
      // Flatten an if/let/return-shaped multi-statement body into a single
      // `return <expr>` so both backends' single-return-lambda fast path emits
      // it (Dafny lambdas are expression-only; Lean prefers the expression form
      // over a `do` block). Bodies with shapes we can't reduce (loops, bare
      // side effects) are left as-is.
      const flat = flattenLambdaBody(body);
      return {
        kind: "lambda",
        params: e.params.map(p => ({ name: p.name, type: p.ty })),
        body: flat === null ? body : [{ kind: "return", value: flat }],
      };
    }

    case "forall":
      return { kind: "forall", var: e.var, type: e.varTy, body: transformExpr(e.body) };

    case "exists":
      return { kind: "exists", var: e.var, type: e.varTy, body: transformExpr(e.body) };

    case "conditional": {
      // JS truthiness coercion (string/array/int → ... > 0).  Matches SPEC §3.1
      // negation forms (`!s` → `s == ""`).  Optional conds are already
      // rewritten to someMatch by narrow.ts.
      const cond = lowerExpr(asCondition(e.cond), binds);
      const yes = lowerArm(e.then, binds);
      const no = lowerArm(e.else, binds);
      yes.expr = wrapBranch(yes.expr, e.then, e.ty);
      no.expr = wrapBranch(no.expr, e.else, e.ty);
      return lowerIf(cond, yes, no, e.ty, binds);
    }

    case "optChain":
    case "nullish":
      throw new Error(`${e.kind} reached transform — narrow should have rewritten it: ${JSON.stringify(e).slice(0, 400)}`);

    case "havoc":
      // Dafny's * only works in var/assign positions — lift to own declaration
      if (binds) {
        const name = freshName(`_t${_liftCounter++}`);
        binds.push({ kind: "let", name, type: e.ty, mutable: false, value: { kind: "havoc", type: e.ty } });
        return { kind: "var", name };
      }
      return { kind: "havoc", type: e.ty };

    case "checkedUnwrap":
      return { kind: "checkedUnwrap", expr: lowerExpr(e.expr, binds) };

    case "seqDistinct":
      return { kind: "seqDistinct", expr: lowerExpr(e.expr, binds) };

    case "nullishSentinel": {
      const ctor = e.sentinel === "null" ? "nullishNull" : "nullishUndefined";
      const ctorExpr: Expr = { kind: "constructor", name: ctor, type: "Nullish", args: [] };
      const bindsBefore = binds?.length ?? 0;
      const lowered = lowerExpr(e.expr, binds);
      if (binds && binds.length > bindsBefore && lowered.kind === "var") {
        return ctorExpr;
      }
      return { kind: "let", name: freshName(`_nullish${_liftCounter++}`), value: lowered, body: ctorExpr };
    }

    case "someMatch": {
      const scrutinee = lowerExpr(e.scrutinee, binds);
      const path = e.preBound ? null : asTAccessPath(e.scrutinee);
      // Path scrutinees need substitution; complex scrutinees already use
      // the binder. Keep lifted calls in the arm that introduces that binder.
      const replaced = path
        ? replacePathInTExpr(e.someBody, path, e.binder, e.binderTy)
        : e.someBody;
      const some = lowerArm(replaced, binds);
      const none = lowerArm(e.noneBody, binds);
      some.expr = wrapBranch(some.expr, e.someBody, e.ty);
      none.expr = wrapBranch(none.expr, e.noneBody, e.ty);
      const nullish = isNullishStorageTy(e.scrutinee.ty);
      if (binds && (some.binds.length || none.binds.length)) {
        const ref = bindScrutinee(scrutinee, e.scrutinee.ty, binds);
        return liftBranch(e.ty, binds, finish => ({
          kind: "match", scrutinee: ref,
          arms: [
            { pattern: pCtor(nullish ? "nullishValue" : "some", e.binder), body: finish(some) },
            { pattern: nullish ? pWild() : pCtor("none"), body: finish(none) },
          ],
        }));
      }
      const match = nullish ? nullishMatch : optionMatch;
      return match(scrutinee, e.binder, some.expr, none.expr);
    }

    case "tagMatch": {
      // Expression-form tagMatch — emitted by `ruleImplArrayIsArray` for spec
      // implications like `Array.isArray(x) ==> B` and by
      // `ruleConditionalArrayIsArray` for ternary narrowing. Substitutes
      // scrutinee field accesses and (for synth array-unions) scrutinee
      // path occurrences inside each arm with the variant's payload binder.
      // Path scrutinees (e.g. `m.content`) get a synthesized hint derived
      // from the last field/var name so the binder reads naturally.
      const scrutinee = lowerExpr(e.scrutinee, binds);
      const decl = declOf(_typeDecls, e.typeName);
      const isSynthArrayUnion = decl?.discriminant === "__isArray__";
      const varName = e.scrutinee.kind === "var" ? e.scrutinee.name : undefined;
      const pathHint = varName ?? scrutineeHint(e.scrutinee);
      const lowered = e.cases.map(c => lowerExpr(c.body, binds));
      const loweredFallthrough = e.fallthrough ? lowerExpr(e.fallthrough, binds) : null;
      // The arms may already read a binder minted for an enclosing narrowing
      // with the same hint (`u` and `m.u` both give `_u_arr`). Prime this
      // match's binders past those names so the arm does not capture them.
      const read = new Set<string>();
      for (const b of [...lowered, ...(loweredFallthrough ? [loweredFallthrough] : [])])
        anyExpr(b, x => { if (x.kind === "var") read.add(x.name); return false; });
      const taken = (n: string) => read.has(n);
      const arms: MatchArm[] = e.cases.map((c, i) => {
        const variant = decl?.variants?.find(v => v.name === c.variant);
        const fields = variant?.fields ?? [];
        let body = lowered[i];
        if (varName && fields.length > 0) {
          body = replaceFieldAccess(body, varName, fields, c.variant, tyBaseName(e.typeName), taken);
          if (isSynthArrayUnion && fields.length === 1) {
            body = replaceVarInExpr(body, varName, matchBinder(fields[0].name, varName, taken));
          }
        } else if (!varName && isSynthArrayUnion && fields.length === 1) {
          // Path scrutinee (e.g. `m.content`): replace both projected
          // `m.content.arr` (inserted by checked-reads) and bare `m.content`
          // with the binder var ref.
          const binderName = matchBinder(fields[0].name, pathHint, taken);
          const projectedField: Expr = { kind: "field", obj: scrutinee, field: fields[0].name };
          body = replaceExprInExpr(body, projectedField, { kind: "var", name: binderName });
          body = replaceExprInExpr(body, scrutinee, { kind: "var", name: binderName });
        }
        return {
          pattern: buildMatchPattern(c.variant, fields, pathHint, taken),
          body: wrapBranch(body, c.body, e.ty),
        };
      });
      if (e.fallthrough && loweredFallthrough) {
        arms.push({ pattern: pWild(), body: wrapBranch(loweredFallthrough, e.fallthrough, e.ty) });
      }
      return { kind: "match", scrutinee: varName !== undefined ? varE(varName) : scrutinee, arms };
    }
  }
}

function flattenImpl(e: TExpr): { premises: TExpr[]; conclusion: TExpr } {
  if (e.kind === "binop" && e.op === "==>") {
    const lhs = splitConj(e.left);
    const rest = flattenImpl(e.right);
    return { premises: [...lhs, ...rest.premises], conclusion: rest.conclusion };
  }
  return { premises: [], conclusion: e };
}

function splitConj(e: TExpr): TExpr[] {
  if (e.kind === "binop" && e.op === "&&") return [...splitConj(e.left), ...splitConj(e.right)];
  return [e];
}

// ── Ensures-to-match for discriminated unions ────────────────
// Lives in transform (for method ensures) rather than narrow because Lean lacks
// Dafny's `.variant?`/`.field` destructors on multi-constructor inductives, while
// Dafny's pure-function lemmas keep the cleaner `.variant? ==>` form.

function ensuresToMatch(e: TExpr, typeDecls: TypeDeclInfo[]): Expr | null {
  if (e.kind !== "binop" || e.op !== "==>") return null;
  if (e.left.kind !== "binop" || e.left.op !== "===") return null;
  if (e.left.left.kind !== "field" || !e.left.left.isDiscriminant || e.left.right.kind !== "str") return null;

  const obj = e.left.left.obj;
  if (obj.kind !== "var" || obj.ty.kind !== "user") return null;
  const typeName = obj.ty.name;
  const decl = declOfKind(typeDecls, typeName, "discriminated-union");
  if (!decl) return null;

  const variantName = e.left.right.value;
  const variant = decl.variants?.find(v => v.name === variantName);
  if (!variant) return null;

  const fields = variant.fields;
  const pattern = buildMatchPattern(variantName, fields, obj.name);

  let rhs = transformExpr(e.right);
  rhs = replaceFieldAccess(rhs, obj.name, fields);

  return { kind: "match", scrutinee: varE(obj.name), arms: [{ pattern, body: rhs }, { pattern: pWild(), body: { kind: "bool", value: true } }] };
}

/** Substitution into a nested `match` that is capture-avoiding. An arm whose
 *  pattern rebinds `oldName` keeps its body. An arm that binds one of the
 *  `introduced` names, while its body still reads `oldName`, has that binder
 *  renamed to a fresh name first. Without the rename, the substituted
 *  reference would resolve to the inner binder instead of the outer one. */
function substIntoMatch(x: Expr & { kind: "match" }, oldName: string, introduced: string[],
                        sub: (e: Expr) => Expr): Expr {
  return { ...x, scrutinee: sub(x.scrutinee), arms: x.arms.map(a => {
    if (patternBinders(a.pattern).includes(oldName)) return a;
    const readsOld = anyExpr(a.body, y => y.kind === "var" && y.name === oldName);
    if (!readsOld || a.pattern.kind !== "ctor") return { ...a, body: sub(a.body) };
    const binders = [...a.pattern.binders];
    let body = a.body;
    for (let i = 0; i < binders.length; i++) {
      const b = binders[i];
      if (!introduced.includes(b)) continue;
      const fresh = freshNameWhere(b, n => isUserName(n) || introduced.includes(n) || binders.includes(n) ||
        anyExpr(body, y => y.kind === "var" && y.name === n));
      binders[i] = fresh;
      body = renameFreeVar(body, b, fresh);
    }
    const pattern: MatchPattern = { ...a.pattern, binders };
    return { ...a, pattern, body: sub(body) };
  }) };
}

function replaceFieldAccess(e: Expr, varName: string, fields: { name: string; tsType: string }[], ctorName?: string, ctorOf?: string,
                            taken?: (name: string) => boolean): Expr {
  const introduced = fields.map(f => matchBinder(f.name, varName, taken));
  const fn = (x: Expr): Expr | null => {
    if (x.kind === "lambda") return mapLambdaBody(x, varName, fn);
    if ((x.kind === "forall" || x.kind === "exists") && x.var === varName) return x;
    if (x.kind === "match") {
      return substIntoMatch(x, varName, introduced, y => replaceFieldAccess(y, varName, fields, ctorName, ctorOf, taken));
    }
    const objMatches = x.kind === "field" && (
      (x.obj.kind === "var" && x.obj.name === varName) ||
      (x.obj.kind === "checkedUnwrap" && x.obj.expr.kind === "var" && x.obj.expr.name === varName)
    );
    if (objMatches && x.kind === "field") {
      const f = fields.find(f => f.name === x.field);
      if (f) return { kind: "var", name: matchBinder(f.name, varName, taken) };
    }
    // Datatype update of the scrutinee (`{ ...vn, f: v }`): the arm knows the
    // variant, so stamp it — emitters need it for per-constructor destructor
    // names. Recurse manually (returning a node stops mapExpr's own descent).
    if (ctorName && x.kind === "record" && !x.ctor && x.spread &&
        x.spread.kind === "var" && x.spread.name === varName) {
      return { ...x, ctor: ctorName, ctorOf,
        fields: x.fields.map(f => ({ ...f, value: replaceFieldAccess(f.value, varName, fields, ctorName, ctorOf, taken) })) };
    }
    // If this let shadows the matched variable, stop replacing in the body
    if (x.kind === "let" && x.name === varName) return { ...x, value: replaceFieldAccess(x.value, varName, fields, ctorName, ctorOf, taken) };
    return null;
  };
  return mapExpr(e, fn);
}

/** Replace bare `var(oldName)` references → `var(newName)` in lowered IR.
 *  Used inside synth array-union match arms: the user code refers to the
 *  scrutinee by its bare name (`content`), but in the arm body that name
 *  must refer to the variant's sole payload binder (`i_content_arr`). */
function replaceVarInExpr(e: Expr, oldName: string, newName: string): Expr {
  const fn = (x: Expr): Expr | null => {
    if (x.kind === "var" && x.name === oldName) return { kind: "var", name: newName };
    if (x.kind === "match") return substIntoMatch(x, oldName, [newName], y => replaceVarInExpr(y, oldName, newName));
    if (x.kind === "lambda") return mapLambdaBody(x, oldName, fn);
    // If a binding shadows the name, stop substituting inside its body.
    if (x.kind === "let" && x.name === oldName) return { ...x, value: replaceVarInExpr(x.value, oldName, newName) };
    if ((x.kind === "forall" || x.kind === "exists") && x.var === oldName) return x;
    return null;
  };
  return mapExpr(e, fn);
}

/** Structural equality on Expr access-paths (var / field chain). Enough to
 *  match the scrutinee `m.content` against later occurrences in a match arm. */
function exprPathEqual(a: Expr, b: Expr): boolean {
  if (a.kind !== b.kind) return false;
  if (a.kind === "var" && b.kind === "var") return a.name === b.name;
  if (a.kind === "field" && b.kind === "field") return a.field === b.field && exprPathEqual(a.obj, b.obj);
  return false;
}

/** Extract the root variable name of an access-path Expr (e.g. `m.u` → `m`). */
function exprPathRoot(e: Expr): string | null {
  let cur = e;
  while (cur.kind === "field") cur = cur.obj;
  return cur.kind === "var" ? cur.name : null;
}

/** Substitute every occurrence of `target` (an access-path Expr) with `repl`
 *  inside `e`. Mirror of `replaceVarInExpr` but keyed on a sub-path rather
 *  than a bare name — needed when the narrowing scrutinee is `m.content`
 *  (field access) rather than a bare `content` (var). */
function replaceExprInExpr(e: Expr, target: Expr, repl: Expr): Expr {
  const root = exprPathRoot(target);
  const introduced = repl.kind === "var" ? [repl.name] : [];
  const fn = (x: Expr): Expr | null => {
    if (exprPathEqual(x, target)) return repl;
    if (root) {
      if (x.kind === "match") return substIntoMatch(x, root, introduced, y => replaceExprInExpr(y, target, repl));
      if (x.kind === "lambda") return mapLambdaBody(x, root, fn);
      if (x.kind === "let" && x.name === root) return { ...x, value: replaceExprInExpr(x.value, target, repl) };
      if ((x.kind === "forall" || x.kind === "exists") && x.var === root) return x;
    }
    return null;
  };
  return mapExpr(e, fn);
}

/** Extract a short reader-friendly hint for a TExpr access-path: the last
 *  field name in a field chain, or the var name. Used to derive a stable
 *  binder prefix when the scrutinee isn't a bare var. */
function scrutineeHint(e: TExpr): string {
  if (e.kind === "var") return e.name;
  if (e.kind === "field") return e.field;
  return "x";
}

// ── Transform statements ─────────────────────────────────────

// `if (X) continue; rest` → `if (!X) { rest }` at the top of a loop body.
// Dafny's lowered while-loops have the index increment at the bottom, so a
// `continue` would skip it and loop forever; rewriting to if/else lets the
// loop fall through normally. The operand is already-lowered IR, where
// negation is spelled `¬` (lowerExpr rewrites `!`).
function negateExpr(e: Expr): Expr {
  if (e.kind === "unop" && e.op === "¬") return e.expr;
  return { kind: "unop", op: "¬", expr: e };
}

/** Lower an array `.pop()` or `.shift()` call on any writable Place receiver
 *  into `{ method, result, writeStmts }`:
 *  - `result` reads the removed element from the original receiver,
 *  - `writeStmts` writes the shortened array
 *    back through the original receiver Place + enclosing `someMatch` frames.
 *  A consumed nonoptional result reads an element directly, already requiring
 *  nonemptiness. Optional or discarded results still need an empty-array guard.
 *  Value callers evaluate `result` before `writeStmts` and only assign to the
 *  destination afterward so `t = t.children.shift()!` mutates the original `t`. */
function lowerArrayPopOrShift(e: TExpr, usage: "value" | "discard"): { method: "pop" | "shift"; result: Expr; writeStmts: Stmt[] } | null {
  if (e.kind !== "call" || e.fn.kind !== "field" || e.fn.obj.ty.kind !== "array") return null;
  const method = e.fn.field;
  if (method !== "pop" && method !== "shift") return null;
  const obj = e.fn.obj;
  const arrExpr = lowerExpr(obj, null);
  const arrLen: Expr = { kind: "field", obj: arrExpr, field: "size", intrinsic: true };
  const isNonEmpty: Expr = { kind: "binop", op: ">", left: arrLen, right: { kind: "num", value: 0 } };
  const index: Expr = method === "pop"
    ? { kind: "binop", op: "-", left: arrLen, right: { kind: "num", value: 1 } }
    : { kind: "num", value: 0 };
  const elemValue: Expr = { kind: "index", arr: arrExpr, idx: index };
  const isOptResult = e.ty.kind === "optional" || e.ty.kind === "nullish";
  const result: Expr = isOptResult
    ? { kind: "if", cond: isNonEmpty, then: { kind: "app", fn: "Some", args: [elemValue], intrinsic: true }, else: { kind: "var", name: "undefined" } }
    : elemValue;
  const truncated: Expr = { kind: "methodCall", obj: arrExpr, objTy: obj.ty, method: "slice",
    args: method === "pop" ? [{ kind: "num", value: 0 }, index] : [{ kind: "num", value: 1 }], monadic: false };
  const needsEmptyGuard = usage === "discard" || isOptResult;
  const nextArr: Expr = needsEmptyGuard
    ? { kind: "if", cond: isNonEmpty, then: truncated, else: arrExpr }
    : truncated;
  const write = buildPlaceWrite(obj, nextArr);
  if (!write) unsupportedInPlaceMutation(obj, method);
  return {
    method,
    result,
    writeStmts: [
      { kind: "assign", target: write.target, value: write.value },
      ...emitWriteBacksForTarget(write.target, _writeBackFrames),
    ],
  };
}

/** Lower `recv.splice(start[, deleteCount[, ...items]])` on a Place receiver
 *  into `{ binds, result, writeStmts }` (mirroring `lowerArrayPopOrShift`):
 *  - `result` computes the removed elements slice from the original receiver,
 *  - `writeStmts` writes the spliced array back through the receiver Place +
 *    enclosing narrowing frames. */
function lowerArraySplice(e: TExpr): { binds: Stmt[]; result: Expr; writeStmts: Stmt[] } | null {
  if (e.kind !== "call" || e.fn.kind !== "field" || e.fn.obj.ty.kind !== "array" || e.fn.field !== "splice") return null;
  const obj = e.fn.obj;
  const arrExpr = lowerExpr(obj, null);
  const binds: Stmt[] = [];
  const loweredArgs: Expr[] = [];
  for (const a of e.args) {
    const lifted = liftMethodCalls(a);
    binds.push(...lifted.binds);
    loweredArgs.push(lifted.expr);
  }
  const nextArr: Expr = { kind: "methodCall", obj: arrExpr, objTy: obj.ty, method: "splice", args: loweredArgs, monadic: false };
  const result: Expr = { kind: "methodCall", obj: arrExpr, objTy: obj.ty, method: "spliceRemoved", args: loweredArgs.slice(0, 2), monadic: false };
  const write = buildPlaceWrite(obj, nextArr);
  if (!write) unsupportedInPlaceMutation(obj, "splice");
  return {
    binds,
    result,
    writeStmts: [
      { kind: "assign", target: write.target, value: write.value },
      ...emitWriteBacksForTarget(write.target, _writeBackFrames),
    ],
  };
}
/**
 * Velvet (Lean backend) rejects `return` inside a loop. For a loop containing
 * early `return`s, hoist a mutable `Option T` result variable `_loopRet := none`:
 * each in-loop `return e` becomes `_loopRet := some e; break`. After the loop,
 * match on `_loopRet` so an early return returns its saved value, while a normal
 * exit (or regular `break`) runs the remaining statements with the post-loop
 * state rather than a stale pre-loop snapshot. Using `Option T` avoids needing
 * an `Inhabited T` default value whenever fallthrough statements follow the loop.
 * Dafny is untouched — it keeps the native early returns.
 */
function stmtsContainReturn(stmts: Stmt[]): boolean {
  for (const s of stmts) {
    if (s.kind === "return") return true;
    if (s.kind === "if" && (stmtsContainReturn(s.then) || stmtsContainReturn(s.else))) return true;
    if (s.kind === "match" && s.arms.some(a => stmtsContainReturn(a.body))) return true;
    // Don't descend into a nested while — its returns would target that loop.
  }
  return false;
}

function replaceReturnsWithBreak(stmts: Stmt[], retVar: string): Stmt[] {
  return stmts.flatMap((s): Stmt[] => {
    if (s.kind === "return") {
      return [
        { kind: "assign", target: retVar, value: { kind: "app", fn: "Some", args: [s.value], intrinsic: true } },
        { kind: "break" },
      ];
    }
    if (s.kind === "if") {
      return [{ ...s, then: replaceReturnsWithBreak(s.then, retVar), else: replaceReturnsWithBreak(s.else, retVar) }];
    }
    if (s.kind === "match") {
      return [{ ...s, arms: s.arms.map(a => ({ ...a, body: replaceReturnsWithBreak(a.body, retVar) })) }];
    }
    return [s];
  });
}

// Fallback value only when a non-void return-in-loop has no statements after
// the loop (e.g. `while (true) { ... return e; }`) so the unreachable `none`
// branch still type-checks. Readable literals for primitives; everything else
// gets a typed `default : T`.
function defaultExprForTy(ty: Ty): Expr {
  switch (ty.kind) {
    case "bool": return { kind: "bool", value: false };
    case "string": return { kind: "str", value: "" };
    case "nat": case "int": case "real": return { kind: "num", value: 0 };
    default: return { kind: "default", type: ty };
  }
}

function eliminateReturnInLoops(
  stmts: Stmt[],
  retTy: Ty,
  ensuresExprs: Expr[],
  counter = { n: 0 },
): Stmt[] {
  const out: Stmt[] = [];
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    if (s.kind === "while" && stmtsContainReturn(s.body)) {
      const suffix = counter.n === 0 ? "" : String(counter.n);
      counter.n += 1;
      const retVar = freshName(`_loopRet${suffix}`);
      const retVal = freshName(`_loopRet${suffix}_val`);
      const retRef: Expr = { kind: "var", name: retVar };
      const retIsSome: Expr = { kind: "field", obj: retRef, field: "isSome", intrinsic: true };
      const retUnwrap: Expr = { kind: "checkedUnwrap", expr: retRef };
      const resultInvariants: Expr[] = ensuresExprs.map(e => ({
        kind: "implies",
        premises: [retIsSome],
        conclusion: replaceVar(e, "\\result", retUnwrap),
      }));
      out.push({
        kind: "let",
        name: retVar,
        type: { kind: "optional", inner: retTy },
        mutable: true,
        value: { kind: "app", fn: "None", args: [], intrinsic: true },
      });
      // Guard each postcondition invariant with `_loopRet.isSome → P[_loopRet.get / \result]`:
      // it holds vacuously while `_loopRet = none`, and Velvet checks `P[e / \result]`
      // at each `_loopRet := some e; break`.
      out.push({
        ...s,
        invariants: [...s.invariants, ...resultInvariants],
        body: replaceReturnsWithBreak(s.body, retVar),
      });
      const rest = stmts.slice(i + 1);
      const noneBody: Stmt[] = rest.length > 0
        ? eliminateReturnInLoops(rest, retTy, ensuresExprs, counter)
        : retTy.kind === "void"
          ? []
          : [{ kind: "return", value: defaultExprForTy(retTy) }];
      out.push({
        kind: "match",
        scrutinee: retRef,
        arms: [
          { pattern: pCtor("some", retVal), body: [{ kind: "return", value: { kind: "var", name: retVal } }] },
          { pattern: pCtor("none"), body: noneBody },
        ],
      });
      break;
    } else {
      out.push(s);
    }
  }
  return out;
}

/** True if `name` is referenced as a variable anywhere in `stmts`. Conservative:
 *  counts every occurrence and ignores shadowing — a spurious hit only costs an
 *  unused `let`, whereas a miss would leave a binder unbound. */
function stmtsUseVar(stmts: Stmt[], name: string): boolean {
  return anyExprInStmts(stmts, e => e.kind === "var" && e.name === name);
}

/**
 * Velvet (Lean backend) cannot synthesize a `WPGen` for a monadic statement
 * `match` on a user inductive in a method body (loom's matcher-WPGen drops a
 * `sorry`). loom *can* handle method-body `if`s (cf. examples/arrayEquals), so
 * lower such matches to discriminator `if`-chains: `match x with | .C f.. => B`
 * becomes `if x.C? then (let f := x.f-destructor; B) else …`. Constructor field
 * binders become `let`s bound to the (already-supported) union destructor. Option
 * matches and other non-user matches are left alone (loom handles those). Dafny
 * is untouched — it keeps the native match.
 */
function matchToIfChains(stmts: Stmt[]): Stmt[] {
  return stmts.flatMap((s): Stmt[] => {
    if (s.kind !== "match") return [mapStmtChildren(s, e => e, matchToIfChains, false)];

    const arms = s.arms.map(a => ({ ...a, body: matchToIfChains(a.body) }));
    // Literal-value matches are not user-inductive matches and need no
    // discriminator rewrite. In particular, don't let a later ctor arm make us
    // accidentally drop an earlier literal arm from a malformed mixed match.
    if (arms.some(a => a.pattern.kind === "literal")) return [{ ...s, arms }];
    const ctorArms = arms.filter(a => a.pattern.kind === "ctor");
    // Only user-union matches carry `unionType` (from `emitMatchStmt` / `emitSwitchStmt`);
    // leave `Option` matches and other non-union matches alone even if a user union
    // happens to define `"some"` / `"none"` variants.
    const decl = s.unionType ? declOf(_typeDecls, tyBaseName(s.unionType)) : undefined;
    if (!decl) return [{ ...s, arms }];

    const scrutExpr: Expr = s.scrutinee;
    const defaultArm = arms.find(a => a.pattern.kind === "wild");
    const coveredCtors = new Set(ctorArms.map(a => patternCtor(a.pattern)).filter((c): c is string => !!c));
    const exhaustiveWithoutDefault = !defaultArm && coversAllVariants(decl, coveredCtors);
    let elseBranch: Stmt[] = defaultArm ? defaultArm.body : [];
    let scrutineeRead = false;
    for (let k = ctorArms.length - 1; k >= 0; k--) {
      const armBody = ctorArms[k].body;
      // Only skip an empty arm when there is no fallback branch to fall into;
      // otherwise skipping it would execute `elseBranch` instead of doing nothing.
      if (armBody.length === 0 && elseBranch.length === 0) continue;
      const ctor = patternCtor(ctorArms[k].pattern) ?? "";
      const binders = patternBinders(ctorArms[k].pattern);
      const variant = decl.variants?.find(v => v.name === ctor);
      // Discriminator condition; lean-emit lowers discriminated-union probes to
      // a match-bool and keeps `=` for DecidableEq string-unions.
      const cond: Expr = {
        kind: "binop",
        op: "=",
        left: scrutExpr,
        right: { kind: "constructor", name: ctor, type: decl.name, args: [] },
      };
      // Bind only the constructor-field binders the body actually uses, pinning the
      // owning ctor so the destructor doesn't guess (variants share field names).
      const lets: Stmt[] = [];
      binders.forEach((b, i) => {
        const f = variant?.fields[i];
        if (b !== "_" && f && stmtsUseVar(armBody, b)) lets.push({
          kind: "let", name: b, type: f.type ?? { kind: "unknown" }, mutable: false,
          value: { kind: "field", obj: scrutExpr, field: f.name, fromUnion: decl.name, ctor },
        });
      });
      // An exhaustive source match has no fallthrough. Use its final arm as
      // the unconditional else branch; emitting `else pure ()` would force a
      // Unit result even when every arm returns the method's result type.
      if (exhaustiveWithoutDefault && k === ctorArms.length - 1) {
        if (lets.length > 0) scrutineeRead = true;
        elseBranch = [...lets, ...armBody];
        continue;
      }
      scrutineeRead = true;
      elseBranch = [{ kind: "if", cond, then: [...lets, ...armBody], else: elseBranch }];
    }
    // If no emitted condition or field binder reads the scrutinee (e.g. all arms
    // were empty or omitted), keep its proof obligations (such as the checked
    // unwrap in `switch (v!.kind)`).
    if (scrutExpr.kind !== "var" && !scrutineeRead) {
      return [{ kind: "let", name: "_", type: { kind: "unknown" }, mutable: false, value: scrutExpr }, ...elseBranch];
    }
    return elseBranch;
  });
}

/** True if `stmts` contain a `break` not nested inside another while. */
function stmtsContainBreak(stmts: Stmt[]): boolean {
  for (const s of stmts) {
    if (s.kind === "break") return true;
    if (s.kind === "if" && (stmtsContainBreak(s.then) || stmtsContainBreak(s.else))) return true;
    if (s.kind === "match" && s.arms.some(a => stmtsContainBreak(a.body))) return true;
  }
  return false;
}

/**
 * loom's default loop-exit fact is `¬guard`, which does not hold for a loop that
 * `break`s (a break exits with the guard still true). Such loops need an explicit
 * `//@ done_with` in the TS source (`//@ done_with true` when the loop invariant
 * alone carries the exit facts). Rather than silently supplying one, reject —
 * the exit fact is part of the spec and belongs beside the invariants.
 * Lean-only; Dafny derives loop-exit facts from the break sites themselves.
 */
function requireDoneWithForBreaks(stmts: Stmt[], fnName: string): void {
  const walk = (s: Stmt): void => {
    if (s.kind === "forin") return;
    if (s.kind === "while" && !s.doneWith && stmtsContainBreak(s.body)) {
      throw new Error(
        `${fnName}: loop with break needs //@ done_with on the Lean backend ` +
        `(an early return in a loop also lowers to a break). ` +
        `Use //@ done_with true when the loop invariants carry the exit facts.`);
    }
    forEachStmtChild(s, undefined, walk, false);
  };
  stmts.forEach(walk);
}

/** The forin emission places the index increment at the loop-body end, so a
 *  surviving `continue` would skip it. Insert the increment immediately
 *  before every same-scope continue (nested loops own their continues),
 *  mirroring the C-style-for desugar's discipline. */
function insertIncrementBeforeContinue(stmts: Stmt[], idxName: string): Stmt[] {
  const incr: Stmt = { kind: "assign", target: idxName,
    value: { kind: "binop", op: "+", left: { kind: "var", name: idxName }, right: { kind: "num", value: 1 } } };
  const walk = (ss: Stmt[]): Stmt[] => {
    const out: Stmt[] = [];
    for (const s of ss) {
      if (s.kind === "continue") { out.push(incr, s); continue; }
      if (s.kind === "if") { out.push({ ...s, then: walk(s.then), else: walk(s.else) }); continue; }
      if (s.kind === "match") { out.push({ ...s, arms: s.arms.map(a => ({ ...a, body: walk(a.body) })) }); continue; }
      out.push(s);
    }
    return out;
  };
  return walk(stmts);
}

function eliminateTopLevelContinue(stmts: Stmt[]): Stmt[] {
  const out: Stmt[] = [];
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    // `if (X) {...A, continue}; rest` (empty else, trailing continue in then)
    // — if A is empty, rewrite to `if (!X) { rest }`; otherwise rewrite to
    // `if (X) { ...A } else { rest }`. Either form lets the loop fall through
    // naturally past the bottom of the body.
    if (s.kind === "if" && s.else.length === 0 &&
        s.then.length >= 1 && s.then[s.then.length - 1].kind === "continue") {
      const rest = eliminateTopLevelContinue(stmts.slice(i + 1));
      const thenWithoutContinue = s.then.slice(0, -1);
      if (thenWithoutContinue.length === 0) {
        out.push({ kind: "if", cond: negateExpr(s.cond), then: rest, else: [] });
      } else {
        out.push({ kind: "if", cond: s.cond, then: thenWithoutContinue, else: rest });
      }
      return out;
    }
    // narrow.ts's ruleEarlyReturnConsume rewrites `if (!x) continue; rest`
    // (when x is Optional) to a someMatch which transform.ts then emits as a
    // `match`. A trailing `continue` inside a match arm is a no-op when the
    // match is the last statement in the loop body — drop it.
    if (s.kind === "match" && i === stmts.length - 1) {
      const arms = s.arms.map(arm => {
        const b = arm.body;
        if (b.length > 0 && b[b.length - 1].kind === "continue") {
          return { ...arm, body: b.slice(0, -1) };
        }
        return arm;
      });
      out.push({ ...s, arms });
      continue;
    }
    out.push(s);
  }
  return out;
}

function transformStmts(stmts: TStmt[], typeDecls: TypeDeclInfo[]): Stmt[] {
  const result: Stmt[] = [];
  let i = 0;
  while (i < stmts.length) {
    const s = stmts[i];
    // Transform for-of → for-in over range
    if (s.kind === "forof") {
      const headName = s.names[0];
      const headTy = s.nameTypes[0] ?? { kind: "unknown" as const };
      const iterExpr = transformExpr(s.iterable);

      // All for-of shapes lower to the same range loop `for idx in 0..seq.size`;
      // they differ only in (a) which indexable `seq` is iterated and (b) the
      // per-iteration `let`s that bind the loop names. The counter name was
      // minted by resolve, where specs naming it are resolved; the suffix
      // numbers this loop's helper names. Each shape fills in `seq` + `perIter`.
      const count = _forofCounters.get(headName) ?? 0;
      _forofCounters.set(headName, count + 1);
      const suffix = count === 0 ? "" : `${count + 1}`;
      const idxName = s.idx;
      const idxVar: Expr = { kind: "var", name: idxName };

      let seq: Expr;
      let perIter: Stmt[];

      if (s.iterable.ty.kind === "map") {
        // for (const k of map) / for (const [k, v] of map): materialize the keys
        // as a seq and index into it; a value name looks up via getDirect.
        const keyTy = s.nameTypes[0] ?? s.iterable.ty.key ?? { kind: "unknown" as const };
        const keysSeqName = freshName(`_${headName}_keys${suffix}`);
        result.push({ kind: "let", name: keysSeqName, type: { kind: "array", elem: keyTy }, mutable: false,
          value: { kind: "app", fn: "SetToSeq", args: [{ kind: "field", obj: iterExpr, field: "keys", intrinsic: true }], intrinsic: true } });
        seq = { kind: "var", name: keysSeqName };
        const letKey: Stmt = { kind: "let", name: headName, type: keyTy, mutable: false, value: { kind: "index", arr: seq, idx: idxVar } };
        if (s.names.length >= 2) {
          const valueTy = s.nameTypes[1] ?? { kind: "unknown" as const };
          const letVal: Stmt = { kind: "let", name: s.names[1], type: valueTy, mutable: false,
            value: { kind: "methodCall", obj: iterExpr, objTy: s.iterable.ty, method: "getDirect", args: [{ kind: "var", name: headName }], monadic: false } };
          perIter = [letKey, letVal];
        } else {
          perIter = [letKey];
        }
      } else if (s.names.length >= 2 && s.iterable.ty.kind === "array" && s.iterable.ty.elem.kind === "tuple") {
        // for (const [a, b] of tupleArr): bind the element once, then destructure
        // it into each name via a tuple projection.
        const tupleTy = s.iterable.ty.elem;
        seq = iterExpr;
        const elemName = freshName(`_${headName}_elem${suffix}`);
        const letElem: Stmt = { kind: "let", name: elemName, type: tupleTy, mutable: false, value: { kind: "index", arr: seq, idx: idxVar } };
        perIter = [letElem, ...s.names.map((n, k): Stmt => ({
          kind: "let", name: n, type: tupleTy.elems[k] ?? { kind: "unknown" }, mutable: false,
          value: { kind: "tupleProj", obj: { kind: "var", name: elemName }, index: k, arity: tupleTy.elems.length },
        }))];
      } else {
        // Single element by index. Sets aren't indexable, so materialize first.
        if (s.iterable.ty.kind === "set") {
          const seqName = freshName(`_${headName}_seq${suffix}`);
          const elemTy: Ty = headTy.kind !== "unknown" ? headTy : { kind: "string" };
          result.push({ kind: "let", name: seqName, type: { kind: "array", elem: elemTy }, mutable: false,
            value: { kind: "app", fn: "SetToSeq", args: [iterExpr], intrinsic: true } });
          seq = { kind: "var", name: seqName };
        } else {
          seq = iterExpr;
        }
        perIter = [{ kind: "let", name: headName, type: headTy, mutable: false, value: { kind: "index", arr: seq, idx: idxVar } }];
      }

      const arrSize: Expr = { kind: "field", obj: seq, field: "size", intrinsic: true };
      // Auto-add bound invariant: idx ≤ bound (always true for range loops)
      const boundInv: Expr = { kind: "binop", op: "≤", left: idxVar, right: arrSize };
      const bodyStmts = insertIncrementBeforeContinue(
        eliminateTopLevelContinue(transformStmts(s.body, typeDecls)), idxName);
      result.push({
        kind: "forin", idx: idxName, bound: arrSize,
        invariants: [boundInv, ...s.invariants.map(transformSpecExpr)],
        body: [...perIter, ...bodyStmts],
      });
      i++;
      continue;
    }
    result.push(...transformStmt(s, typeDecls));
    i++;
  }
  return result;
}

let _liftCounter = 0;
let _callbackCounter = 0;
// Branch results must not renumber the existing lifted-call temporaries.
let _branchCounter = 0;
let _cmpCounter = 0;
// True while lowering proof-only spec clauses (`requires`, `ensures`, `invariants`,
// `decreases`, `doneWith`). Prevents executable-only rewrites like `#349` `let _cmp`
// from firing inside specifications.
let _inSpec = false;

function inSpec<T>(f: () => T): T {
  const prev = _inSpec;
  _inSpec = true;
  try { return f(); } finally { _inSpec = prev; }
}
const transformSpecExpr = (e: TExpr): Expr => inSpec(() => transformExpr(asBoolLogical(e)));

/** Resolve a named type alias in `typeDecls` to its underlying type. */
function resolveAliasInModule(name: string, typeDecls: TypeDeclInfo[] = _typeDecls): Ty | undefined {
  const decl = declOf(typeDecls, name) ?? declOf(typeDecls, tyBaseName(name));
  return decl?.kind === "alias" ? decl.aliasOfTy : undefined;
}

/** True only when `e` is guaranteed to elaborate as a Lean `Nat` term
 *  (non-negative literals, `nat` vars/fields/array elements, `.length`/`.size`/`.toNat`,
 *  and `nat` `+`/`*`/conditionals built from them). Excludes expressions whose
 *  resolver type may be `nat` while Lean elaborates them as `Int` (e.g. `x || 0`
 *  when `x : Int`). */
function isGuaranteedLeanNat(e: TExpr): boolean {
  switch (e.kind) {
    case "num":
      return Number.isInteger(e.value) && e.value >= 0;
    case "var":
      return unwrapAlias(e.ty, resolveAliasInModule).kind === "nat";
    case "field":
      if (e.field === "length" && (e.obj.ty.kind === "array" || e.obj.ty.kind === "string")) return true;
      if (e.field === "size" && (e.obj.ty.kind === "map" || e.obj.ty.kind === "set")) return true;
      if (e.field === "toNat" && isIntegral(unwrapAlias(e.obj.ty, resolveAliasInModule))) return true;
      return unwrapAlias(e.ty, resolveAliasInModule).kind === "nat";
    case "index":
      return isArray(e.obj.ty) && unwrapAlias(e.ty, resolveAliasInModule).kind === "nat";
    case "binop":
      return (e.op === "+" || e.op === "*") &&
        unwrapAlias(e.ty, resolveAliasInModule).kind === "nat" &&
        isGuaranteedLeanNat(e.left) && isGuaranteedLeanNat(e.right);
    case "conditional":
      return unwrapAlias(e.ty, resolveAliasInModule).kind === "nat" &&
        isGuaranteedLeanNat(e.then) && isGuaranteedLeanNat(e.else);
    default:
      return false;
  }
}

/** Try to lower a spec expression directly as a Lean `Nat` when its value is
 *  extensionally identical to `Int.toNat (transformSpecExpr(e))`:
 *  - any expression guaranteed to elaborate as Lean `Nat`,
 *  - `a - b` where `a` lowers directly to `Nat` and `b` is guaranteed Lean `Nat`
 *    (`Int.toNat (a - b) = Int.toNat a - b` in `Nat`),
 *  - `c ? t : f` where both branches lower directly to `Nat`.
 *  Returns `null` when a signed `Int` value can affect the result or when the
 *  emitted Lean type is uncertain (e.g. `(x || 0) - i`, `(a - b) + 1`, `a - (b - c)`). */
function tryLowerAsNat(e: TExpr): Expr | null {
  if (isGuaranteedLeanNat(e)) {
    return transformSpecExpr(e);
  }
  if (e.kind === "binop" && e.op === "-" && isGuaranteedLeanNat(e.right)) {
    const left = tryLowerAsNat(e.left);
    if (left) return { kind: "binop", op: "-", left, right: transformSpecExpr(e.right) };
  }
  if (e.kind === "conditional") {
    const t = tryLowerAsNat(e.then);
    const f = tryLowerAsNat(e.else);
    if (t && f) return { kind: "if", cond: transformSpecExpr(asCondition(e.cond)), then: t, else: f };
  }
  return null;
}

/** Lower a loop `decreasing` or pure recursive `termination_by` measure.
 *  Lean requires a well-founded `Nat` measure. When `tryLowerAsNat` succeeds,
 *  emit the equivalent `Nat` term directly for readability and simpler VCs.
 *  Otherwise, integral measures (including uncertain-type `nat` expressions like
 *  `x || 0` and `Math.floor(xs.length)`) convert via prefix `Int.toNat (...)`,
 *  which supplies an expected `Int` type so both `Int` and `Nat` terms coerce
 *  cleanly instead of failing elaboration. */
function transformDecreasesExpr(e: TExpr): Expr {
  if (_opts.backend === "lean") {
    const natExpr = tryLowerAsNat(e);
    if (natExpr) return natExpr;
    const lowered = inSpec(() => transformExpr(e));
    if (isIntegral(unwrapAlias(e.ty, resolveAliasInModule))) {
      return { kind: "app", fn: "_root_.Int.toNat", args: [lowered], intrinsic: true };
    }
    return lowered;
  }
  return inSpec(() => transformExpr(e));
}
// Active narrowing write-back frames (`someMatch` unwraps & union variant arms).
let _writeBackFrames: WriteBackFrame[] = [];
// Declared types of in-scope variables and narrowing binders (for optional-field wrap checks).
let _varTypes: Map<string, Ty> = new Map();
// Type parameters in scope for the currently lowered function/method/extern (#435).
let _typeParams: ReadonlySet<string> = new Set();
const typeParamSet = (tps: readonly string[]): ReadonlySet<string> =>
  new Set(tps.map(tp => tp.replace(/\(.*\)$/, "")));

/** Look up the declared field type and union-owner tags reached by walking
 *  `fields` from `rootTy`. */
function lookupFieldPathInfo(
  rootTy: Ty | undefined,
  fields: string[],
  typeDecls: TypeDeclInfo[],
  ownerVariants?: (string | undefined)[],
): { fieldTy: Ty | null; unionsByDepth: ({ ctor?: string; ctorOf: string } | undefined)[] } {
  let cur: Ty | undefined = rootTy;
  const unionsByDepth: ({ ctor?: string; ctorOf: string } | undefined)[] = [];
  for (let i = 0; i < fields.length; i++) {
    const field = fields[i]!;
    if (!cur) return { fieldTy: null, unionsByDepth };
    if (cur.kind === "optional" || cur.kind === "nullish") cur = cur.inner;
    if (cur.kind !== "user") return { fieldTy: null, unionsByDepth };
    const decl = declOfTy(typeDecls, cur);
    if (!decl) return { fieldTy: null, unionsByDepth };
    if (decl.kind === "record" && decl.fields) {
      unionsByDepth.push(undefined);
      const f = decl.fields.find(fi => fi.name === field);
      if (!f?.type) return { fieldTy: null, unionsByDepth };
      cur = f.type;
    } else if (decl.kind === "discriminated-union" && decl.variants) {
      const ov = ownerVariants?.[i];
      unionsByDepth.push({ ctor: ov, ctorOf: decl.name });
      const variant = (ov ? decl.variants.find(v => v.name === ov) : undefined)
        ?? decl.variants.find(v => v.fields.some(fi => fi.name === field));
      const f = variant?.fields.find(fi => fi.name === field);
      if (!f?.type) return { fieldTy: null, unionsByDepth };
      cur = f.type;
    } else {
      return { fieldTy: null, unionsByDepth };
    }
  }
  return { fieldTy: cur ?? null, unionsByDepth };
}

/** True if `e` contains any subexpression that can carry a backend precondition
 *  (calls, indexing, checked unwraps, division/modulo). Used to ensure optional
 *  comparisons evaluate `valSide` unconditionally instead of skipping it in a
 *  `None` match arm (#349), while leaving pure literal/variable comparisons
 *  untouched (zero churn on `pi-lemmascript` and existing `examples/`). */
const TOTAL_PURE_BUILTINS = new Set([
  "set.has", "map.has", "array.includes", "array.at", "string.includes",
  "string.startsWith", "string.endsWith", "string.indexOf", "string.lastIndexOf",
  "string.trim", "string.toLowerCase", "string.toUpperCase", "string.at",
]);

function hasPreconditionExpr(e: TExpr): boolean {
  if (e.kind === "optChain" || e.kind === "lambda" || e.kind === "forall" || e.kind === "exists") return false;
  if (e.kind === "index" || e.kind === "checkedUnwrap" ||
      (e.kind === "binop" && (e.op === "/" || e.op === "%")) ||
      (e.kind === "call" && !(e.builtinId && TOTAL_PURE_BUILTINS.has(e.builtinId)))) {
    return true;
  }
  let hit = false;
  forEachTExprChild(e, c => { if (!hit && hasPreconditionExpr(c)) hit = true; });
  return hit;
}

function liftMethodCalls(e: TExpr): LoweredExpr {
  const binds: Stmt[] = [];
  return { binds, expr: lowerExpr(e, binds) };
}

// ── Transform statements ─────────────────────────────────────

function transformStmt(s: TStmt, typeDecls: TypeDeclInfo[]): Stmt[] {
  switch (s.kind) {
    case "let": {
      _varTypes.set(s.name, s.ty);
      // Whole-init havoc: emit directly, no lifting
      if (s.init.kind === "havoc") {
        return [{ kind: "let", name: s.name, type: s.ty, mutable: s.mutable, value: { kind: "havoc", type: s.init.ty } }];
      }
      // let x = recv.shift() / recv.pop(): bind removed element from original receiver,
      // then write shortened array back through the receiver Place.
      const init = s.init.kind === "call" ? s.init : undefined;
      const popOrShiftLet = lowerArrayPopOrShift(s.init, "value");
      if (popOrShiftLet) {
        return [
          { kind: "let", name: s.name, type: s.ty, mutable: s.mutable, value: popOrShiftLet.result },
          ...popOrShiftLet.writeStmts,
        ];
      }
      const spliceLet = lowerArraySplice(s.init);
      if (spliceLet) {
        return [
          ...spliceLet.binds,
          { kind: "let", name: s.name, type: s.ty, mutable: s.mutable, value: spliceLet.result },
          ...spliceLet.writeStmts,
        ];
      }
      // new Map(arr.map(n => [n.field, n])) → let m = map[]; for (n of arr) m[n.field] := n
      if (init && init.fn.kind === "var" && init.fn.name === "__mapFromArray" &&
          init.args.length === 1 && init.args[0].kind === "call" &&
          init.args[0].fn.kind === "field" && init.args[0].fn.field === "map" &&
          init.args[0].args.length === 1 && init.args[0].args[0].kind === "lambda") {
        const arrExpr = init.args[0].fn.obj;
        const lam = init.args[0].args[0];
        const param = lam.params[0]?.name ?? "_";
        const lamBody = Array.isArray(lam.body) ? lam.body : [{ kind: "return" as const, value: lam.body }];
        const retStmt = lamBody.find(b => b.kind === "return") as { kind: "return"; value: TExpr } | undefined;
        if (retStmt && retStmt.value.kind === "arrayLiteral" && retStmt.value.elems.length === 2) {
          const keyExpr = retStmt.value.elems[0];
          const valExpr = retStmt.value.elems[1];
          const arrIR = transformExpr(arrExpr);
          const arrTy = arrExpr.ty;
          const elemTy = arrTy.kind === "array" ? arrTy.elem : { kind: "unknown" as const };
          const idxName = freshName(`_${param}_idx`);
          const idx: Expr = { kind: "var", name: idxName };
          const arrSize: Expr = { kind: "field", obj: arrIR, field: "size", intrinsic: true };
          const keyIR = transformExpr(keyExpr);
          const valIR = transformExpr(valExpr);
          const mapSet: Expr = { kind: "methodCall", obj: { kind: "var", name: s.name }, objTy: s.ty, method: "set", args: [keyIR, valIR], monadic: false };
          // Auto-invariant: all processed elements' keys are in the map. The
          // quantifier wraps user expressions, so its binder must be fresh.
          const kiName = freshName("ki");
          const kVar: Expr = { kind: "var", name: kiName };
          const mapHasKey: Expr = {
            kind: "implies",
            premises: [
              { kind: "binop", op: "≥", left: kVar, right: { kind: "num", value: 0 } },
              { kind: "binop", op: "<", left: kVar, right: idx },
            ],
            conclusion: { kind: "methodCall", obj: { kind: "var", name: s.name }, objTy: s.ty, method: "has", args: [keyIR.kind === "field" ? { ...keyIR, obj: { kind: "index", arr: arrIR, idx: kVar } } : keyIR], monadic: false },
          };
          const autoInv: Expr = { kind: "forall", var: kiName, type: { kind: "int" }, body: mapHasKey };
          const stmts: Stmt[] = [
            { kind: "let", name: s.name, type: s.ty, mutable: true, value: { kind: "emptyMap" } },
            { kind: "forin", idx: idxName, bound: arrSize,
              invariants: [{ kind: "binop", op: "≤", left: idx, right: arrSize }, autoInv],
              body: [
                { kind: "let", name: param, type: elemTy, mutable: false, value: { kind: "index", arr: arrIR, idx } },
                { kind: "assign", target: s.name, value: mapSet },
              ] },
          ];
          return stmts;
        }
      }
      const { binds, expr } = liftMethodCalls(s.init);
      return [...binds, { kind: "let", name: s.name, type: s.ty, mutable: s.mutable, value: expr }];
    }

    case "assign": {
      // target = recv.shift() / recv.pop(): save the removed element first,
      // write the shortened array back through the original receiver, and only
      // then assign the saved result to `s.target` (so `t = t.children.shift()!`
      // mutates the original `t`, not the shifted child).
      const popOrShiftAssign = lowerArrayPopOrShift(s.value, "value");
      if (popOrShiftAssign) {
        const tmp = freshName(`_${popOrShiftAssign.method}${_liftCounter++}`);
        const assignTmp: TStmt = { ...s, value: { kind: "var", name: tmp, ty: s.value.ty } };
        return [
          { kind: "let", name: tmp, type: s.value.ty, mutable: false, value: popOrShiftAssign.result },
          ...popOrShiftAssign.writeStmts,
          ...transformStmt(assignTmp, typeDecls),
        ];
      }
      const spliceAssign = lowerArraySplice(s.value);
      if (spliceAssign) {
        const tmp = freshName(`_splice${_liftCounter++}`);
        const assignTmp: TStmt = { ...s, value: { kind: "var", name: tmp, ty: s.value.ty } };
        return [
          ...spliceAssign.binds,
          { kind: "let", name: tmp, type: s.value.ty, mutable: false, value: spliceAssign.result },
          ...spliceAssign.writeStmts,
          ...transformStmt(assignTmp, typeDecls),
        ];
      }
      // Non-`this.` dotted field assignment on a record, union variant, or narrowed
      // optional/nullish record (e.g. `b.count = 5`, `u.v = 99`, `u.items[0] = 10`, `u.box.count = 42`):
      // lower through active `unwrap` & `variant` frames with cascading write-back.
      if (s.target.includes(".") && !s.target.startsWith("this.")) {
        const parts = s.target.split(".");
        const rootVar = parts[0]!;
        const fields = parts.slice(1);
        const { binds, expr } = liftMethodCalls(s.value);
        const isUndefRhs = s.value.kind === "var" && (s.value.name === "undefined" || s.value.name === "null");
        const isOptRhs = s.value.ty.kind === "optional" || isUndefRhs;
        const resolved = resolveWriteTargetThroughFrames(rootVar, fields, _writeBackFrames);
        if (resolved.leafUnwrapFrame) {
          const frame = resolved.leafUnwrapFrame;
          if (!isOptRhs) {
            return [
              ...binds,
              { kind: "assign", target: frame.binder, value: expr },
              ...emitWriteBacksForTarget(frame.binder, _writeBackFrames),
            ];
          }
          // Assigning `undefined`/`null` or an `Option<T>` value to a narrowed optional field:
          // write directly to the enclosing record field without double-wrapping in `Some`.
          const optExpr: Expr = isUndefRhs
            ? { kind: "constructor", name: "none", type: "Option", args: [] }
            : expr;
          if (frame.fields.length > 0) {
            return [
              ...binds,
              { kind: "assign", target: frame.rootVar, value: buildNestedFieldExpr({ kind: "var", name: frame.rootVar }, frame.fields, optExpr) },
              ...emitWriteBacksForTarget(frame.rootVar, _writeBackFrames),
            ];
          }
          return [
            ...binds,
            { kind: "assign", target: frame.rootVar, value: optExpr },
            ...emitWriteBacksForTarget(frame.rootVar, _writeBackFrames),
          ];
        }
        if (resolved.remainingFields.length > 0) {
          const rootTy = _varTypes.get(resolved.currentRoot);
          const skippedDepth = fields.length - resolved.remainingFields.length;
          const remOwnerVariants = s.ownerVariants?.slice(skippedDepth);
          const { fieldTy, unionsByDepth } = lookupFieldPathInfo(rootTy, resolved.remainingFields, typeDecls, remOwnerVariants);
          const rhsExpr = fieldTy?.kind === "nullish"
            ? wrapNullishBranch(expr, s.value)
            : fieldTy?.kind === "optional"
              ? wrapOptionalBranch(expr, s.value)
              : expr;
          const rootExpr: Expr = { kind: "var", name: resolved.currentRoot };
          const isOptRoot = rootTy?.kind === "nullish" || rootTy?.kind === "optional";
          const baseExpr: Expr = isOptRoot ? { kind: "checkedUnwrap", expr: rootExpr } : rootExpr;
          const hasAnyUnion = unionsByDepth.some(u => u !== undefined);
          const updated = buildNestedFieldExpr(baseExpr, resolved.remainingFields, rhsExpr, hasAnyUnion ? unionsByDepth : undefined);
          return [
            ...binds,
            { kind: "assign", target: resolved.currentRoot, value: isOptRoot ? wrapCheckedUnwrapValue(updated, rootTy) : updated },
            ...emitWriteBacksForTarget(resolved.currentRoot, _writeBackFrames),
          ];
        }
      }
      // Assignment to a narrowed optional variable (e.g., `arr[0] = v` desugared to
      // `arr = arr.with(0, v)` or `a = 10` coerced to `Some(10)` by resolve):
      // update the match binder and write back `arr := Option.Some(binder)` so
      // storage and binder stay in sync (#342).
      const activeUnwrap = !s.target.includes(".")
        ? findActiveUnwrapFrame(s.target, [], _writeBackFrames)
        : null;
      if (activeUnwrap) {
        if (s.value.kind === "call" && s.value.intrinsic && s.value.fn.kind === "var" &&
            s.value.fn.name === "Some" && s.value.args.length === 1) {
          const { binds, expr } = liftMethodCalls(s.value.args[0]!);
          return [
            ...binds,
            { kind: "assign", target: activeUnwrap.binder, value: expr },
            ...emitWriteBacksForTarget(activeUnwrap.binder, _writeBackFrames),
          ];
        }
        if (s.value.ty.kind !== "optional" &&
            !(s.value.kind === "var" && s.value.name === "undefined")) {
          const { binds, expr } = liftMethodCalls(s.value);
          return [
            ...binds,
            { kind: "assign", target: activeUnwrap.binder, value: expr },
            ...emitWriteBacksForTarget(activeUnwrap.binder, _writeBackFrames),
          ];
        }
      }
      // Reuse ordinary call/builtin lowering (`liftMethodCalls`), then fold a
      // trailing top-level lifted call directly into `target ← call` so we
      // preserve builtin dispatch (e.g. `Math.max(...xs)` → `LemmaScript.maxOfArray`)
      // and checked `Nat` call-argument assertions without a redundant temporary.
      const { binds, expr } = liftMethodCalls(s.value);
      const last = binds[binds.length - 1];
      if (s.value.kind === "call" && last?.kind === "let-bind" &&
          expr.kind === "var" && expr.name === last.name) {
        if (last.name === `_t${_liftCounter - 1}`) _liftCounter--;
        return [
          ...binds.slice(0, -1),
          { kind: "bind", target: s.target, value: last.value },
          ...emitWriteBacksForTarget(s.target, _writeBackFrames),
        ];
      }
      return [...binds, { kind: "assign", target: s.target, value: expr }, ...emitWriteBacksForTarget(s.target, _writeBackFrames)];
    }

    case "return": {
      const spliceRet = lowerArraySplice(s.value);
      if (spliceRet) {
        const tmp = freshName(`_splice${_liftCounter++}`);
        return [
          ...spliceRet.binds,
          { kind: "let", name: tmp, type: s.value.ty, mutable: false, value: spliceRet.result },
          ...spliceRet.writeStmts,
          { kind: "return", value: { kind: "var", name: tmp } },
        ];
      }
      const { binds, expr } = liftMethodCalls(s.value);
      return [...binds, { kind: "return", value: expr }];
    }
    case "break": return [{ kind: "break" }];
    case "continue": return [{ kind: "continue" }];
    case "expr": {
      // Mutating collection call: m.set(k, v) → m := m.set(k, v) (same for set
      // .add/.delete and array .push/.unshift/.sort). The receiver may be a bare
      // var or a field path rooted at a var, with Place write-back through any
      // enclosing narrowing frames (`someMatch` unwrap or union variant arm).
      // Non-Place receivers (e.g. `getArr().push(1)`) fail closed instead of
      // silently discarding the updated collection.
      const popOrShiftExpr = lowerArrayPopOrShift(s.expr, "discard");
      if (popOrShiftExpr) return popOrShiftExpr.writeStmts;
      const spliceExpr = lowerArraySplice(s.expr);
      if (spliceExpr) return [...spliceExpr.binds, ...spliceExpr.writeStmts];
      if (s.expr.kind === "call" && s.expr.fn.kind === "field") {
        const recv = s.expr.fn.obj;
        const f = s.expr.fn.field;
        if (isMutatingCollectionMethod(recv.ty, f)) {
          if (recv.kind === "var") {
            const { binds, expr } = liftMethodCalls(s.expr);
            return [
              ...binds,
              { kind: "assign", target: recv.name, value: expr },
              ...emitWriteBacksForTarget(recv.name, _writeBackFrames),
            ];
          }
          if (recv.kind === "field") {
            const { binds, expr } = liftMethodCalls(s.expr);
            const upd = buildNestedFieldUpdate(recv, expr);
            if (upd) {
              return [
                ...binds,
                { kind: "assign", target: upd.root, value: upd.value },
                ...emitWriteBacksForTarget(upd.root, _writeBackFrames),
              ];
            }
          }
          if (recv.kind === "checkedUnwrap") {
            const { binds, expr } = liftMethodCalls(s.expr);
            const wrapped: Expr = wrapCheckedUnwrapValue(expr, recv.expr.ty);
            if (recv.expr.kind === "var") {
              return [
                ...binds,
                { kind: "assign", target: recv.expr.name, value: wrapped },
                ...emitWriteBacksForTarget(recv.expr.name, _writeBackFrames),
              ];
            }
            if (recv.expr.kind === "field") {
              const upd = buildNestedFieldUpdate(recv.expr, wrapped);
              if (upd) {
                return [
                  ...binds,
                  { kind: "assign", target: upd.root, value: upd.value },
                  ...emitWriteBacksForTarget(upd.root, _writeBackFrames),
                ];
              }
            }
          }
          unsupportedInPlaceMutation(recv, f);
        }
      }
      // Optional chaining on map.get at statement level: m.get(k)?.push(v)
      // → if k in m { m[k] := m[k] + [v] } (actual mutation, not value-discard).
      // Narrow rewrote this to a someMatch — destructure to find the underlying
      // m.get(k) scrutinee and the .push(v) body call.
      if (s.expr.kind === "someMatch" &&
          s.expr.scrutinee.kind === "call" && s.expr.scrutinee.fn.kind === "field" &&
          s.expr.scrutinee.fn.field === "get" && s.expr.scrutinee.fn.obj.ty.kind === "map" &&
          s.expr.someBody.kind === "call" && s.expr.someBody.fn.kind === "field" &&
          s.expr.someBody.fn.field === "push") {
        const mapExpr = s.expr.scrutinee.fn.obj;
        const mapName = mapExpr.kind === "var" ? mapExpr.name : undefined;
        const keyExpr = lowerExpr(s.expr.scrutinee.args[0], null);
        const pushArg = lowerExpr(s.expr.someBody.args[0], null);
        if (mapName) {
          const mapVar: Expr = { kind: "var", name: mapName };
          const directGet: Expr = { kind: "methodCall", obj: mapVar, objTy: mapExpr.ty, method: "getDirect", args: [keyExpr], monadic: false };
          const pushed: Expr = { kind: "methodCall", obj: directGet, objTy: (mapExpr.ty as any).value, method: "push", args: [pushArg], monadic: false };
          const updated: Expr = { kind: "methodCall", obj: mapVar, objTy: mapExpr.ty, method: "set", args: [keyExpr, pushed], monadic: false };
          const hasCond: Expr = { kind: "methodCall", obj: mapVar, objTy: mapExpr.ty, method: "has", args: [keyExpr], monadic: false };
          return [{
            kind: "if",
            cond: hasCond,
            then: [{ kind: "assign", target: mapName, value: updated }, ...emitWriteBacksForTarget(mapName, _writeBackFrames)],
            else: [],
          }];
        }
      }
      const { binds, expr } = liftMethodCalls(s.expr);
      return [...binds, { kind: "assign", target: "_", value: expr }];
    }

    case "if": {
      // On Lean, lowering `if (A && B) { T } else { E }` with a monadic `B` via
      // `let mut _branch := A; if _branch then _branch := B; if _branch then T`
      // loses the dependent guard `A` inside `T` and `B`, breaking `checkedUnwrap` /
      // `checkedToNat` proofs. Transform arms once and preserve `A` via nested `if`.
      if (_opts.backend === "lean" && s.cond.kind === "binop" && s.cond.op === "&&") {
        const leftArm = liftMethodCalls(asCondition(s.cond.left));
        const rightArm = liftMethodCalls(asCondition(s.cond.right));
        const thenStmts = transformStmts(s.then, typeDecls);
        const elseStmts = transformStmts(s.else, typeDecls);
        if (rightArm.binds.length === 0) {
          return [
            ...leftArm.binds,
            { kind: "if", cond: { kind: "binop", op: "∧", left: leftArm.expr, right: rightArm.expr }, then: thenStmts, else: elseStmts },
          ];
        }
        const needsGuard = (e: Expr) => e.kind === "checkedUnwrap" || e.kind === "checkedToNat";
        if (anyExprInStmts(thenStmts, needsGuard) || anyExprInStmts(rightArm.binds, needsGuard) || anyExpr(rightArm.expr, needsGuard)) {
          const nestedIf: Stmt = {
            kind: "if",
            cond: leftArm.expr,
            then: [...rightArm.binds, { kind: "if", cond: rightArm.expr, then: thenStmts, else: [] }],
            else: [],
          };
          if (elseStmts.length === 0) {
            return [...leftArm.binds, nestedIf];
          }
          // When `thenStmts` exhaustively returns, `elseStmts` is only reachable
          // when `!(A && B)` — emit it directly in tail position without a trailing
          // `if _else` (which would have monadic type `Unit` in a returning method).
          if (stmtsAlwaysReturn(thenStmts)) {
            return [...leftArm.binds, nestedIf, ...elseStmts];
          }
          const elseFlag = freshName(`_else${_branchCounter++}`);
          const setElse: Stmt = { kind: "assign", target: elseFlag, value: { kind: "bool", value: true } };
          return [
            ...leftArm.binds,
            { kind: "let", name: elseFlag, type: { kind: "bool" }, mutable: true, value: { kind: "bool", value: false } },
            {
              kind: "if",
              cond: leftArm.expr,
              then: [
                ...rightArm.binds,
                { kind: "if", cond: rightArm.expr, then: thenStmts, else: [setElse] },
              ],
              else: [setElse],
            },
            { kind: "if", cond: varE(elseFlag), then: elseStmts, else: [] },
          ];
        }
        // No dependent guard needed — reuse the already-lifted arms without re-lifting.
        const condBinds = [...leftArm.binds];
        const tmp = branchTemp(condBinds, { kind: "bool" }, leftArm.expr);
        condBinds.push({ kind: "if", cond: varE(tmp), then: assignArm(tmp, rightArm), else: [] });
        return [...condBinds, { kind: "if", cond: varE(tmp), then: thenStmts, else: elseStmts }];
      }
      // Lift from condition only (Lean rule: don't lift from branches).
      const { binds, expr: cond } = liftMethodCalls(asCondition(s.cond));
      return [...binds, { kind: "if", cond, then: transformStmts(s.then, typeDecls), else: transformStmts(s.else, typeDecls) }];
    }

    case "while": {
      if (_opts.backend === "lean") checkLeanWhileCondCalls(s.cond);
      const prevInWhileCond = _inWhileCond;
      _inWhileCond = true;
      let cond: Expr;
      try {
        cond = transformExpr(asCondition(s.cond));
      } finally {
        _inWhileCond = prevInWhileCond;
      }
      return [{
        kind: "while",
        cond,
        invariants: s.invariants.map(transformSpecExpr),
        decreasing: s.decreases ? transformDecreasesExpr(s.decreases) : null,
        doneWith: s.doneWith ? transformSpecExpr(s.doneWith) : null,
        body: eliminateTopLevelContinue(transformStmts(s.body, typeDecls)),
      }];
    }

    case "throw":
      return [{ kind: "assert", expr: { kind: "bool", value: false } }];

    case "forof":
      throw new Error("forof should be transformed to forin (range loop) in transformStmts");

    case "switch": {
      // A Lean method in the scrutinee must run even if no test survives.
      const binds: Stmt[] = [];
      const match = emitSwitchStmt(s, typeDecls, _opts.backend === "lean" ? binds : null);
      return [...binds, match];
    }

    case "ghostLet":
      return [{ kind: "ghostLet", name: s.name, type: s.ty, value: inSpec(() => transformExpr(s.init)) }];

    case "ghostAssign":
      return [{ kind: "ghostAssign", target: s.target, value: inSpec(() => transformExpr(s.value)) }];

    case "assert":
      return [{ kind: "assert", expr: transformSpecExpr(s.expr), assumed: s.assumed }];

    case "someMatch": {
      const path = asTAccessPath(s.scrutinee);
      if (path) {
        const replaced = replacePathInTStmts(s.someBody, path, s.binder, s.binderTy);
        _varTypes.set(s.binder, s.binderTy);
        _writeBackFrames.push(makeUnwrapFrame(s.binder, path.rootVar, path.fields));
        let someBody: Stmt[];
        try {
          someBody = transformStmts(replaced, typeDecls);
        } finally {
          _writeBackFrames.pop();
        }
        let patternBinder = s.binder;
        if (collectAssignedIrTargets(someBody).has(s.binder)) {
          // Newer Dafny (post-4.11) rejects assigning to match case binders
          // (matching Lean's immutability rule) and forbids re-declaring the
          // same name in the arm scope. Bind the pattern under a fresh name on
          // Dafny and copy it into a mutable local `s.binder` so existing
          // write-backs stay unchanged. Lean keeps its `let mut` shadow.
          if (_opts.backend === "dafny") {
            const base = `${s.binder.replace(/'+$/, "")}_in`;
            patternBinder = freshNameWhere(base, n =>
              isUserName(n) || _varTypes.has(n) || usesNameInStmts(someBody, n) || bindsNameInStmts(someBody, n));
          }
          someBody = [
            { kind: "let", name: s.binder, type: s.binderTy, mutable: true, value: varE(patternBinder) },
            ...someBody,
          ];
        }
        const noneBody = transformStmts(s.noneBody, typeDecls);
        const scrutinee: Expr = path.fields.length === 0 ? varE(path.rootVar) : transformExpr(s.scrutinee);
        return [{
          kind: "match", scrutinee,
          arms: [
            { pattern: pCtor("some", patternBinder), body: someBody },
            { pattern: pCtor("none"), body: noneBody },
          ],
        }];
      }
      throw new Error(`someMatch stmt scrutinee must be a pure access path, got ${s.scrutinee.kind}`);
    }

    case "tagMatch":
      return [emitMatchStmt(s.scrutinee, s.typeName, s.cases, s.fallthrough, typeDecls)];
  }
}

// ── Discriminant if-chain detection ──────────────────────────

interface Chain {
  varName: string;
  typeName: string;
  cases: { variant: string; body: TStmt[] }[];
  fallthrough: TStmt[];
}

/** Build match arms from variant cases — shared by imperative and pure paths.
 *  Pure paths bind constructor fields via `buildMatchPattern`; imperative paths
 *  pass `wildcard: true` so arms read and update live storage directly (#405). */
function buildMatchArms<T>(
  cases: { name: string; body: TStmt[] }[],
  varName: string | undefined, typeName: string, typeDecls: TypeDeclInfo[],
  transformBody: (body: TStmt[], varName: string | undefined, fields: { name: string; tsType: string }[], ctorName?: string) => T | null,
  wildcard = false,
): { pattern: MatchPattern; body: T }[] | null {
  const decl = declOf(typeDecls, typeName);
  if (!decl || (decl.kind !== "string-union" && decl.kind !== "discriminated-union")) {
    throw new Error(`match type ${typeName} is not a declared union`);
  }
  const arms: { pattern: MatchPattern; body: T }[] = [];
  for (const c of cases) {
    const variant = decl?.variants?.find(v => v.name === c.name);
    const declared = decl.kind === "string-union"
      ? decl.values?.includes(c.name)
      : !!variant;
    if (!declared) throw new Error(`case ${JSON.stringify(c.name)} is not a variant of ${typeName}`);
    const fields = variant?.fields ?? [];
    const pattern = wildcard
      ? buildWildcardMatchPattern(c.name, fields)
      : buildMatchPattern(c.name, fields, varName);
    const body = transformBody(c.body, varName, fields, c.name);
    if (body === null) return null;
    arms.push({ pattern, body });
  }
  return arms;
}

/** Build value-pattern arms for a switch on a plain string. Case labels have
 *  already been validated and decoded by extraction; unlike datatype cases,
 *  these are literal values and introduce no constructor-field binders. */
function buildLiteralMatchArms<T>(
  cases: { name: string; body: TStmt[] }[],
  transformBody: (body: TStmt[]) => T | null,
): { pattern: MatchPattern; body: T }[] | null {
  const arms: { pattern: MatchPattern; body: T }[] = [];
  for (const c of cases) {
    const body = transformBody(c.body);
    if (body === null) return null;
    arms.push({ pattern: pLiteral(c.name), body });
  }
  return arms;
}

function emitMatchStmt(
  scrutinee: TExpr,
  typeName: string,
  cases: { variant: string; body: TStmt[] }[],
  fallthrough: TStmt[],
  typeDecls: TypeDeclInfo[],
): Stmt {
  const decl = declOf(typeDecls, typeName);
  const armCases = cases.map(c => ({ name: c.variant, body: c.body }));
  const arms = buildMatchArms(armCases, undefined, typeName, typeDecls,
    (body) => transformStmts(body, typeDecls), /* wildcard */ true)!;
  const allCovered = coversAllVariants(decl, cases.map(c => c.variant));
  if (!allCovered) {
    const remaining = remainingVariant(decl, cases.map(c => c.variant));
    if (remaining) {
      arms.push({
        pattern: buildWildcardMatchPattern(remaining.name, remaining.fields),
        body: transformStmts(fallthrough, typeDecls),
      });
    } else {
      arms.push({ pattern: pWild(), body: transformStmts(fallthrough, typeDecls) });
    }
  }
  return { kind: "match", scrutinee: transformExpr(scrutinee), arms, unionType: typeName };
}

/** `switch(obj.field)` is stripped at extraction to scrutinee `obj` + discriminant
 *  `field`, assuming `obj` is a discriminated union with `field` as its
 *  discriminant. When that's NOT so — e.g. `obj` is a plain record with an
 *  enum- or string-typed `field` — the switch is really on the field VALUE. This
 *  returns the scrutinee `obj.field` (+ its resolved type) to match directly; null
 *  for a genuine discriminant switch or `switch(localVar)`, which callers handle
 *  their usual way. Shared by emitSwitchStmt and transformPureSwitch. */
function enumFieldSwitch(s: TStmt & { kind: "switch" }, typeDecls: TypeDeclInfo[], binds: Stmt[] | null = null): { scrutinee: Expr; fieldTy: Ty | undefined } | null {
  if (!s.discriminant) return null;
  const objDecl = declOfTy(typeDecls, unwrapAlias(s.expr.ty, resolveAliasInModule));
  if (objDecl?.kind === "discriminated-union" && objDecl.discriminant === s.discriminant) return null;
  const fieldTy = objDecl?.kind === "record"
    ? objDecl.fields?.find(f => f.name === s.discriminant)?.type
    : classFieldsOfTy(s.expr.ty)?.find(f => f.name === s.discriminant)?.ty;
  return {
    scrutinee: { kind: "field", obj: lowerExpr(s.expr, binds), field: s.discriminant },
    fieldTy,
  };
}

/** Declared datatype matched by a switch, excluding records/aliases/opaque
 *  types. A plain `string` intentionally has no declaration and uses literal
 *  patterns instead. */
function switchCtorDecl(typeDecls: TypeDeclInfo[], ty: Ty | undefined): TypeDeclInfo | undefined {
  if (!ty) return undefined;
  const decl = declOfTy(typeDecls, ty);
  return decl?.kind === "string-union" || decl?.kind === "discriminated-union" ? decl : undefined;
}

/** A default covering one union variant needs the same variant pattern as an
 *  explicit case, in both pure and imperative lowering. */
function withExplicitVariantDefault(s: TStmt & { kind: "switch" }, typeDecls: TypeDeclInfo[]): TStmt & { kind: "switch" } {
  if (s.defaultBody.length === 0) return s;
  const decl = unionDeclOfTy(typeDecls, s.expr.ty);
  if (decl?.discriminant !== s.discriminant) return s;
  const remaining = remainingVariant(decl, s.cases.map(c => c.label));
  return remaining ? { ...s, cases: [...s.cases, { label: remaining.name, body: s.defaultBody }], defaultBody: [] } : s;
}

function emitSwitchStmt(s: TStmt & { kind: "switch" }, typeDecls: TypeDeclInfo[], binds: Stmt[] | null): Stmt {
  s = withExplicitVariantDefault(s, typeDecls);
  const cases = s.cases.map(c => ({ name: c.label, body: c.body }));
  const ef = enumFieldSwitch(s, typeDecls, binds);
  const matchTy = ef ? ef.fieldTy : s.expr.ty;
  const literalCases = matchTy?.kind === "string";
  const ctorDecl = switchCtorDecl(typeDecls, matchTy);
  if (!literalCases && !ctorDecl) {
    const typeName = !matchTy ? "unknown" : matchTy.kind === "user" ? matchTy.name : matchTy.kind;
    throw new Error(`switch scrutinee must be string-typed or a declared union, got ${typeName}`);
  }
  const arms = literalCases
    ? buildLiteralMatchArms(cases, (body) => transformStmts(body, typeDecls))!
    : buildMatchArms(cases, undefined, ctorDecl!.name, typeDecls,
      (body) => transformStmts(body, typeDecls), /* wildcard */ true)!;
  if (!coversAllVariants(ctorDecl, cases.map(c => c.name))) {
    arms.push({ pattern: pWild(), body: transformStmts(s.defaultBody, typeDecls) });
  }
  const scrutinee: Expr = ef ? ef.scrutinee : lowerExpr(s.expr, binds);
  return { kind: "match", scrutinee, arms, ...(ctorDecl ? { unionType: ctorDecl.name } : {}) };
}

// ── Pure function generation ─────────────────────────────────

function transformPureBody(
  stmts: TStmt[],
  typeDecls: TypeDeclInfo[],
  pureMutLocals: ReadonlySet<string> = new Set(),
  pureNatLocals: ReadonlySet<string> = new Set(),
  pureNatArrays: ReadonlySet<string> = new Set(),
): Expr | null {
  const prevNatVars = _leanPureNatVars;
  const prevNatArrs = _leanPureNatArrayVars;
  _leanPureNatVars = pureNatLocals;
  _leanPureNatArrayVars = pureNatArrays;
  try {
  // tagMatch (from narrow's discriminant detection) is the leading stmt and consumes the rest.
  if (stmts.length > 0 && stmts[0].kind === "tagMatch") {
    const t = stmts[0];
    if (_opts.backend === "lean" && hasMutatingCollectionCall(t.scrutinee)) return null;
    const varName = t.scrutinee.kind === "var" ? t.scrutinee.name : "?";
    const chain: Chain = { varName, typeName: t.typeName, cases: t.cases, fallthrough: t.fallthrough };
    return transformPureMatch(chain, typeDecls);
  }

  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i];
    const rest = stmts.slice(i + 1);
    switch (s.kind) {
      case "return": {
        if (s.value.kind === "call" && s.value.fn.kind === "field" &&
            isArrayMutatorWithResult(s.value.fn.obj.ty, s.value.fn.field)) {
          return null;
        }
        if (_opts.backend === "lean" && hasMutatingCollectionCall(s.value)) {
          return null;
        }
        return transformExpr(s.value);
      }
      case "let": {
        // Mutating array methods (`pop`, `shift`, `splice`) update the receiver in place
        // and cannot be lowered as a pure expression.
        if (s.init.kind === "call" && s.init.fn.kind === "field" &&
            isArrayMutatorWithResult(s.init.fn.obj.ty, s.init.fn.field)) {
          return null;
        }
        if (_opts.backend === "lean" && hasMutatingCollectionCall(s.init)) {
          return null;
        }
        // Preserve explicit `nat` annotations (including named `nat` aliases) on
        // immutable pure locals so Lean enforces the Nat type rather than silently
        // inferring Int (#429), and annotate fresh empty Map/Set bindings so Lean
        // can resolve `.insert`/`.erase` on `∅`.
        const resolveAliasTy = (name: string): Ty | undefined => resolveAliasInModule(name, typeDecls);
        const isEmptyMapOrSet =
          s.init.kind === "arrayLiteral" && s.init.elems.length === 0 &&
          (s.ty.kind === "map" || s.ty.kind === "set") && !tyContainsUnknown(s.ty);
        const type = _opts.backend === "lean" && (containsNat(s.ty, resolveAliasTy) || isEmptyMapOrSet) ? s.ty : undefined;
        const initValue = transformExpr(s.init);
        // Track pure local variables holding freshly allocated collections eligible
        // for functional shadowing updates (never aliases to parameters or outer
        // containers, which would mutate caller-visible state in JS). Evict any
        // outer binding referenced by a non-value initializer (which could alias
        // it in a local, container, or closure).
        const nextMut = anyTExpr(s.init, x => x.kind === "lambda", true, true)
          ? new Set<string>()
          : new Set(pureMutLocals);
        if (!isPureValueTy(s.ty, resolveAliasTy)) {
          evictReferencedVars(s.init, nextMut);
        }
        const initTy = unwrapAlias(s.ty, resolveAliasTy);
        const isCollectionTy = initTy.kind === "array" || initTy.kind === "map" || initTy.kind === "set";
        const isFreshCollection = isCollectionTy && (
          s.init.kind === "arrayLiteral" ||
          (s.init.kind === "binop" && s.init.op === "arrayConcat") ||
          (s.init.kind === "call" && s.init.intrinsic === true && s.init.fn.kind === "var" && s.init.fn.name === "SetFromSeq") ||
          ("freshClone" in s.init && s.init.freshClone === true)
        );
        if (isFreshCollection) nextMut.add(s.name);
        else nextMut.delete(s.name);
        const nextNat = new Set(pureNatLocals);
        if (_opts.backend === "lean" && !type && isLeanNatTerm(s.init)) {
          nextNat.add(s.name);
        } else {
          nextNat.delete(s.name);
        }
        const nextNatArrs = new Set(pureNatArrays);
        if (_opts.backend === "lean" && !type && isPureNatArray(s.init)) {
          nextNatArrs.add(s.name);
        } else {
          nextNatArrs.delete(s.name);
        }
        const restExpr = transformPureBody(rest, typeDecls, nextMut, nextNat, nextNatArrs);
        if (!restExpr) return null;
        return { kind: "let", name: s.name, ...(type ? { type } : {}), value: initValue, body: restExpr };
      }
      case "if": {
        if (_opts.backend === "lean" && hasMutatingCollectionCall(s.cond)) {
          return null;
        }
        // Append rest to both branches so nested ifs that fall through
        // can reach the continuation (e.g. early return inside then-branch).
        const condExpr = transformExpr(asCondition(s.cond));
        const thenExpr = transformPureBody([...s.then, ...rest], typeDecls, pureMutLocals, pureNatLocals, pureNatArrays);
        if (!thenExpr) return null;
        const elseStmts = s.else.length > 0 ? [...s.else, ...rest] : rest;
        const elseExpr = transformPureBody(elseStmts, typeDecls, pureMutLocals, pureNatLocals, pureNatArrays);
        if (!elseExpr) return null;
        return { kind: "if", cond: condExpr, then: thenExpr, else: elseExpr };
      }
      case "switch": {
        if (_opts.backend === "lean" && hasMutatingCollectionCall(s.expr)) return null;
        return transformPureSwitch(s, typeDecls);
      }
      case "someMatch": {
        if (_opts.backend === "lean" && hasMutatingCollectionCall(s.scrutinee)) return null;
        const path = asTAccessPath(s.scrutinee);
        if (path) {
          const replaced = replacePathInTStmts(s.someBody, path, s.binder, s.binderTy);
          // Never allow pure shadowing updates on the `someMatch` binder (or its
          // scrutinee root) — updating the binder would not write back into the
          // outer optional container (`rest` would still read the old container).
          const someMut = new Set(pureMutLocals);
          someMut.delete(s.binder);
          someMut.delete(path.rootVar);
          const someNat = new Set(pureNatLocals);
          someNat.delete(s.binder);
          const someNatArrs = new Set(pureNatArrays);
          someNatArrs.delete(s.binder);
          const someExpr = transformPureBody([...replaced, ...rest], typeDecls, someMut, someNat, someNatArrs);
          if (!someExpr) return null;
          const noneExpr = transformPureBody([...s.noneBody, ...rest], typeDecls, pureMutLocals, pureNatLocals, pureNatArrays);
          if (!noneExpr) return null;
          const scrutinee: Expr = path.fields.length === 0 ? varE(path.rootVar) : transformExpr(s.scrutinee);
          return {
            kind: "match", scrutinee,
            arms: [
              { pattern: pCtor("some", s.binder), body: someExpr },
              { pattern: pCtor("none"), body: noneExpr },
            ],
          };
        }
        throw new Error(`someMatch pure-body scrutinee must be a pure access path, got ${s.scrutinee.kind}`);
      }
      case "expr": {
        // Functional collection updates on a locally bound fresh collection
        // (`m.set(k, v)`, `m.delete(k)`, `s.add(x)`, `s.delete(x)`, `arr.push(x)`,
        // `arr.unshift(x)`) lower to a shadowing `let` in pure Lean bodies.
        // Reject nested mutators in arguments (e.g. `s.add(s.add(7).size)`).
        if (_opts.backend === "lean" && s.expr.kind === "call" && s.expr.fn.kind === "field" &&
            s.expr.fn.obj.kind === "var" &&
            !s.expr.fn.obj.freshClone && // A discarded copy must never update the source binding.
            pureMutLocals.has(s.expr.fn.obj.name) &&
            isMutatingCollectionMethod(s.expr.fn.obj.ty, s.expr.fn.field) &&
            s.expr.fn.field !== "sort" &&
            !s.expr.args.some(hasMutatingCollectionCall)) {
          const updatedVal = transformExpr(s.expr);
          const resolveAliasTy = (name: string): Ty | undefined => resolveAliasInModule(name, typeDecls);
          const nextMut = new Set(pureMutLocals);
          for (const arg of s.expr.args) {
            if (!isPureValueTy(arg.ty, resolveAliasTy)) {
              evictReferencedVars(arg, nextMut);
            }
          }
          const restExpr = transformPureBody(rest, typeDecls, nextMut, pureNatLocals, pureNatArrays);
          if (!restExpr) return null;
          return {
            kind: "let",
            name: s.expr.fn.obj.name,
            value: updatedVal,
            body: restExpr,
          };
        }
        return null;
      }
      default: return null;
    }
  }
  return null;
  } finally {
    _leanPureNatVars = prevNatVars;
    _leanPureNatArrayVars = prevNatArrs;
  }
}

function transformPureSwitch(s: TStmt & { kind: "switch" }, typeDecls: TypeDeclInfo[]): Expr | null {
  s = withExplicitVariantDefault(s, typeDecls);
  const appendDefaultArm = (arms: { pattern: MatchPattern; body: Expr }[], ctorDecl: TypeDeclInfo | undefined, caseNames: string[]): boolean => {
    if (coversAllVariants(ctorDecl, caseNames)) return true;
    if (s.defaultBody.length > 0) {
      const body = transformPureBody(s.defaultBody, typeDecls);
      if (!body) return false;
      arms.push({ pattern: pWild(), body });
      return true;
    }
    return false;
  };
  const ef = enumFieldSwitch(s, typeDecls);
  if (ef) {
    const cases = s.cases.map(c => ({ name: c.label, body: c.body }));
    const literalCases = ef.fieldTy?.kind === "string";
    const ctorDecl = switchCtorDecl(typeDecls, ef.fieldTy);
    if (!literalCases && !ctorDecl) return null;
    const arms = literalCases
      ? buildLiteralMatchArms(cases, (body) => transformPureBody(body, typeDecls))
      : buildMatchArms(cases, undefined, ctorDecl!.name, typeDecls, (body) => transformPureBody(body, typeDecls));
    if (!arms || !appendDefaultArm(arms, ctorDecl, cases.map(c => c.name))) return null;
    return { kind: "match", scrutinee: ef.scrutinee, arms };
  }
  const ctorDecl = switchCtorDecl(typeDecls, s.expr.ty);
  if (!ctorDecl) return null;
  const typeName = ctorDecl.name;
  const varName = s.expr.kind === "var" ? s.expr.name
    : s.expr.kind === "checkedUnwrap" && s.expr.expr.kind === "var" ? s.expr.expr.name : undefined;
  const cases = s.cases.map(c => ({ name: c.label, body: c.body }));
  const arms = buildMatchArms(cases, varName, typeName, typeDecls,
    (body, vn, fields, ctorName) => {
      let result = transformPureBody(body, typeDecls);
      if (!result) return null;
      if (fields.length > 0 && vn) result = replaceFieldAccess(result, vn, fields, ctorName, tyBaseName(typeName));
      return result;
    });
  if (!arms || !appendDefaultArm(arms, ctorDecl, cases.map(c => c.name))) return null;
  if (s.expr.kind === "checkedUnwrap") return { kind: "match", scrutinee: transformExpr(s.expr), arms };
  if (s.expr.kind !== "var") return null;
  return { kind: "match", scrutinee: varE(s.expr.name), arms };
}

function transformPureMatch(chain: Chain, typeDecls: TypeDeclInfo[]): Expr | null {
  const cases = chain.cases.map(c => ({ name: c.variant, body: c.body }));
  const decl = declOf(typeDecls, chain.typeName);
  // Synth array-unions have single-field variants and user code refers to the
  // scrutinee by its bare name, not field-accessed. See emitMatchStmt for
  // the statement-level counterpart of this substitution.
  const isSynthArrayUnion = decl?.discriminant === "__isArray__";
  const arms = buildMatchArms(cases, chain.varName, chain.typeName, typeDecls,
    (body, vn, fields, ctorName) => {
      let result = transformPureBody(body, typeDecls);
      if (!result) return null;
      if (fields.length > 0 && vn) result = replaceFieldAccess(result, vn, fields, ctorName, tyBaseName(chain.typeName));
      if (isSynthArrayUnion && fields.length === 1 && vn) {
        result = replaceVarInExpr(result, vn, matchBinder(fields[0].name, vn));
      }
      return result;
    });
  if (!arms) return null;
  // Idiomatic TS often has an unreachable fallthrough after exhaustive if-chains on
  // discriminated unions. Skip the catch-all arm when all variants are matched,
  // since Lean errors on redundant match arms.
  const allCovered = coversAllVariants(decl, chain.cases.map(c => c.variant));
  if (chain.fallthrough.length > 0 && !allCovered) {
    const remaining = remainingVariant(decl, chain.cases.map(c => c.variant));
    if (remaining) {
      // Exactly one variant left — destructure for variant-specific field access.
      let body = transformPureBody(chain.fallthrough, typeDecls);
      if (!body) return null;
      if (remaining.fields.length > 0) body = replaceFieldAccess(body, chain.varName, remaining.fields, remaining.name, tyBaseName(chain.typeName));
      if (isSynthArrayUnion && remaining.fields.length === 1) {
        body = replaceVarInExpr(body, chain.varName, matchBinder(remaining.fields[0].name, chain.varName));
      }
      arms.push({ pattern: buildMatchPattern(remaining.name, remaining.fields, chain.varName), body });
    } else {
      const body = transformPureBody(chain.fallthrough, typeDecls);
      if (!body) return null;
      arms.push({ pattern: pWild(), body });
    }
  }
  return { kind: "match", scrutinee: varE(chain.varName), arms };
}

// ── Generate type declarations ───────────────────────────────

function transformTypeDecl(d: TypeDeclInfo): Decl {
  if (d.kind === "string-union") {
    return {
      kind: "inductive", name: d.name,
      constructors: d.values!.map(v => ({ name: v, fields: [] })),
      deriving: ["Repr", "Inhabited", "DecidableEq"],
    };
  } else if (d.kind === "discriminated-union") {
    return {
      kind: "inductive", name: d.name,
      typeParams: d.typeParams,
      constructors: d.variants!.map(v => ({
        name: v.name,
        fields: v.fields.map(f => ({ name: f.name, type: f.type! })),
      })),
      deriving: ["Repr", "Inhabited", "DecidableEq"],
      isDiscriminatedUnion: true,
    };
  } else if (d.kind === "alias") {
    return {
      kind: "type-alias", name: d.name,
      target: d.aliasOfTy!,
    };
  } else if (d.kind === "opaque") {
    return { kind: "opaque-type", name: d.name };
  } else {
    return {
      kind: "structure", name: d.name,
      typeParams: d.typeParams,
      fields: d.fields!.map(f => ({ name: f.name, type: f.type! })),
      deriving: ["Repr", "Inhabited", "DecidableEq"],
    };
  }
}

// ── Helpers ──────────────────────────────────────────────────

/** Find parameter names that are reassigned anywhere in the body. */
function findReassignedNames(stmts: TStmt[], names: Set<string>): Set<string> {
  const found = new Set<string>();
  const markRoot = (root: string | null) => {
    if (root && names.has(root)) found.add(root);
  };
  const scan = (s: TStmt): void => {
    if (s.kind === "assign") {
      markRoot(s.target.split(".")[0]!);
      if (s.value.kind === "call" && s.value.fn.kind === "field" &&
          isArrayMutatorWithResult(s.value.fn.obj.ty, s.value.fn.field)) {
        markRoot(placeRootVar(s.value.fn.obj));
      }
    }
    if (s.kind === "ghostAssign" && names.has(s.target)) found.add(s.target);
    if (s.kind === "let" && s.init.kind === "call" && s.init.fn.kind === "field" &&
        isArrayMutatorWithResult(s.init.fn.obj.ty, s.init.fn.field)) {
      markRoot(placeRootVar(s.init.fn.obj));
    }
    if (s.kind === "return" && s.value.kind === "call" && s.value.fn.kind === "field" &&
        isArrayMutatorWithResult(s.value.fn.obj.ty, s.value.fn.field)) {
      markRoot(placeRootVar(s.value.fn.obj));
    }
    // Mutating collection calls: s.add(x), m.set(k,v), s.delete(x), arr.push(x), b.items.pop()
    if (s.kind === "expr" && s.expr.kind === "call" && s.expr.fn.kind === "field" &&
        ["add", "set", "delete", "push", "unshift", "sort", "pop", "shift", "splice"].includes(s.expr.fn.field)) {
      markRoot(placeRootVar(s.expr.fn.obj));
    }
    forEachTStmtChild(s, undefined, scan, false);
  };
  stmts.forEach(scan);
  return found;
}

/** Replace all occurrences of variable `name` with `replacement`. */
function collectExprVarNames(e: Expr): string[] {
  const names = new Set<string>();
  const walk = (x: Expr) => {
    if (x.kind === "var") names.add(x.name);
    else if (x.kind === "app") { names.add(x.fn); x.args.forEach(walk); }
    else forEachExprChild(x, walk);
  };
  walk(e);
  return [...names];
}

export function replaceVar(e: Expr, name: string, replacement: Expr): Expr {
  const introduced = collectExprVarNames(replacement);
  const sub = (expr: Expr): Expr => mapExpr(expr, x => {
    if (x.kind === "var" && x.name === name) return replacement;
    if (x.kind === "match") return substIntoMatch(x, name, introduced, sub);
    if (x.kind === "forall" || x.kind === "exists") {
      if (x.var === name) return x;
      if (introduced.includes(x.var) && anyExpr(x.body, y => y.kind === "var" && y.name === name)) {
        const fresh = freshNameWhere(x.var, n => isUserName(n) || introduced.includes(n) || anyExpr(x.body, y => y.kind === "var" && y.name === n));
        return { ...x, var: fresh, body: sub(renameFreeVar(x.body, x.var, fresh)) };
      }
      return { ...x, body: sub(x.body) };
    }
    if (x.kind === "let") {
      const value = sub(x.value);
      if (x.name === name) return { ...x, value };
      if (introduced.includes(x.name) && anyExpr(x.body, y => y.kind === "var" && y.name === name)) {
        const fresh = freshNameWhere(x.name, n => isUserName(n) || introduced.includes(n) || anyExpr(x.body, y => y.kind === "var" && y.name === n));
        return { ...x, name: fresh, value, body: sub(renameFreeVar(x.body, x.name, fresh)) };
      }
      return { ...x, value, body: sub(x.body) };
    }
    if (x.kind === "lambda") {
      if (x.params.some(p => p.name === name)) return x;
      let params = x.params;
      let body = x.body;
      if (params.some(p => introduced.includes(p.name)) && anyExprInStmts(body, y => y.kind === "var" && y.name === name)) {
        const used = new Set(params.map(p => p.name));
        params = params.map(p => {
          if (!introduced.includes(p.name)) return p;
          const fresh = freshNameWhere(p.name, n => isUserName(n) || introduced.includes(n) || used.has(n) || anyExprInStmts(body, y => y.kind === "var" && y.name === n));
          used.add(fresh);
          body = (mapLambdaBody({ kind: "lambda", params: [], body }, p.name, y => renameFreeVar(y, p.name, fresh)) as Expr & { kind: "lambda" }).body;
          return { ...p, name: fresh };
        });
      }
      return mapLambdaBody({ ...x, params, body }, name, sub);
    }
    return null;
  });
  return sub(e);
}

// ── Top-level transform ──────────────────────────────────────

/** Transform for Lean backend — same logic, Lean options. */
export function transformModuleLean(mod: TModule, specImport?: string, moduleBase?: string): { typesFile: Module | null; defFile: Module } {
  const prev = _opts;
  _opts = LEAN_OPTIONS;
  try {
    return transformModule(mod, specImport, moduleBase);
  } finally {
    _opts = prev;
  }
}

/** Transform for Dafny backend — same logic, Dafny options. */
export function transformModuleDafny(mod: TModule): { typesFile: Module | null; defFile: Module } {
  const prev = _opts;
  _opts = DAFNY_OPTIONS;
  try {
    return transformModule(mod);
  } finally {
    _opts = prev;
  }
}

export function transformModule(mod: TModule, specImport?: string, moduleBaseOverride?: string): { typesFile: Module | null; defFile: Module } {
  _forofCounters.clear();
  _liftCounter = 0;
  _callbackCounter = 0;
  _branchCounter = 0;
  _cmpCounter = 0;
  _inSpec = false;
  _inWhileCond = false;
  _writeBackFrames = [];
  _typeParams = new Set();
  _typeDecls = mod.typeDecls;
  _classNames = new Set(mod.classes.map(c => c.name));
  _classFields = new Map(mod.classes.map(c => [c.name, c.fields]));
  _neededKindHelpers = new Map();
  _pureDefNames = new Set(mod.functions.filter(f => f.isPure).map(f => f.name));
  _leanWhilePureMirrors = new Set();
  const typeDecls = mod.typeDecls.map(transformTypeDecl);

  // Module-level constants
  const constDecls: ConstDecl[] = (mod.constants ?? []).map(c => ({
    kind: "const" as const,
    name: c.name,
    type: c.ty,
    value: transformExpr(c.value),
  }));

  // Pure function mirrors
  const pureDefs: FnDef[] = [];
  const defByMethods: FnDefByMethod[] = [];
  for (const fn of mod.functions) {
    if (!fn.isPure) continue;
    _typeParams = typeParamSet(fn.typeParams);
    const body = transformPureBody(fn.body, mod.typeDecls);
    if (body) {
      // Preserve `\result` on Dafny pure defs so the emitter can bind a named
      // result `(res: T)` in inline mode or substitute `fn(args)` in lemma mode.
      const ensures = _opts.backend === "dafny"
        ? fn.ensures.map(transformSpecExpr)
        : fn.ensures.map(e => replaceVar(transformSpecExpr(e), "\\result",
            { kind: "app", fn: fn.name, args: fn.params.map(p => ({ kind: "var" as const, name: p.name })) }));
      pureDefs.push({
        kind: "def",
        name: fn.name,
        typeParams: fn.typeParams,
        params: fn.params.map(p => ({ name: p.name, type: p.ty })),
        returnType: fn.returnTy,
        requires: fn.requires.map(transformSpecExpr),
        ensures,
        ...(fn.pureEnsures !== undefined ? { pureEnsures: fn.pureEnsures } : {}),
        decreases: fn.decreases ? transformDecreasesExpr(fn.decreases) : null,
        body,
      });
    } else if (fn.forcePure) {
      // //@ pure but body can't be auto-converted — emit function by method
      _forofCounters.clear();
      _writeBackFrames = [];
      const methodBody = promoteAssignedLets(transformStmts(fn.body, mod.typeDecls));
      // Preserve `\result` on Dafny so the emitter can bind a named result in
      // inline mode or substitute `fn(args)` in companion-lemma mode.
      const ensures = _opts.backend === "dafny"
        ? fn.ensures.map(transformSpecExpr)
        : fn.ensures.map(e => replaceVar(transformSpecExpr(e), "\\result",
            { kind: "app", fn: fn.name, args: fn.params.map(p => ({ kind: "var" as const, name: p.name })) }));
      defByMethods.push({
        kind: "def-by-method",
        name: fn.name,
        typeParams: fn.typeParams,
        params: fn.params.map(p => ({ name: p.name, type: p.ty })),
        returnType: fn.returnTy,
        requires: fn.requires.map(transformSpecExpr),
        ensures,
        ...(fn.pureEnsures !== undefined ? { pureEnsures: fn.pureEnsures } : {}),
        decreases: fn.decreases ? transformDecreasesExpr(fn.decreases) : null,
        methodBody,
      });
    }
  }

  if (_opts.backend === "lean") {
    // A pure mirror would erase the failure on an empty spread. Keep these
    // functions and their transitive callers as methods, where WP checks it.
    const checked = new Set(["LemmaScript.maxOfArray", "LemmaScript.minOfArray"]);
    let changed = true;
    while (changed) {
      changed = false;
      for (const def of pureDefs) {
        if (!checked.has(def.name) && anyExpr(def.body, e => {
          const name = e.kind === "app" ? e.fn : e.kind === "var" ? e.name : "";
          return checked.has(name.replace(/^Pure\./, ""));
        })) {
          checked.add(def.name);
          changed = true;
        }
      }
    }
    for (let i = pureDefs.length - 1; i >= 0; i--) {
      if (checked.has(pureDefs[i].name)) {
        _pureDefNames.delete(pureDefs[i].name);
        pureDefs.splice(i, 1);
      }
    }
    for (const def of pureDefs) {
      _leanWhilePureMirrors.add(def.name);
    }
  }

  const base = mod.file.split("/").pop()?.replace(/\.ts$/, "") ?? "module";
  // Lean module base — overridable via `//@ lean-module` (see lsc.ts). Only the
  // def→types import below reads it; Dafny never passes an override.
  const moduleBase = moduleBaseOverride ?? base;

  // Externs: effectively pure declarations become uninterpreted functions;
  // impure declarations become body-less methods with independent results.
  // Contracts come along in either case. A pure extern's `\result` denotes its
  // application; an impure extern keeps `\result` for the method out-parameter.
  const externDecls: Decl[] = (mod.externs ?? []).map(ext => {
    _typeParams = typeParamSet(ext.typeParams);
    const fnCall: Expr = { kind: "app", fn: ext.flat, args: ext.params.map(p => ({ kind: "var" as const, name: p.name })) };
    return {
      kind: "extern" as const,
      name: ext.flat,
      typeParams: ext.typeParams,
      params: ext.params.map(p => ({ name: p.name, type: p.ty })),
      returnType: ext.returnTy,
      requires: ext.requires.map(transformSpecExpr),
      ensures: ext.ensures.map(e => ext.impure
        ? transformSpecExpr(e)
        : replaceVar(transformSpecExpr(e), "\\result", fnCall)),
      impure: ext.impure,
    };
  });

  // Def file: Velvet methods
  // Pure functions get a thin wrapper. Lean keeps pure definitions in the
  // `Pure` namespace; Dafny flattens that namespace, so its call is unqualified.
  // def-by-method functions also skip their method wrappers
  const pureDefNames = new Set([...pureDefs.map(d => d.name), ...defByMethods.map(d => d.name)]);
  if (_opts.backend === "dafny") {
    for (const ext of mod.externs ?? []) {
      if (ext.pureEnsures !== undefined) {
        throw new Error(
          `${ext.qualified}: //@ ${ext.pureEnsures}-ensures is not allowed on //@ extern (extern contracts are always emitted inline as {:axiom})`,
        );
      }
    }
    for (const fn of mod.functions) {
      if (fn.pureEnsures !== undefined && !pureDefNames.has(fn.name)) {
        throw new Error(
          `${fn.name}: //@ ${fn.pureEnsures}-ensures can only be used on pure functions, but '${fn.name}' resolves to an impure method`,
        );
      }
    }
    for (const cls of mod.classes) {
      for (const m of cls.methods) {
        if (m.pureEnsures !== undefined) {
          throw new Error(
            `${cls.name}.${m.name}: //@ ${m.pureEnsures}-ensures can only be used on pure functions, not class methods`,
          );
        }
      }
    }
  }
  const methods: FnMethod[] = mod.functions.map(fn => {
    _typeParams = typeParamSet(fn.typeParams);
    const ensures: Expr[] = [];
    const prevInSpec = _inSpec;
    _inSpec = true;
    try {
      for (const e of fn.ensures) {
        const m = ensuresToMatch(e, mod.typeDecls);
        if (m) ensures.push(m);
        else ensures.push(transformExpr(asBoolLogical(e)));
      }
    } finally {
      _inSpec = prevInSpec;
    }

    _forofCounters.clear();
    _writeBackFrames = [];
    _varTypes = new Map(fn.params.map(p => [p.name, p.ty]));
    let body = pureDefNames.has(fn.name)
      ? [{ kind: "return" as const, value: { kind: "app" as const, fn: _opts.backend === "lean" ? `Pure.${fn.name}` : fn.name, args: fn.params.map(p => ({ kind: "var" as const, name: p.name })) } }]
      : promoteAssignedLets(transformStmts(fn.body, mod.typeDecls));

    // Lean-only method-body rewrites (Velvet can't WP-synthesize monadic matches
    // and forbids `return` in loops):
    //   1. monadic statement-`match` on a user union → discriminator `if`-chains
    //   2. `return` inside a loop → result var + break (postcondition as invariant)
    // Dafny keeps the native forms. Breaking loops (including those synthesized
    // by rewrite 2) must carry a `//@ done_with` in the TS source — enforced here,
    // since loom's default loop-exit fact `¬guard` does not hold across a break.
    if (_opts.backend === "lean" && !pureDefNames.has(fn.name)) {
      body = matchToIfChains(body);
      const ensuresExprs = fn.ensures.map(e => transformSpecExpr(e));
      body = eliminateReturnInLoops(body, fn.returnTy, ensuresExprs);
      requireDoneWithForBreaks(body, fn.name);
    }

    // Shadow reassigned parameters with mutable locals (including parameters
    // written back via Place lowering inside `someMatch`, `tagMatch`, or `switch`).
    const paramNames = new Set(fn.params.map(p => p.name));
    const reassigned = findReassignedNames(fn.body, paramNames);
    for (const target of collectAssignedIrTargets(body)) {
      if (paramNames.has(target)) reassigned.add(target);
    }
    if (reassigned.size > 0) {
      const shadows: Stmt[] = fn.params
        .filter(p => reassigned.has(p.name))
        .map(p => ({ kind: "let" as const, name: p.name, type: p.ty, mutable: true, value: { kind: "var" as const, name: p.name } }));
      body = [...shadows, ...body];
    }

    return {
      kind: "method" as const,
      name: fn.name,
      typeParams: fn.typeParams,
      params: fn.params.map(p => ({ name: p.name, type: p.ty })),
      returnType: fn.returnTy,
      requires: fn.requires.map(transformSpecExpr),
      ensures,
      decreases: fn.decreases ? inSpec(() => transformExpr(fn.decreases!)) : null,
      body,
    };
  });

  // Class declarations
  const classDecls: Decl[] = (mod.classes ?? []).map(cls => {
    const classMethods: FnMethod[] = cls.methods.map(fn => {
      _typeParams = typeParamSet(fn.typeParams);
      const ensures: Expr[] = fn.ensures.map(transformSpecExpr);
      _forofCounters.clear();
      _writeBackFrames = [];
      _varTypes = new Map(fn.params.map(p => [p.name, p.ty]));
      let body = promoteAssignedLets(transformStmts(fn.body, mod.typeDecls));
      const paramNames = new Set(fn.params.map(p => p.name));
      const reassigned = findReassignedNames(fn.body, paramNames);
      for (const target of collectAssignedIrTargets(body)) {
        if (paramNames.has(target)) reassigned.add(target);
      }
      if (reassigned.size > 0) {
        const shadows: Stmt[] = fn.params
          .filter(p => reassigned.has(p.name))
          .map(p => ({ kind: "let" as const, name: p.name, type: p.ty, mutable: true, value: { kind: "var" as const, name: p.name } }));
        body = [...shadows, ...body];
      }
      return {
        kind: "method" as const,
        name: fn.name,
        typeParams: fn.typeParams,
        params: fn.params.map(p => ({ name: p.name, type: p.ty })),
        returnType: fn.returnTy,
        requires: fn.requires.map(transformSpecExpr),
        ensures,
        decreases: fn.decreases ? transformDecreasesExpr(fn.decreases) : null,
        body,
      };
    });
    return {
      kind: "class" as const,
      name: cls.name,
      fields: cls.fields.map(f => ({ name: f.name, type: f.ty })),
      methods: classMethods,
    };
  });

  // Types file — assembled after all body transforms, so needs discovered
  // there (discriminator kind-helpers) are included.
  const kindHelpers: Decl[] = [..._neededKindHelpers.values()].map(kindHelperDecl);

  // ── Imported / undeclared user types: opaque by default ─────────────
  // A module may reference types it imports (ir.ts uses typedir's `Ty`).
  // Standalone compilation has no declaration for them; synthesize an
  // opaque type — the value passes through, uninspectable, which is the
  // only sound use of an undeclared type (same doctrine as _synthOpaque).
  // Any attempted inspection still fails loudly: an opaque type has no
  // constructors and no operations. Signature-level coverage (type-decl
  // fields, params, returns, class fields, externs, consts); a body-level
  // reference to an undeclared type still errors in the backend.
  const referenced = new Set<string>();
  const collectTy = (ty: Ty): void => {
    if (ty.kind === "user") referenced.add(tyBaseName(ty.name));
    else forEachTyChild(ty, collectTy);
  };
  const knownTypeNames = new Set<string>(typeDecls.map(d => (d as { name: string }).name));
  for (const cls of mod.classes ?? []) knownTypeNames.add(cls.name);
  const allTypeParams = new Set<string>();
  // Exclude type params from the *source* decls — the transformed IR drops
  // them for aliases (`type Step<S, A> = …`), and a generic alias's params
  // must not be mistaken for imported types. Params may carry a `//@ type`
  // decoration ("S(==)"); references collect as the bare name, so strip it.
  const addTp = (tp: string): void => { allTypeParams.add(tp.replace(/\(.*$/, "").trim()); };
  for (const d of mod.typeDecls) d.typeParams?.forEach(addTp);
  for (const d of typeDecls) {
    if (d.kind === "inductive") d.constructors.forEach(c => c.fields.forEach(f => collectTy(f.type)));
    else if (d.kind === "structure") d.fields.forEach(f => collectTy(f.type));
    else if (d.kind === "type-alias") collectTy(d.target);
  }
  for (const fn of mod.functions) { fn.typeParams.forEach(addTp); fn.params.forEach(p => collectTy(p.ty)); collectTy(fn.returnTy); }
  for (const cls of mod.classes ?? []) {
    cls.fields.forEach(f => collectTy(f.ty));
    for (const m of cls.methods) { m.typeParams.forEach(addTp); m.params.forEach(p => collectTy(p.ty)); collectTy(m.returnTy); }
  }
  for (const ext of mod.externs ?? []) { ext.typeParams.forEach(addTp); ext.params.forEach(p => collectTy(p.ty)); collectTy(ext.returnTy); }
  for (const c of mod.constants ?? []) collectTy(c.ty);
  const opaqueImports: Decl[] = [...referenced]
    .filter(n => !knownTypeNames.has(n) && !allTypeParams.has(n))
    .map(n => ({ kind: "opaque-type" as const, name: n }));
  const typesImports: string[] = ["LemmaScript"];
  let typesFile: Module | null = null;
  const pureNamespace: Decl[] = pureDefs.length > 0
    ? [{ kind: "namespace", name: "Pure", decls: pureDefs }]
    : [];
  // On Lean, pure mirrors live in `.types.lean`, so module constants referenced
  // by pure functions must precede `namespace Pure` in `.types.lean` (`.def.lean`
  // imports `.types.lean` and reuses them).
  const constantsInTypes = _opts.backend === "lean" && pureDefs.length > 0;
  if (typeDecls.length > 0 || pureDefs.length > 0 || externDecls.length > 0 || opaqueImports.length > 0) {
    // Declaration order differs by backend. Dafny allows forward references, so
    // externs go first to be in scope everywhere. Lean requires definition-before-use:
    // an extern's signature may reference a declared type (e.g. `estimateTokens(m: AgentMessage)`),
    // so types must precede externs, which in turn precede the pure mirrors that may call them.
    // Kind-helpers sit right after the datatypes they discriminate.
    const decls = _opts.backend === "lean"
      ? [...opaqueImports, ...typeDecls, ...kindHelpers, ...externDecls, ...(constantsInTypes ? constDecls : []), ...pureNamespace]
      : [...externDecls, ...opaqueImports, ...typeDecls, ...kindHelpers, ...pureNamespace];
    typesFile = {
      comment: "  Generated by lsc — Lean types and pure function mirrors.",
      imports: typesImports,
      options: [],
      decls,
    };
  }

  const defImport = specImport ?? (typesFile ? `«${moduleBase}.types»` : null);
  const defBaseImports: string[] = defImport ? [defImport] : ["LemmaScript"];
  const defFile: Module = {
    comment: "  Generated by lsc from " + (mod.file.split("/").pop() ?? "") + "\n  Do not edit — re-run `lsc gen` to regenerate.",
    imports: defBaseImports,
    options: [
      { key: "velvet.semantics.termination", value: '"total"' },
    ],
    decls: [...(constantsInTypes ? [] : constDecls), ...defByMethods, ...methods, ...classDecls],
  };

  return { typesFile, defFile };
}
