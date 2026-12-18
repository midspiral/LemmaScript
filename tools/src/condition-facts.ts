/**
 * condition-facts — what a condition establishes (DESIGN_LS_IN_LS.md §4).
 *
 * One module owns condition semantics: detecting the facts a condition
 * establishes (optional presence, discriminant variants, synth array-union
 * branches, `||`-chain None-detectors, in-bounds) and materializing them as
 * IR (`someMatch` / `tagMatch` / bounds conditionals). `narrow`'s rules are
 * positional drivers over these helpers; `resolve` consults the same
 * detection for branch typing.
 *
 * Analysis shape: a condition yields ONE leading fact plus a residual
 * condition (`leadingPresent` on `&&`-chains); nesting comes from the
 * drivers re-walking the residual, so recursion order carries the
 * dependency between chained facts (`x !== undefined && x.f !== undefined`
 * reifies the second check inside the match introduced by the first). This
 * realizes §4's ordered-fact list iteratively rather than as a returned
 * list — same semantics, no intermediate structure.
 *
 * State is explicit (§6.1): detection that mints binders or consults type
 * declarations takes a `CondCtx`; nothing module-level.
 */

import type { TExpr, TStmt, Ty } from "./typedir.js";
import { isNullishStorageTy, optAbsent } from "./typedir.js";
import { freshName, freshNameWhere, isUserName } from "./names.js";
import type { TypeDecls } from "./typedecls.js";
import { unionDeclOfTy, discriminantOf, declOfDotted, tyBaseName, isAlwaysTruthyTy } from "./typedecls.js";

/** Explicit context: declarations, optChain counter, and scope-local binders. */
export interface CondCtx {
  decls: TypeDecls;
  oc: { n: number };
  typeParams?: ReadonlySet<string>;
  classNames?: ReadonlySet<string>;
  binders?: { names: Map<string, string>; used: Set<string> };
}

/** Allocate within this context, retaining a path's name on repeated
 *  detection. Semantic-only callers need no registry. */
function freshBinder(ctx: CondCtx, hint: string, key?: string): string {
  const names = ctx.binders ??= { names: new Map(), used: new Set() };
  const existing = key === undefined ? undefined : names.names.get(key);
  if (existing !== undefined) return existing;
  const binder = freshNameWhere(hint, name => isUserName(name) || names.used.has(name));
  names.used.add(binder);
  if (key !== undefined) names.names.set(key, binder);
  return binder;
}

export function freshOcBinder(ctx: CondCtx): string {
  return freshBinder(ctx, `_oc${ctx.oc.n++}_val`);
}

// ── Presence facts ──────────────────────────────────────────

/** What an optional check establishes: `scrutinee` is present (or absent,
 *  when `negated`), binding `binder : innerTy`. `binder` is a
 *  source-safe hint during detection; materializers freshen it against the
 *  context's other binders. `truthiness` marks the `if (o)` / `!o` / `o ? :`
 *  forms, where presence alone isn't enough — a falsy inner value (`Some(0)`,
 *  `Some("")`) must still fail the check. */
export interface PresentFact {
  scrutinee: TExpr;
  innerTy: Ty;
  negated: boolean;
  binder: string;
  truthiness: boolean;
  /** True when `scrutinee`'s runtime storage is `Nullish<T>` (either
   *  `ty.kind === "nullish"` or `optional` with `fromNullish: true`).
   *  `narrow.ts` skips `someMatch` for these; `checked-reads.ts` lowers
   *  unwrapped reads to `checkedUnwrap` instead. */
  isNullish?: true;
  /** True when `scrutinee` is a pure indexed access path (e.g. `rs[0].version`,
   *  `xs[i]`, `obj.rs[i + 1].v`). `narrow.ts` skips `someMatch` for these so
   *  leading bounds guards (`rs.length > 0`, `0 <= i && i < rs.length`) are
   *  never reordered past the subscript; `checked-reads.ts` lowers narrowed
   *  reads to `checkedUnwrap` instead. */
  isIndexed?: true;
}

const PURE_INDEX_BINOPS = new Set(["+", "-", "*", "/", "%"]);

/** Structural key + free variables for a pure index subscript expression, or
 *  null when the expression is not a pure index key. Callers serialize `key`
 *  once (e.g. `JSON.stringify(k.key)`) for path equality. */
export function pureIndexKey(e: TExpr): { key: unknown; vars: string[] } | null {
  switch (e.kind) {
    case "var": return { key: ["v", e.name], vars: [e.name] };
    case "num": return { key: ["n", e.value], vars: [] };
    case "bigint": return { key: ["bi", e.value], vars: [] };
    case "str": return { key: ["s", e.value], vars: [] };
    case "bool": return { key: ["b", e.value], vars: [] };
    case "checkedUnwrap": return pureIndexKey(e.expr);
    case "field": {
      const inner = pureIndexKey(e.obj);
      return inner ? { key: ["f", inner.key, e.field], vars: inner.vars } : null;
    }
    case "index": {
      const o = pureIndexKey(e.obj);
      const k = pureIndexKey(e.idx);
      return o && k ? { key: ["i", o.key, k.key], vars: [...o.vars, ...k.vars] } : null;
    }
    case "unop": {
      if (e.op !== "-" && e.op !== "!") return null;
      const inner = pureIndexKey(e.expr);
      return inner ? { key: ["u", e.op, inner.key], vars: inner.vars } : null;
    }
    case "binop": {
      if (!PURE_INDEX_BINOPS.has(e.op)) return null;
      const l = pureIndexKey(e.left);
      const r = pureIndexKey(e.right);
      return l && r ? { key: ["bin", e.op, l.key, r.key], vars: [...l.vars, ...r.vars] } : null;
    }
    default:
      return null;
  }
}

/** Pure access path containing at least one index step (`rs[0].version`,
 *  `xs[i]`, `obj.rs[i + 1].meta.v`). */
export function isPureIndexedPath(e: TExpr): boolean {
  let sawIndex = false;
  let cur: TExpr = e;
  while (true) {
    if (cur.kind === "field") {
      cur = cur.obj;
    } else if (cur.kind === "index") {
      if (pureIndexKey(cur.idx) === null) return false;
      sawIndex = true;
      cur = cur.obj;
    } else if (cur.kind === "checkedUnwrap") {
      cur = cur.expr;
    } else {
      return sawIndex && cur.kind === "var";
    }
  }
}

function presentTarget(e: TExpr): { binder: string; isIndexed?: true } | null {
  const hint = binderHintFor(e);
  if (hint !== null) return { binder: freshName(hint) };
  if (isPureIndexedPath(e)) return { binder: "", isIndexed: true };
  return null;
}

/** Pure access paths: the raw var root followed by its field names;
 *  null for non-path shapes. */
function pathParts(e: TExpr): string[] | null {
  const fields: string[] = [];
  let cur = e;
  while (cur.kind === "field") { fields.unshift(cur.field); cur = cur.obj; }
  if (cur.kind !== "var") return null;
  return [cur.name, ...fields];
}

export function binderHintFor(e: TExpr): string | null {
  const parts = pathParts(e);
  if (!parts) return null;
  // \result is stored as the IR var name "\\result"; sanitize for a valid identifier.
  const root = parts[0] === "\\result" ? "result" : parts[0];
  return `_${[root, ...parts.slice(1)].join("_")}_val`;
}

/** The hint is deliberately readable, not a path identity: `a_b` and `a.b`
 *  share it. Key the allocation by the complete path instead. */
export function freshPathBinder(e: TExpr, ctx: CondCtx): string | null {
  const hint = binderHintFor(e);
  return hint === null ? null : freshBinder(ctx, hint, JSON.stringify(["path", ...pathParts(e)!]));
}

export function bindPresentFact(f: PresentFact, ctx: CondCtx): PresentFact {
  return { ...f, binder: freshPathBinder(f.scrutinee, ctx)! };
}

/** Detect optional/nullish checks: `e !== undefined`, `e === undefined`,
 *  `e !== null`, `e === null`, loose `e == null`/`e != null`/`e == undefined`/`e != undefined`,
 *  `!e`, or a bare nullable `e` — for a pure-access-path `Option<T>` or `Nullish<T>`.
 *  `!e` and bare `e` are truthiness forms. `!!c` is the same check as `c`.
 *  Following TS, only pure access paths narrow; complex scrutinees return null. */
export function presentFact(cond: TExpr): PresentFact | null {
  if (cond.kind === "unop" && cond.op === "!") {
    if (cond.expr.kind === "unop" && cond.expr.op === "!") return presentFact(cond.expr.expr);
    // Negated explicit sentinel check: `!(x === undefined)`, `!(x !== undefined)`,
    // `!(x === null)`, `!(x == null)`, etc. (#338). Non-truthiness facts invert
    // cleanly by flipping `negated`.
    const inner = presentFact(cond.expr);
    if (inner && !inner.truthiness) {
      return { ...inner, negated: !inner.negated };
    }
  }
  // `!e` where e is optional or nullish — a truthiness form: false iff e is
  // absent (None / Null / Undefined) OR its inner value is itself falsy.
  if (cond.kind === "unop" && cond.op === "!" && (cond.expr.ty.kind === "optional" || cond.expr.ty.kind === "nullish")) {
    const e = cond.expr;
    const innerTy = cond.expr.ty.inner;
    const target = presentTarget(e);
    if (!target) return null;
    const isNullish = isNullishStorageTy(e.ty) ? true as const : undefined;
    return { scrutinee: e, innerTy, negated: true, binder: target.binder, truthiness: true, ...(isNullish ? { isNullish } : {}), ...(target.isIndexed ? { isIndexed: true as const } : {}) };
  }
  if (cond.kind !== "binop" || !["!==", "===", "!=", "=="].includes(cond.op)) {
    // Bare nullable truthiness: `if (e)` where e: T | undefined | null.
    if (cond.ty.kind === "optional" || cond.ty.kind === "nullish") {
      const target = presentTarget(cond);
      if (!target) return null;
      const isNullish = isNullishStorageTy(cond.ty) ? true as const : undefined;
      return { scrutinee: cond, innerTy: cond.ty.inner, negated: false, binder: target.binder, truthiness: true, ...(isNullish ? { isNullish } : {}), ...(target.isIndexed ? { isIndexed: true as const } : {}) };
    }
    return null;
  }
  // Explicit sentinel comparison: `e === undefined`, `e === null`, `e == null`, etc.
  let e: TExpr | null = null;
  let sentinel: "undefined" | "null" | null = null;
  if (cond.right.kind === "var" && (cond.right.name === "undefined" || cond.right.name === "null")) {
    e = cond.left;
    sentinel = cond.right.name;
  } else if (cond.left.kind === "var" && (cond.left.name === "undefined" || cond.left.name === "null")) {
    e = cond.right;
    sentinel = cond.left.name;
  }
  if (!e || !sentinel) return null;
  const isLoose = cond.op === "==" || cond.op === "!=";
  const negated = cond.op === "===" || cond.op === "==";

  if (e.ty.kind === "nullish") {
    const target = presentTarget(e);
    if (!target) return null;
    // Loose `== null` / `== undefined` checks BOTH sentinels, narrowing directly to T.
    // Strict `=== null` rules out null (leaving T | undefined); strict `=== undefined`
    // rules out undefined (leaving T | null).
    const innerTy: Ty = isLoose
      ? e.ty.inner
      : sentinel === "null"
        ? { kind: "optional", inner: e.ty.inner, absent: "undefined", fromNullish: true }
        : { kind: "optional", inner: e.ty.inner, absent: "null", fromNullish: true };
    return { scrutinee: e, innerTy, negated, binder: target.binder, truthiness: false, isNullish: true, ...(target.isIndexed ? { isIndexed: true as const } : {}) };
  }

  if (e.ty.kind === "optional") {
    // On single-sentinel Option<T>, strict check against the *other* sentinel
    // never matches and does NOT narrow (`x: T | undefined; x !== null` leaves
    // x as T | undefined). Loose `==`/`!=` against either sentinel checks None.
    if (!isLoose && sentinel !== optAbsent(e.ty)) return null;
    const target = presentTarget(e);
    if (!target) return null;
    const isNullish = e.ty.fromNullish ? true as const : undefined;
    return { scrutinee: e, innerTy: e.ty.inner, negated, binder: target.binder, truthiness: false, ...(isNullish ? { isNullish } : {}), ...(target.isIndexed ? { isIndexed: true as const } : {}) };
  }

  return null;
}

/** Presence fact restricted to non-indexed genuine `Option<T>` storage
 *  (excluding `Nullish<T>`, partially narrowed `fromNullish` values, and
 *  indexed paths, which stay off `someMatch` and use `checkedUnwrap`). */
export function optionalPresentFact(cond: TExpr): PresentFact | null {
  const f = presentFact(cond);
  return f && !f.isNullish && !f.isIndexed ? f : null;
}

/** Which types have falsy values in JS (`0`, `""`, `false`); everything else
 *  (array, user type, …) is always truthy. The single home of that set —
 *  transform's `valueTruthyCond` gates on it too. */
export const isFalsyCapableTy = (ty: Ty): boolean =>
  ["int", "nat", "string", "bool"].includes(ty.kind);

// `Some(0)` / `Some("")` / `Some(false)` are falsy, so a truthiness check
// (`if (o)`, `!o`, `o ? :`) over a nullable primitive — or an undeclared/opaque
// user type that could hide a falsy value like `T | number` — must still test
// the bound value. Known always-truthy inners (records, arrays, classes, ...)
// and `!== undefined` pure presence checks do not need the gate.
export const canBeFalsy = (f: PresentFact, ctx?: CondCtx): boolean =>
  f.truthiness && (ctx
    ? !isAlwaysTruthyTy(f.innerTy, ctx.decls, ctx.classNames)
    : isFalsyCapableTy(f.innerTy));
export const bound = (f: PresentFact): TExpr =>
  ({ kind: "var", name: f.binder, ty: f.innerTy });

// ── `&&`-chain analysis: one leading fact + residual ────────

/** Pull one `parse`-matching conjunct out of an `&&` tree, returning it plus
 *  the tree with that conjunct removed:
 *  `(x !== undefined && b) && c` → { check, restCond: b && c }.
 *
 *  Search matching conjuncts in source order. A later check may read a field
 *  whose root an earlier check unwraps, so the left subtree must be searched
 *  before the right operand. Keep the remaining conjuncts in their original
 *  relative order. */
export function extractConjunct<C>(
  cond: TExpr,
  parse: (e: TExpr) => C | null,
  canSkipPast?: (earlier: TExpr, candidate: C) => boolean,
): { check: C; restCond: TExpr } | null {
  if (cond.kind !== "binop" || cond.op !== "&&") return null;
  const left = parse(cond.left);
  if (left) return { check: left, restCond: cond.right };
  if (cond.left.kind === "binop" && cond.left.op === "&&") {
    const inner = extractConjunct(cond.left, parse, canSkipPast);
    if (inner) return { check: inner.check, restCond: { ...cond, left: inner.restCond } as TExpr };
  }
  const right = parse(cond.right);
  if (right && (!canSkipPast || canSkipPast(cond.left, right))) {
    return { check: right, restCond: cond.left };
  }
  if (cond.right.kind === "binop" && cond.right.op === "&&") {
    const inner = extractConjunct(cond.right, parse, canSkipPast);
    if (inner && (!canSkipPast || canSkipPast(cond.left, inner.check))) {
      return { check: inner.check, restCond: { ...cond, right: inner.restCond } as TExpr };
    }
  }
  return null;
}

/** The first positive presence fact in source order, plus the residual.
 *  It becomes the outermost match, keeping later path checks in its arm. */
export function leadingPresent(cond: TExpr): { check: PresentFact; restCond: TExpr } | null {
  return extractConjunct(cond, e => {
    const f = optionalPresentFact(e);
    return f && !f.negated ? f : null;
  });
}

// ── `||`-chain analysis (De Morgan): None-detectors ─────────

/** Flatten a nested `||` chain into its leaf conditions. */
export function flattenOr(e: TExpr): TExpr[] {
  if (e.kind === "binop" && e.op === "||") return [...flattenOr(e.left), ...flattenOr(e.right)];
  return [e];
}

/** A `||` disjunct that `x === None` makes true (so if every disjunct is false,
 *  `x` is Some). `residual` is the guard it still contributes once `x` is Some
 *  (`!v` for a falsy-capable `!x`; `v.chain !== lit` for an optchain compare;
 *  null otherwise). */
export type NoneDetector = { scrutinee: TExpr; innerTy: Ty; binder: string; residual: TExpr | null };

/** True when `e` cannot evaluate to `undefined` at runtime.
 *  Rules out `undefined`, optional/nullish/void/unknown types, function type
 *  parameters (which may be instantiated with `undefined`), and aliases to them,
 *  while keeping concrete declared types (records, unions, enums, classes). */
export function excludesUndefined(e: TExpr, decls: TypeDecls, typeParams?: ReadonlySet<string>): boolean {
  if (e.kind === "var" && e.name === "undefined") return false;
  return tyExcludesUndefined(e.ty, decls, typeParams);
}

function tyExcludesUndefined(ty: Ty, decls: TypeDecls, typeParams?: ReadonlySet<string>, depth = 0): boolean {
  if (depth > 8) return false;
  switch (ty.kind) {
    case "optional":
    case "nullish":
    case "void":
    case "unknown":
      return false;
    case "user": {
      const base = tyBaseName(ty.name);
      if (typeParams?.has(base)) return false;
      const decl = declOfDotted(decls, base);
      if (decl?.kind === "alias" && decl.aliasOfTy) {
        return tyExcludesUndefined(decl.aliasOfTy, decls, typeParams, depth + 1);
      }
      return true;
    }
    default:
      return true;
  }
}

export function noneDetector(leaf: TExpr, ctx: CondCtx): NoneDetector | null {
  // `x?.chain !== lit` — `undefined !== lit` is true when x is None, provided
  // `lit` itself cannot evaluate to `undefined`.
  if (leaf.kind === "binop" && leaf.op === "!==") {
    const oc = leaf.left.kind === "optChain" ? leaf.left : leaf.right.kind === "optChain" ? leaf.right : null;
    if (oc && oc.kind === "optChain" && oc.obj.ty.kind === "optional" && !oc.obj.ty.fromNullish) {
      const lit = leaf.left === oc ? leaf.right : leaf.left;
      if (!excludesUndefined(lit, ctx.decls, ctx.typeParams)) return null;
      const binder = freshPathBinder(oc.obj, ctx);
      if (binder === null) return null;
      const unwrapped = applyChain({ kind: "var", name: binder, ty: oc.obj.ty.inner }, oc.chain);
      restoreDiscriminantFlag(unwrapped, ctx.decls);
      return { scrutinee: oc.obj, innerTy: oc.obj.ty.inner, binder, residual: { kind: "binop", op: "!==", left: unwrapped, right: lit, ty: { kind: "bool" } } };
    }
  }
  // `!x` / `x === undefined` (genuine Option<T> only; Nullish<T> uses checked reads).
  const detected = optionalPresentFact(leaf);
  if (detected && detected.negated) {
    const f = bindPresentFact(detected, ctx);
    const residual: TExpr | null = canBeFalsy(f, ctx)
      ? { kind: "unop", op: "!", expr: { kind: "var", name: f.binder, ty: f.innerTy }, ty: { kind: "bool" } }
      : null;
    return { scrutinee: f.scrutinee, innerTy: f.innerTy, binder: f.binder, residual };
  }
  return null;
}

// ── Optional chains ─────────────────────────────────────────

type OptChain = Extract<TExpr, { kind: "optChain" }>;

/** Apply an optional chain's steps (field / index / call) to a base expr. */
export function applyChain(body: TExpr, chain: OptChain["chain"]): TExpr {
  for (const step of chain) {
    if (step.kind === "field") body = { kind: "field", obj: body, field: step.name, ty: step.ty };
    else if (step.kind === "index") body = { kind: "index", obj: body, idx: step.idx, ty: step.ty };
    else body = { kind: "call", fn: body, args: step.args, ty: step.ty, callKind: step.callKind,
      ...(step.builtinId ? { builtinId: step.builtinId } : {}) };
  }
  return body;
}

/** `applyChain` rebuilds a field access without the `isDiscriminant` flag
 *  resolve sets on a direct `x.disc`; restore it when the unwrapped access
 *  is the binder union's discriminant, so the guard feeds discriminant
 *  narrowing. (The single home of a fixup formerly duplicated per rule.) */
export function restoreDiscriminantFlag(unwrapped: TExpr, decls: TypeDecls): void {
  if (unwrapped.kind === "field" &&
      discriminantOf(decls, unwrapped.obj.ty) === unwrapped.field) {
    unwrapped.isDiscriminant = true;
  }
}

// ── In-bounds facts ─────────────────────────────────────────

/** `0 <= idx && idx < arr.length` — the in-bounds guard for an array index. */
export function arrayBoundsCond(arr: TExpr, idx: TExpr): TExpr {
  const len: TExpr = { kind: "field", obj: arr, field: "length", ty: { kind: "int" } };
  const lo: TExpr = { kind: "binop", op: "<=", left: { kind: "num", value: 0, ty: { kind: "int" } }, right: idx, ty: { kind: "bool" } };
  const hi: TExpr = { kind: "binop", op: "<", left: idx, right: len, ty: { kind: "bool" } };
  return { kind: "binop", op: "&&", left: lo, right: hi, ty: { kind: "bool" } };
}

// ── Map-membership facts ────────────────────────────────────

/** Minimal structural equality on the IR shapes we narrow against: var, field
 *  chain, and index (with pure key). Enough to recognize `m[k]` on both sides
 *  of a `k in m ? m[k] : default` ternary. */
export function exprEqual(a: TExpr, b: TExpr): boolean {
  if (a.kind !== b.kind) return false;
  if (a.kind === "var" && b.kind === "var") return a.name === b.name;
  if (a.kind === "field" && b.kind === "field")
    return a.field === b.field && exprEqual(a.obj, b.obj);
  if (a.kind === "index" && b.kind === "index")
    return exprEqual(a.obj, b.obj) && exprEqual(a.idx, b.idx);
  return false;
}

/** Produce a reader-friendly binder hint for `m[k]` when both m and k are
 *  access-path shaped (var / field chain). Falls back to a generic counter
 *  name for computed keys. */
export function binderHintForMapAccess(m: TExpr, k: TExpr, ctx: CondCtx): string {
  const mHint = binderHintFor(m);
  const kHint = binderHintFor(k);
  if (mHint && kHint) {
    // mHint is `_m_val`, kHint is `_k_val` — stitch into `_m_k_val`.
    const mStem = mHint.replace(/_val$/, "");
    const kStem = kHint.replace(/^_/, "").replace(/_val$/, "");
    return freshBinder(ctx, `${mStem}_${kStem}_val`, JSON.stringify(["map", pathParts(m), pathParts(k)]));
  }
  return freshOcBinder(ctx);
}

// ── Variant facts (discriminants and synth array-unions) ────

export interface VariantFact {
  scrutinee: TExpr & { kind: "var" };
  typeName: string;
  variant: string;
}

export interface IsArrayFact {
  scrutinee: TExpr;
  typeName: string;
  variant: "ArrayBranch" | "NonArrayBranch";
}

/** A "narrowable path" is a var or a chain of field accesses rooted at a var
 *  — i.e., pure and structurally addressable, so transforms can substitute
 *  occurrences inside a matched arm without worrying about re-evaluation. */
export function isNarrowablePath(e: TExpr): boolean {
  if (e.kind === "var") return true;
  if (e.kind === "field") return isNarrowablePath(e.obj);
  return false;
}

/** Detect `Array.isArray(<path>)` where `<path>` is a narrowable path whose
 *  type is a synthesized array-union (discriminant `"__isArray__"`). */
export function isArrayFact(call: TExpr, ctx: CondCtx): (IsArrayFact & { variant: "ArrayBranch" }) | null {
  if (call.kind !== "call") return null;
  if (call.fn.kind !== "field" || call.fn.field !== "isArray") return null;
  if (call.fn.obj.kind !== "var" || call.fn.obj.name !== "Array") return null;
  if (call.args.length !== 1) return null;
  const arg = call.args[0];
  if (!isNarrowablePath(arg) || arg.ty.kind !== "user") return null;
  const decl = unionDeclOfTy(ctx.decls, arg.ty);
  if (decl?.discriminant !== "__isArray__") return null;
  return { scrutinee: arg, typeName: arg.ty.name, variant: "ArrayBranch" };
}

/** Detect `typeof <path> === "string"` where `<path>`'s type is a synth array-
 *  union (`U | T[]`) AND its `NonArrayBranch` payload `U` is itself `string`.
 *  The runtime `=== "string"` test matches that branch only when `U` is string —
 *  for any other non-array payload (`number | T[]`, …) it never holds, so we must
 *  NOT narrow. Returns the `NonArrayBranch` variant; the dual of `Array.isArray`. */
export function typeofStringFact(e: TExpr, ctx: CondCtx): (IsArrayFact & { variant: "NonArrayBranch" }) | null {
  if (e.kind !== "binop" || e.op !== "===") return null;
  const tof = e.left.kind === "unop" && e.left.op === "typeof" ? e.left.expr
    : e.right.kind === "unop" && e.right.op === "typeof" ? e.right.expr : null;
  const lit = e.left.kind === "str" ? e.left.value : e.right.kind === "str" ? e.right.value : null;
  if (!tof || lit !== "string") return null;
  if (!isNarrowablePath(tof) || tof.ty.kind !== "user") return null;
  const decl = unionDeclOfTy(ctx.decls, tof.ty);
  if (decl?.discriminant !== "__isArray__") return null;
  const valTy = decl.variants?.find(v => v.name === "NonArrayBranch")?.fields.find(f => f.name === "val")?.type;
  if (valTy?.kind !== "string") return null;   // guard: the non-array branch must actually be `string`
  return { scrutinee: tof, typeName: tof.ty.name, variant: "NonArrayBranch" };
}

/** True if `guard` tests a strict prefix path of `scrutinee` through an
 *  optional/nullish receiver or union discriminant/`in`/`isArray`/`typeof`
 *  check, making it unsafe to hoist `scrutinee` ahead of `guard` in an `&&`
 *  chain (#541). */
function guardsPrefixOfPath(guard: TExpr, scrutinee: TExpr): boolean {
  const parts = pathParts(scrutinee);
  if (!parts || parts.length < 2) return false;
  const prefixes = new Set<string>();
  for (let len = 1; len < parts.length; len++) {
    prefixes.add(parts.slice(0, len).join("."));
  }
  const pathStr = (e: TExpr): string | null => {
    const p = pathParts(e);
    return p ? p.join(".") : null;
  };
  const visit = (e: TExpr): boolean => {
    const p = pathStr(e);
    if (p !== null && prefixes.has(p) && (e.ty.kind === "optional" || e.ty.kind === "nullish")) {
      return true;
    }
    switch (e.kind) {
      case "var": case "num": case "bigint": case "str": case "bool": case "havoc":
      case "lambda": case "forall": case "exists":
        return false;
      case "field":
        if (e.isDiscriminant) {
          const op = pathStr(e.obj);
          if (op !== null && prefixes.has(op)) return true;
        }
        return visit(e.obj);
      case "unop":
        if (e.op === "typeof") {
          const op = pathStr(e.expr);
          if (op !== null && prefixes.has(op)) return true;
        }
        return visit(e.expr);
      case "checkedUnwrap": case "seqDistinct": case "nullishSentinel":
        return visit(e.expr);
      case "binop":
        if (e.op === "in" && e.left.kind === "str") {
          const rp = pathStr(e.right);
          if (rp !== null && prefixes.has(rp)) return true;
        }
        return visit(e.left) || visit(e.right);
      case "call":
        if (e.fn.kind === "field" && e.fn.field === "isArray" &&
            e.fn.obj.kind === "var" && e.fn.obj.name === "Array" && e.args.length === 1) {
          const ap = pathStr(e.args[0]);
          if (ap !== null && prefixes.has(ap)) return true;
        }
        return visit(e.fn) || e.args.some(visit);
      case "index":
        return visit(e.obj) || visit(e.idx);
      case "record":
        return (e.spread !== null && visit(e.spread)) || e.fields.some(f => visit(f.value));
      case "arrayLiteral":
        return e.elems.some(visit);
      case "conditional":
        return visit(e.cond) || visit(e.then) || visit(e.else);
      case "optChain":
        return visit(e.obj) || e.chain.some(c =>
          c.kind === "call" ? c.args.some(visit) : c.kind === "index" ? visit(c.idx) : false);
      case "nullish":
        return visit(e.left) || visit(e.right);
      case "someMatch": {
        const sp = pathStr(e.scrutinee);
        if (sp !== null && prefixes.has(sp)) return true;
        return visit(e.scrutinee) || visit(e.someBody) || visit(e.noneBody);
      }
      case "tagMatch": {
        const sp = pathStr(e.scrutinee);
        if (sp !== null && prefixes.has(sp)) return true;
        return visit(e.scrutinee) || e.cases.some(c => visit(c.body)) || (e.fallthrough !== null && visit(e.fallthrough));
      }
    }
  };
  return visit(guard);
}

/** Leading `Array.isArray(path)` fact of an `&&` chain (positive form only — a
 *  negated `!Array.isArray(...)` would narrow to the wrong variant for then-body
 *  consumers, so those are left to the untouched-conditional path). Never skips
 *  past an earlier conjunct that guards an optional/nullish/union prefix of
 *  `path` (e.g. `next !== undefined && Array.isArray(next.content)`). */
export function leadingIsArray(cond: TExpr, ctx: CondCtx) {
  return extractConjunct(
    cond,
    e => isArrayFact(e, ctx),
    (earlier, candidate) => !guardsPrefixOfPath(earlier, candidate.scrutinee),
  );
}

/** Detect `x.kind === "variant"`, `'key' in x`, or `Array.isArray(x)` (synth
 *  array-union) as a positive discriminant check on a bare-var scrutinee. */
export function variantFact(cond: TExpr, ctx: CondCtx): VariantFact | null {
  // Pattern: x.discriminant === "variant"
  if (cond.kind === "binop" && cond.op === "===" && cond.right.kind === "str" &&
      cond.left.kind === "field" && cond.left.isDiscriminant &&
      cond.left.obj.kind === "var" && cond.left.obj.ty.kind === "user") {
    return { scrutinee: cond.left.obj, typeName: cond.left.obj.ty.name, variant: cond.right.value };
  }
  // Pattern: 'key' in x — narrows x to the unique variant containing `key`.
  if (cond.kind === "binop" && cond.op === "in" &&
      cond.left.kind === "str" && cond.right.kind === "var" &&
      cond.right.ty.kind === "user") {
    const key = cond.left.value;
    const typeName = cond.right.ty.name;
    const decl = unionDeclOfTy(ctx.decls, cond.right.ty);
    if (decl?.variants) {
      const matches = decl.variants.filter(v => v.fields.some(f => f.name === key));
      if (matches.length === 1) {
        return { scrutinee: cond.right, typeName, variant: matches[0].name };
      }
    }
  }
  // Pattern: Array.isArray(x) — narrows x to the ArrayBranch variant of a
  // synthesized array-union (discriminant "__isArray__"). Statement-level
  // discriminant chains (`if (Array.isArray(x)) {...} else if (...)`) still
  // require a bare-var scrutinee since the existing var-name-keyed
  // replacement machinery in transform.ts only handles that shape; path
  // scrutinees (e.g. `m.content`) are handled exclusively by the
  // conditional/expression tagMatch drivers.
  const arrCheck = isArrayFact(cond, ctx);
  if (arrCheck && arrCheck.scrutinee.kind === "var") {
    return { scrutinee: arrCheck.scrutinee, typeName: arrCheck.typeName, variant: arrCheck.variant };
  }
  return null;
}

/** Detect `x.kind !== "variant"` (negative discriminant check) or
 *  `!Array.isArray(x)` (synth array-union, narrows to NonArrayBranch). */
export function negVariantFact(cond: TExpr, ctx: CondCtx): VariantFact | null {
  if (cond.kind === "binop" && cond.op === "!==" && cond.right.kind === "str" &&
      cond.left.kind === "field" && cond.left.isDiscriminant &&
      cond.left.obj.kind === "var" && cond.left.obj.ty.kind === "user") {
    return { scrutinee: cond.left.obj, typeName: cond.left.obj.ty.name, variant: cond.right.value };
  }
  // Pattern: !Array.isArray(x) — narrows x to the NonArrayBranch variant.
  // Same var-scrutinee restriction as variantFact.
  if (cond.kind === "unop" && cond.op === "!") {
    const arrCheck = isArrayFact(cond.expr, ctx);
    if (arrCheck && arrCheck.scrutinee.kind === "var") {
      return { scrutinee: arrCheck.scrutinee, typeName: arrCheck.typeName, variant: "NonArrayBranch" };
    }
  }
  return null;
}

// ── Materializers ───────────────────────────────────────────

/** Reify a presence fact in statement position: the falsy gate (for
 *  truthiness checks over falsy-capable inners) tests the bound value inside
 *  the Some arm, routing falsy inners to `none`. */
export function presentMatchStmts(f: PresentFact, some: TStmt[], none: TStmt[], ctx: CondCtx): TStmt {
  f = bindPresentFact(f, ctx);
  return {
    kind: "someMatch",
    scrutinee: f.scrutinee, binderTy: f.innerTy,
    binder: f.binder,
    someBody: canBeFalsy(f, ctx) ? [{ kind: "if", cond: bound(f), then: some, else: none }] : some,
    noneBody: none,
  };
}

/** Reify a presence fact in expression position; same falsy gate. */
export function presentMatchExpr(f: PresentFact, some: TExpr, none: TExpr, ty: Ty, ctx: CondCtx): TExpr {
  f = bindPresentFact(f, ctx);
  return {
    kind: "someMatch",
    scrutinee: f.scrutinee, binderTy: f.innerTy,
    binder: f.binder,
    someBody: canBeFalsy(f, ctx) ? { kind: "conditional", cond: bound(f), then: some, else: none, ty } : some,
    noneBody: none,
    ty,
  };
}
