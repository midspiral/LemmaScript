/**
 * flow-facts — flow-sensitive narrowing state for `resolve` (DESIGN_LS_IN_LS.md §4, §6.1).
 *
 * One module owns the flow-sensitive fact domain tracked during type resolution:
 *   - `vars`: narrowed types for bare variables (only active refinements;
 *     declared storage types live in `resolve`'s lexical `Env`, so deleting an
 *     entry from `vars` widens the variable back to its declared type).
 *   - `paths`: narrowed types and/or union variants for pure access paths
 *     (`a.b.c`, and pure indexed paths `rs[i].v` in spec contexts).
 *   - `indices`: `k in m` map-membership facts on pure access paths.
 *
 * Every fact kind moves through the same four pure operations, so adding a new
 * kind of fact updates all four behaviors in one place:
 *   - `assume(state, cond, truth, ctx)`: add facts established when `cond`
 *     evaluates to `truth` (`&&` chains when true; `||` chains when false).
 *   - `invalidate(state, stmts, extraExpr?, opts?)`: drop facts that may be
 *     falsified by assignments or map `delete`/`clear` calls in `stmts` / `extraExpr`.
 *   - `join(a, b)` / `joinAll(exits)`: semilattice merge of branch exits
 *     (`FlowExit = FlowState | "terminated"`), keeping facts that agree across
 *     all reachable branches. Used uniformly by `if`/`else` and `switch`.
 *   - `leaveScope(state, names)`: drop facts mentioning bindings that are
 *     leaving scope (block locals, loop variables, lambda/quantifier binders).
 *
 * State is explicit and immutable (§6.1): no module-level state; every
 * operation takes a `FlowState` and returns a new `FlowState` (sharing
 * structure unchanged when nothing changed). Condition semantics are delegated
 * to `condition-facts.ts` so `resolve` and `narrow` stay in lockstep.
 */

import type { RawChainStep, RawExpr, RawStmt } from "./rawir.js";
import { forEachRawExprChild, walkRawStmts } from "./rawir.js";
import type { TExpr, Ty } from "./typedir.js";
import { tyEqual } from "./typedir.js";
import type { TypeDeclInfo } from "./types.js";
import { declOf, declOfDotted, tyBaseName, remainingVariant } from "./typedecls.js";
import { parseSpecType } from "./spec-type.js";
import { isMutatingMethodName, isResizingMethodName, isKeyRemovingMethodName } from "./builtins.js";
import {
  presentFact,
  pureIndexKey,
  variantFact,
  isArrayFact,
  typeofStringFact,
  excludesUndefined,
} from "./condition-facts.js";

// ── Access paths ─────────────────────────────────────────────

/** One step of a pure access path: a field projection or a pure subscript. */
export type PathStep =
  | { kind: "field"; name: string }
  | { kind: "index"; key: string; vars: string[] };

/** Pure access path — a chain of field accesses (and optionally pure index
 *  subscripts, when `allowIndex` is true) rooted at a variable.
 *  E.g. `a.b.c` → `{ rootVar: "a", steps: [field("b"), field("c")] }`.
 *  `rs[i].version` → `{ rootVar: "rs", steps: [index(i), field("version")] }`. */
export interface AccessPath {
  rootVar: string;
  steps: PathStep[];
}

/** Collect every variable referenced by `p` (its root plus any index vars). */
export function accessPathVars(p: AccessPath): Set<string> {
  const vars = new Set<string>([p.rootVar]);
  for (const s of p.steps) {
    if (s.kind === "index") {
      for (const v of s.vars) vars.add(v);
    }
  }
  return vars;
}

export function extendAccessPathField(base: AccessPath | null, name: string): AccessPath | null {
  return base ? { rootVar: base.rootVar, steps: [...base.steps, { kind: "field", name }] } : null;
}

export function extendAccessPathIndex(base: AccessPath | null, idx: TExpr): AccessPath | null {
  if (!base) return null;
  const k = pureIndexKey(idx);
  return k ? { rootVar: base.rootVar, steps: [...base.steps, { kind: "index", key: JSON.stringify(k.key), vars: k.vars }] } : null;
}

export function accessPathsEqual(a: AccessPath, b: AccessPath): boolean {
  if (a.rootVar !== b.rootVar || a.steps.length !== b.steps.length) return false;
  return a.steps.every((s, i) => {
    const t = b.steps[i]!;
    if (s.kind !== t.kind) return false;
    return s.kind === "field"
      ? s.name === (t as Extract<PathStep, { kind: "field" }>).name
      : s.key === (t as Extract<PathStep, { kind: "index" }>).key;
  });
}

/** TExpr → AccessPath. When `allowIndex` is true, also accepts pure index
 *  subscripts (`rs[0].version`, `xs[i]`, `grid[i][j]`) for optional/nullish
 *  path narrowing lowered via checked reads. */
export function asTExprAccessPath(e: TExpr, allowIndex = false): AccessPath | null {
  if (e.kind === "var") return { rootVar: e.name, steps: [] };
  if (e.kind === "checkedUnwrap") return asTExprAccessPath(e.expr, allowIndex);
  if (e.kind === "field") {
    return extendAccessPathField(asTExprAccessPath(e.obj, allowIndex), e.field);
  }
  if (allowIndex && e.kind === "index") {
    return extendAccessPathIndex(asTExprAccessPath(e.obj, true), e.idx);
  }
  return null;
}

/** True when `npPath` is at or below dotted `target` (e.g. target `"b.count"`
 *  invalidates `b.count` and `b.count.x`, but preserves `b` itself). */
export function pathAtOrBelowTarget(npPath: AccessPath, target: string): boolean {
  const parts = target.split(".");
  if (npPath.rootVar !== parts[0]) return false;
  const targetFields = parts.slice(1);
  if (npPath.steps.length < targetFields.length) return false;
  return targetFields.every((f, i) => {
    const step = npPath.steps[i]!;
    return step.kind === "field" && step.name === f;
  });
}

// ── State types ──────────────────────────────────────────────

/** Flow-narrowed type (and optional union variant) for a pure access path. */
export interface NarrowedPath {
  path: AccessPath;
  narrowedTy: Ty;
  variant?: string;
}

/** A `k in m` atom known to hold in the current scope. Both sides are pure
 *  access paths so lookups can compare by path equality. Produced by function
 *  requires, enclosing `if (k in m)` guards, `//@ assert k in m`, and loop
 *  invariants; consumed by map-index resolution to yield `V` instead of
 *  `Option<V>`. */
export interface NarrowedIndex {
  obj: AccessPath;
  idx: AccessPath;
}

/** Flow-sensitive narrowing state carried forward through a block. */
export interface FlowState {
  readonly vars: ReadonlyMap<string, Ty>;
  readonly paths: readonly NarrowedPath[];
  readonly indices: readonly NarrowedIndex[];
}

/** Exit state of a block: either reachable with `FlowState`, or `"terminated"`
 *  (exited via `return`, `throw`, `break`, or `continue`). `"terminated"` is
 *  the bottom element (identity) of `join`. */
export type FlowExit = FlowState | "terminated";

/** Read-only context required by condition analysis (`assume`, `assumeVariant`). */
export interface FlowCtx {
  readonly typeDecls: TypeDeclInfo[];
  readonly typeParams: ReadonlySet<string>;
  readonly inSpec: boolean;
  /** Map an emitted/hygienic variable name back to its lexical binding name
   *  in `Env`, so `vars` always keys refinements by lexical binding name. */
  readonly canonicalVar?: (name: string) => string;
}

/** Options for `invalidate`. */
export interface InvalidateOpts {
  /** True when writing `root.field` overwrites a discriminated union's
   *  discriminant field (invalidating all narrowings rooted at `root`). */
  readonly isDiscriminantWrite?: (root: string, field: string) => boolean;
}

export const EMPTY_FLOW: FlowState = {
  vars: new Map(),
  paths: [],
  indices: [],
};

// ── Queries & targeted updates ───────────────────────────────

/** Current flow-narrowed type of bare variable `name`, or undefined if unnarrowed. */
export function lookupVarFlow(state: FlowState, name: string): Ty | undefined {
  return state.vars.get(name);
}

/** Innermost narrowed type recorded for `path`, or undefined. */
export function lookupPathTy(state: FlowState, path: AccessPath): Ty | undefined {
  for (let i = state.paths.length - 1; i >= 0; i--) {
    if (accessPathsEqual(state.paths[i]!.path, path)) return state.paths[i]!.narrowedTy;
  }
  return undefined;
}

/** Innermost narrowed union variant recorded for `path`, or undefined. */
export function lookupPathVariant(state: FlowState, path: AccessPath): string | undefined {
  for (let i = state.paths.length - 1; i >= 0; i--) {
    const cand = state.paths[i]!;
    if (cand.variant && accessPathsEqual(cand.path, path)) return cand.variant;
  }
  return undefined;
}

/** True when `idx in obj` is known to hold in `state`. */
export function hasNarrowedIndex(state: FlowState, obj: AccessPath, idx: AccessPath): boolean {
  return state.indices.some(e => accessPathsEqual(e.obj, obj) && accessPathsEqual(e.idx, idx));
}

/** Record a narrowed flow type for bare variable `name`. */
export function refineVar(state: FlowState, name: string, ty: Ty, canonicalVar?: (n: string) => string): FlowState {
  const key = canonicalVar ? canonicalVar(name) : name;
  const cur = state.vars.get(key);
  if (cur && tyEqual(cur, ty)) return state;
  const vars = new Map(state.vars);
  vars.set(key, ty);
  return { ...state, vars };
}

/** Append a path narrowing to `state`. */
export function addPath(state: FlowState, np: NarrowedPath): FlowState {
  return { ...state, paths: [...state.paths, np] };
}

/** Deduplicate and append `k in m` atoms to `state`. */
export function addInAtoms(state: FlowState, atoms: readonly NarrowedIndex[]): FlowState {
  if (atoms.length === 0) return state;
  const added: NarrowedIndex[] = [];
  for (const a of atoms) {
    if (!state.indices.some(e => accessPathsEqual(e.obj, a.obj) && accessPathsEqual(e.idx, a.idx)) &&
        !added.some(e => accessPathsEqual(e.obj, a.obj) && accessPathsEqual(e.idx, a.idx))) {
      added.push(a);
    }
  }
  if (added.length === 0) return state;
  return { ...state, indices: [...state.indices, ...added] };
}

/** Find the synth array-union TypeDecl named `name` (discriminant `__isArray__`). */
export function findSynthArrayUnion(name: string, typeDecls: readonly TypeDeclInfo[]): TypeDeclInfo | null {
  const decl = declOf(typeDecls, name);
  if (decl?.kind === "discriminated-union" && decl.discriminant === "__isArray__") return decl;
  return null;
}

/** Return the payload type of `variant` on a synth array-union (`__isArray__`),
 *  or null for non-synth types. */
export function synthVariantPayloadTy(ty: Ty, variant: string, typeDecls: readonly TypeDeclInfo[]): Ty | null {
  if (ty.kind !== "user") return null;
  const decl = findSynthArrayUnion(ty.name, typeDecls);
  const f = decl?.variants?.find(v => v.name === variant)?.fields[0];
  return f ? (f.type ?? parseSpecType(f.tsType)) : null;
}

/** Narrow a pure access path to a union variant in `state`. For synth
 *  array-unions (`__isArray__`), also narrows the path's flow type to the
 *  branch's payload type so array/string methods and checked projections fire
 *  uniformly. */
export function assumeVariant(
  state: FlowState,
  path: AccessPath,
  unionTy: Ty,
  variant: string,
  ctx: Pick<FlowCtx, "typeDecls" | "canonicalVar">,
): FlowState {
  const payload = synthVariantPayloadTy(unionTy, variant, ctx.typeDecls);
  if (payload) {
    let next = addPath(state, { path, narrowedTy: payload, variant });
    if (path.steps.length === 0) {
      next = refineVar(next, path.rootVar, payload, ctx.canonicalVar);
    }
    return next;
  }
  return addPath(state, { path, narrowedTy: unionTy, variant });
}

// ── Condition fact extraction ────────────────────────────────

/** Walk `e` collecting top-level `k in m` atoms where both sides are pure
 *  access paths and the right side is map-typed. Descends through `&&` only.
 *  Does NOT descend into `==>`, `||`, negation, `forall`, or `exists` — in
 *  those positions an atom is only conditionally known (or a premise, not a
 *  conclusion), so treating it as always-true in the enclosing scope would
 *  be unsound. */
export function extractInAtoms(e: TExpr): NarrowedIndex[] {
  if (e.kind === "binop" && e.op === "in" && e.right.ty.kind === "map") {
    const obj = asTExprAccessPath(e.right);
    const idx = asTExprAccessPath(e.left);
    if (obj && idx) return [{ obj, idx }];
    return [];
  }
  if (e.kind === "binop" && e.op === "&&") {
    return [...extractInAtoms(e.left), ...extractInAtoms(e.right)];
  }
  return [];
}

/** Extract `k in m` atoms that hold when `e` is *false* (currently strips an
 *  outer `!` and delegates to `extractInAtoms`, covering `if (!(k in m)) ...`). */
function extractInAtomsNegated(e: TExpr): NarrowedIndex[] {
  if (e.kind === "unop" && e.op === "!") return extractInAtoms(e.expr);
  return [];
}

/** Variant guaranteed by a discriminant comparison (`path.kind === "lit"` or
 *  `!== "lit"`, either operand order, with optional `!`) when `cond` evaluates
 *  to `truth`. Exclusions narrow only when exactly one union variant remains. */
function discriminantVariantWhen(cond: TExpr, truth: boolean, ctx: FlowCtx): NarrowedPath | null {
  if (cond.kind === "unop" && cond.op === "!") return discriminantVariantWhen(cond.expr, !truth, ctx);
  if (cond.kind !== "binop" || (cond.op !== "===" && cond.op !== "!==")) return null;
  const field = cond.left.kind === "field" ? cond.left : cond.right.kind === "field" ? cond.right : null;
  const label = cond.left.kind === "str" ? cond.left : cond.right.kind === "str" ? cond.right : null;
  if (!field?.isDiscriminant || !label || field.obj.ty.kind !== "user") return null;
  const path = asTExprAccessPath(field.obj);
  if (!path) return null;
  const matches = truth === (cond.op === "===");
  if (matches) return { path, narrowedTy: field.obj.ty, variant: label.value };
  const decl = declOfDotted(ctx.typeDecls, tyBaseName(field.obj.ty.name));
  const rem = decl?.discriminant === field.field ? remainingVariant(decl, [label.value]) : undefined;
  return rem ? { path, narrowedTy: field.obj.ty, variant: rem.name } : null;
}

/** Synth array-union branch guaranteed by `Array.isArray(path)`, `!Array.isArray(path)`,
 *  or `typeof path === "string"` when `cond` evaluates to `truth`. */
function synthVariantWhen(
  cond: TExpr,
  truth: boolean,
  ctx: FlowCtx,
): { path: AccessPath; unionTy: Ty; variant: "ArrayBranch" | "NonArrayBranch" } | null {
  if (cond.kind === "unop" && cond.op === "!") return synthVariantWhen(cond.expr, !truth, ctx);
  const condCtx = { decls: ctx.typeDecls, oc: { n: 0 } };
  const arr = isArrayFact(cond, condCtx);
  if (arr) {
    const path = asTExprAccessPath(arr.scrutinee);
    if (!path) return null;
    return { path, unionTy: arr.scrutinee.ty, variant: truth ? "ArrayBranch" : "NonArrayBranch" };
  }
  const tof = typeofStringFact(cond, condCtx);
  if (tof) {
    const path = asTExprAccessPath(tof.scrutinee);
    if (!path) return null;
    return { path, unionTy: tof.scrutinee.ty, variant: truth ? "NonArrayBranch" : "ArrayBranch" };
  }
  return null;
}

/** Optional-chain patterns whose *falsity* guarantees the receiver `obj` is
 *  present (`b?.tag !== 1`, `!b?.flag`, `b?.tag === undefined`, #354). */
function optChainPresentWhenFalse(cond: TExpr, ctx: FlowCtx): NarrowedPath | null {
  if (cond.kind === "binop" && cond.op === "!==") {
    const [ocSide, otherSide] = cond.left.kind === "optChain"
      ? [cond.left, cond.right]
      : cond.right.kind === "optChain"
        ? [cond.right, cond.left]
        : [null, null];
    if (ocSide && otherSide && excludesUndefined(otherSide, ctx.typeDecls, ctx.typeParams) &&
        ocSide.obj.ty.kind === "optional") {
      const path = asTExprAccessPath(ocSide.obj);
      if (path) return { path, narrowedTy: ocSide.obj.ty.inner };
    }
  }
  if (cond.kind === "unop" && cond.op === "!" &&
      cond.expr.kind === "optChain" && cond.expr.obj.ty.kind === "optional") {
    const path = asTExprAccessPath(cond.expr.obj);
    if (path) return { path, narrowedTy: cond.expr.obj.ty.inner };
  }
  if (cond.kind === "binop" && cond.op === "===") {
    const [ocSide, otherSide] = cond.left.kind === "optChain"
      ? [cond.left, cond.right]
      : cond.right.kind === "optChain"
        ? [cond.right, cond.left]
        : [null, null];
    if (ocSide && otherSide && otherSide.kind === "var" && otherSide.name === "undefined" &&
        ocSide.obj.ty.kind === "optional") {
      const path = asTExprAccessPath(ocSide.obj);
      if (path) return { path, narrowedTy: ocSide.obj.ty.inner };
    }
  }
  return null;
}

// ── Operation 1: assume ──────────────────────────────────────

/** Add all flow facts established when resolved `cond` evaluates to `truth`.
 *  - `truth === true`: walks `&&` chains left-to-right (then-branches, `&&` /
 *    `==>` right-hand sides, `while` bodies, `resolveSpecs` clauses).
 *  - `truth === false`: walks `||` chains via De Morgan (`!(A || B) ≡ !A && !B`)
 *    (else-branches, `||` right-hand sides, implicit fallthrough after a
 *    terminating `then`-branch). */
export function assume(state: FlowState, cond: TExpr, truth: boolean, ctx: FlowCtx): FlowState {
  if (truth) return assumeTrue(state, cond, ctx);
  return assumeFalse(state, cond, ctx);
}

function assumeTrue(state: FlowState, cond: TExpr, ctx: FlowCtx): FlowState {
  if (cond.kind === "binop" && cond.op === "&&") {
    return assumeTrue(assumeTrue(state, cond.left, ctx), cond.right, ctx);
  }
  let next = addInAtoms(state, extractInAtoms(cond));

  const f = presentFact(cond);
  if (f && !f.negated) {
    if (f.scrutinee.kind === "var") {
      return refineVar(next, f.scrutinee.name, f.innerTy, ctx.canonicalVar);
    }
    const path = asTExprAccessPath(f.scrutinee, ctx.inSpec);
    return path ? addPath(next, { path, narrowedTy: f.innerTy }) : next;
  }

  // Bare optional chain in truthy position (`opt?.startsWith(p)`, `opt?.flag`):
  // when `opt` is absent the chain evaluates to `undefined` (falsy).
  if (cond.kind === "optChain" && cond.obj.ty.kind === "optional" && !cond.obj.ty.fromNullish) {
    if (cond.obj.kind === "var") {
      return refineVar(next, cond.obj.name, cond.obj.ty.inner, ctx.canonicalVar);
    }
    const path = asTExprAccessPath(cond.obj, ctx.inSpec);
    return path ? addPath(next, { path, narrowedTy: cond.obj.ty.inner }) : next;
  }

  const dv = discriminantVariantWhen(cond, true, ctx);
  if (dv) return addPath(next, dv);

  const sv = synthVariantWhen(cond, true, ctx);
  if (sv) return assumeVariant(next, sv.path, sv.unionTy, sv.variant, ctx);

  const vf = variantFact(cond, { decls: ctx.typeDecls, oc: { n: 0 } });
  if (vf) {
    const path = asTExprAccessPath(vf.scrutinee);
    if (path) next = assumeVariant(next, path, vf.scrutinee.ty, vf.variant, ctx);
  }
  return next;
}

function assumeFalse(state: FlowState, cond: TExpr, ctx: FlowCtx): FlowState {
  if (cond.kind === "binop" && cond.op === "||") {
    return assumeFalse(assumeFalse(state, cond.left, ctx), cond.right, ctx);
  }
  let next = addInAtoms(state, extractInAtomsNegated(cond));

  const f = presentFact(cond);
  if (f && f.negated) {
    if (f.scrutinee.kind === "var") {
      next = refineVar(next, f.scrutinee.name, f.innerTy, ctx.canonicalVar);
    } else if (f.scrutinee.kind === "field" || (ctx.inSpec && f.scrutinee.kind === "index")) {
      const path = asTExprAccessPath(f.scrutinee, ctx.inSpec);
      if (path) next = addPath(next, { path, narrowedTy: f.innerTy });
    }
  }

  const oc = optChainPresentWhenFalse(cond, ctx);
  if (oc) {
    if (oc.path.steps.length === 0) {
      next = refineVar(next, oc.path.rootVar, oc.narrowedTy, ctx.canonicalVar);
    } else {
      next = addPath(next, oc);
    }
  }

  const dv = discriminantVariantWhen(cond, false, ctx);
  if (dv) next = addPath(next, dv);

  const sv = synthVariantWhen(cond, false, ctx);
  if (sv) next = assumeVariant(next, sv.path, sv.unionTy, sv.variant, ctx);

  return next;
}

// ── Operation 2: invalidate ──────────────────────────────────

/** Dotted/bare spelling of a raw expression chain, when statically named. */
export function rawCalleeName(e: RawExpr): string | null {
  if (e.kind === "var") return e.name;
  if (e.kind === "field") {
    const obj = rawCalleeName(e.obj);
    return obj ? `${obj}.${e.field}` : null;
  }
  return null;
}

/** Root identifier of a raw field chain, when statically named. */
export function rawCalleeRoot(e: RawExpr): string | null {
  if (e.kind === "var") return e.name;
  if (e.kind === "field") return rawCalleeRoot(e.obj);
  return null;
}

/** Drop every flow fact in `state` (variable refinements, path narrowings, and
 *  `k in m` atoms) that may be falsified by assignments, ghost assignments, or
 *  mutating collection calls anywhere in `stmts` or `extraExpr`.
 *  - Whole-variable writes (`x = ...`) clear `vars[x]`, drop all `paths`
 *    referencing `x`, and drop all `indices` mentioning `x`.
 *  - Dotted writes (`a.b = ...`) preserve `vars[a]` and parent union variants
 *    on `a`, dropping only `paths` and `indices` at or below `a.b` (unless
 *    `opts.isDiscriminantWrite(a, b)` reports a union discriminant write,
 *    which invalidates all narrowings on `a`).
 *  - Key-removing collection calls (`delete`, `clear`, skipping `nonMutating`
 *    synthetic copies) drop `indices` whose map `obj` matches the receiver.
 *  - In-place mutating collection calls (`BUILTINS` with `mutates`, including
 *    `sort`) drop `paths` strictly below the receiver (`xs[0]`, `box.xs[0]`)
 *    while preserving presence/variant narrowings on the receiver itself
 *    (`box.xs`).
 *  - Size-changing collection calls (`BUILTINS` with `mutates: "size" | "keys"`,
 *    e.g. `push`, `pop`, `splice`, `set`, `add`, `delete`) additionally drop
 *    `indices` whose key touches the receiver (`xs.length in m`, `s.size in m`),
 *    keeping length facts across length-preserving calls (`sort`) and ignoring
 *    fresh-copy receivers (`[...xs].sort()`). */
export function invalidate(
  state: FlowState,
  stmts: readonly RawStmt[],
  extraExpr?: RawExpr,
  opts?: InvalidateOpts,
): FlowState {
  if (state.vars.size === 0 && state.paths.length === 0 && state.indices.length === 0) {
    return state;
  }
  const wholeRoots = new Set<string>();
  const dottedTargets = new Set<string>();
  const mapWholeRoots = new Set<string>();
  const mapDottedTargets = new Set<string>();
  const mutWholeRoots = new Set<string>();
  const mutDottedTargets = new Set<string>();
  const resizeWholeRoots = new Set<string>();
  const resizeDottedTargets = new Set<string>();

  const unwrapNonNull = (e: RawExpr): RawExpr => {
    while (e.kind === "nonNull") e = e.expr;
    return e;
  };

  // Reconstruct the receiver expression for the first `len` steps of an `optChain`.
  const chainPrefix = (obj: RawExpr, chain: readonly RawChainStep[], len: number): RawExpr => {
    let cur = obj;
    for (let j = 0; j < len; j++) {
      const step = chain[j]!;
      if (step.kind === "field") cur = { kind: "field", obj: cur, field: step.name };
      else if (step.kind === "index") cur = { kind: "index", obj: cur, idx: step.idx };
      else cur = { kind: "call", fn: cur, args: step.args };
    }
    return cur;
  };

  // Static dotted spelling (`a.b`) through transparent `!` assertions and `?.` chains.
  const staticPath = (e: RawExpr): string | null => {
    const cur = unwrapNonNull(e);
    if (cur.kind === "var") return cur.name;
    if (cur.kind === "field") {
      const obj = staticPath(cur.obj);
      return obj ? `${obj}.${cur.field}` : null;
    }
    if (cur.kind === "optChain") {
      return staticPath(chainPrefix(cur.obj, cur.chain, cur.chain.length));
    }
    return null;
  };

  // Record mutated target(s) of a receiver expression:
  // - Pure var/field chains (through `!` and `?.`) → exact root or dotted target.
  // - Branching receivers (`c ? m1 : m2`, `m1 ?? m2`, `m1 && m2`) → both sides.
  // - Chained mutators (`m.set(...).delete(...)`) and subscripted receivers
  //   (`grid[i].pop()`) → underlying object/root var.
  // - Fresh-value receivers (`[...xs].sort()`, `xs.slice().push(...)`) → ignored.
  const recordTarget = (recv: RawExpr, roots: Set<string>, dotted: Set<string>): void => {
    const cur = unwrapNonNull(recv);
    const name = staticPath(cur);
    if (name) {
      if (name.includes(".")) dotted.add(name);
      else roots.add(name);
      return;
    }
    if (cur.kind === "conditional") {
      recordTarget(cur.then, roots, dotted);
      recordTarget(cur.else, roots, dotted);
      return;
    }
    if (cur.kind === "nullish" || (cur.kind === "binop" && (cur.op === "&&" || cur.op === "||"))) {
      recordTarget(cur.left, roots, dotted);
      recordTarget(cur.right, roots, dotted);
      return;
    }
    if (cur.kind === "optChain") {
      recordTarget(chainPrefix(cur.obj, cur.chain, cur.chain.length), roots, dotted);
      return;
    }
    if (cur.kind === "call" && !cur.nonMutating) {
      const fn = unwrapNonNull(cur.fn);
      if (fn.kind === "field" && isMutatingMethodName(fn.field)) {
        recordTarget(fn.obj, roots, dotted);
      }
      return;
    }
    let root: RawExpr = cur;
    while (root.kind === "field" || root.kind === "index" || root.kind === "nonNull") {
      root = root.kind === "nonNull" ? root.expr : root.obj;
    }
    if (root.kind === "var") roots.add(root.name);
  };

  const recordMethodCall = (recv: RawExpr, method: string): void => {
    if (isKeyRemovingMethodName(method)) recordTarget(recv, mapWholeRoots, mapDottedTargets);
    if (isMutatingMethodName(method)) recordTarget(recv, mutWholeRoots, mutDottedTargets);
    if (isResizingMethodName(method)) recordTarget(recv, resizeWholeRoots, resizeDottedTargets);
  };

  const recordCalleeCall = (rawFn: RawExpr): void => {
    const fn = unwrapNonNull(rawFn);
    if (fn.kind === "field") {
      recordMethodCall(fn.obj, fn.field);
    } else if (fn.kind === "optChain" && fn.chain.length > 0) {
      const last = fn.chain[fn.chain.length - 1]!;
      if (last.kind === "field") {
        recordMethodCall(chainPrefix(fn.obj, fn.chain, fn.chain.length - 1), last.name);
      }
    }
  };

  const visitExpr = (e: RawExpr): void => {
    if (e.kind === "call" && !e.nonMutating) {
      recordCalleeCall(e.fn);
    } else if (e.kind === "optChain") {
      for (let i = 0; i < e.chain.length; i++) {
        const st = e.chain[i]!;
        if (st.kind !== "call") continue;
        if (i === 0) {
          recordCalleeCall(e.obj);
        } else {
          const prev = e.chain[i - 1]!;
          if (prev.kind === "field") {
            recordMethodCall(chainPrefix(e.obj, e.chain, i - 1), prev.name);
          }
        }
      }
    }
  };

  walkRawStmts(stmts, s => {
    if (s.kind === "assign" || s.kind === "ghostAssign") {
      if (s.target.includes(".")) {
        const parts = s.target.split(".");
        if (parts.length === 2 && opts?.isDiscriminantWrite?.(parts[0]!, parts[1]!)) {
          wholeRoots.add(parts[0]!);
        } else {
          dottedTargets.add(s.target);
        }
      } else {
        wholeRoots.add(s.target);
      }
    }
  }, visitExpr);

  if (extraExpr) {
    const walkExtra = (e: RawExpr): void => {
      visitExpr(e);
      forEachRawExprChild(e, walkExtra);
    };
    walkExtra(extraExpr);
  }

  if (wholeRoots.size === 0 && dottedTargets.size === 0 &&
      mapWholeRoots.size === 0 && mapDottedTargets.size === 0 &&
      mutWholeRoots.size === 0 && mutDottedTargets.size === 0) {
    return state;
  }

  const hitsTarget = (p: AccessPath, roots: Set<string>, dotted: Set<string>): boolean => {
    for (const v of accessPathVars(p)) if (roots.has(v)) return true;
    for (const dt of dotted) if (pathAtOrBelowTarget(p, dt)) return true;
    return false;
  };
  const strictlyBelowMutated = (p: AccessPath): boolean => {
    if (mutWholeRoots.has(p.rootVar) && p.steps.length > 0) return true;
    for (const s of p.steps) {
      if (s.kind === "index" && s.vars.some(v => mutWholeRoots.has(v))) return true;
    }
    for (const dt of mutDottedTargets) {
      if (pathAtOrBelowTarget(p, dt) && p.steps.length > dt.split(".").length - 1) return true;
    }
    return false;
  };

  // 1. vars: drop whole-variable assignments.
  let varsChanged = false;
  for (const root of wholeRoots) {
    if (state.vars.has(root)) { varsChanged = true; break; }
  }
  const vars = varsChanged ? new Map(state.vars) : state.vars;
  if (varsChanged) {
    for (const root of wholeRoots) (vars as Map<string, Ty>).delete(root);
  }

  // 2. paths: drop paths touching assigned targets or strictly below mutated collections.
  const paths = state.paths.length === 0 ? state.paths : state.paths.filter(np =>
    !hitsTarget(np.path, wholeRoots, dottedTargets) &&
    !strictlyBelowMutated(np.path));

  // 3. indices: drop `k in m` atoms touching any assigned target, a key-removing
  //    mutation on `m`, a collection mutation strictly above `m`, or any resizing
  //    mutation on `k` (e.g. `xs.length` or `xs`).
  const indices = state.indices.length === 0 ? state.indices : state.indices.filter(ni =>
    !hitsTarget(ni.obj, wholeRoots, dottedTargets) &&
    !hitsTarget(ni.idx, wholeRoots, dottedTargets) &&
    !hitsTarget(ni.obj, mapWholeRoots, mapDottedTargets) &&
    !strictlyBelowMutated(ni.obj) &&
    !hitsTarget(ni.idx, resizeWholeRoots, resizeDottedTargets));

  return { vars, paths, indices };
}

/** True if `stmts` contains a `break` targeting the immediately enclosing loop
 *  (stopping at nested loops/switches whose `break` targets the inner construct). */
export function hasDirectBreak(stmts: readonly RawStmt[]): boolean {
  for (const st of stmts) {
    if (st.kind === "break") return true;
    if (st.kind === "if" && (hasDirectBreak(st.then) || hasDirectBreak(st.else))) return true;
  }
  return false;
}

// ── Operation 3: join ────────────────────────────────────────

function latestNarrowedPath(
  paths: readonly NarrowedPath[],
  target: AccessPath,
  requireVariant?: boolean,
): NarrowedPath | undefined {
  for (let i = paths.length - 1; i >= 0; i--) {
    const cand = paths[i]!;
    if (!accessPathsEqual(cand.path, target)) continue;
    if (requireVariant === true && !cand.variant) continue;
    if (requireVariant === false && cand.variant) continue;
    return cand;
  }
  return undefined;
}

/** The refinement both sides satisfy: equal types, or `T | undefined` / `T | null`
 *  when one side is `T` (preserving partial `Nullish<T>` narrowing). */
function weakerTy(a: Ty, b: Ty): Ty | null {
  if (tyEqual(a, b)) return a;
  if (a.kind === "optional" && tyEqual(a.inner, b)) return a;
  if (b.kind === "optional" && tyEqual(b.inner, a)) return b;
  return null;
}

function joinNarrowedPaths(aPaths: readonly NarrowedPath[], bPaths: readonly NarrowedPath[]): NarrowedPath[] {
  if (aPaths.length === 0 || bPaths.length === 0) return [];
  const seen: AccessPath[] = [];
  const joined: NarrowedPath[] = [];
  for (const np of aPaths) {
    if (seen.some(p => accessPathsEqual(p, np.path))) continue;
    seen.push(np.path);
    // Join presence and variant facts independently, presence first, so `join`
    // stays associative when identical variants later join with a different variant.
    const na = latestNarrowedPath(aPaths, np.path, false);
    const nb = latestNarrowedPath(bPaths, np.path, false);
    const weakNonVar = na && nb ? weakerTy(na.narrowedTy, nb.narrowedTy) : null;
    if (weakNonVar) joined.push({ path: np.path, narrowedTy: weakNonVar });

    const va = latestNarrowedPath(aPaths, np.path, true);
    const vb = latestNarrowedPath(bPaths, np.path, true);
    if (va && vb && va.variant === vb.variant) {
      const weakVar = weakerTy(va.narrowedTy, vb.narrowedTy);
      if (weakVar) joined.push({ path: np.path, narrowedTy: weakVar, variant: va.variant });
    }
  }
  return joined;
}

function joinNarrowedIndices(aIndices: readonly NarrowedIndex[], bIndices: readonly NarrowedIndex[]): NarrowedIndex[] {
  if (aIndices.length === 0 || bIndices.length === 0) return [];
  return aIndices.filter(ai =>
    bIndices.some(bi => accessPathsEqual(ai.obj, bi.obj) && accessPathsEqual(ai.idx, bi.idx)));
}

/** Semilattice join of two branch exits:
 *  - `"terminated"` is the identity (bottom element): if both terminate, the
 *    join is `"terminated"`; if one terminates, the other survives intact.
 *  - Where one side has `T` and the other `optional<T>`, keep `optional<T>`.
 *  - Otherwise, keep variable refinements, path narrowings, and `k in m` atoms
 *    that agree on both exits. Dropping a variable refinement widens it back
 *    to its declared storage type in `Env`. */
export function join(a: FlowExit, b: FlowExit): FlowExit {
  if (a === "terminated") return b;
  if (b === "terminated") return a;

  const vars = new Map<string, Ty>();
  for (const [name, ta] of a.vars) {
    const tb = b.vars.get(name);
    const weak = tb ? weakerTy(ta, tb) : null;
    if (weak) vars.set(name, weak);
  }

  return {
    vars,
    paths: joinNarrowedPaths(a.paths, b.paths),
    indices: joinNarrowedIndices(a.indices, b.indices),
  };
}

/** N-way join over a list of branch exits (used by `switch`). An empty list
 *  returns `"terminated"` (the identity of `join`). */
export function joinAll(exits: readonly FlowExit[]): FlowExit {
  let acc: FlowExit = "terminated";
  for (const exit of exits) acc = join(acc, exit);
  return acc;
}

// ── Operation 4: leaveScope ──────────────────────────────────

/** Drop every flow fact in `state` mentioning any variable name in `names`.
 *  Used when exiting a block (`declared` locals), entering a `for...of`,
 *  lambda, or quantifier scope, or filtering loop-invariant atoms. */
export function leaveScope(state: FlowState, names: Iterable<string>): FlowState {
  const drop = names instanceof Set ? names : new Set(names);
  if (drop.size === 0) return state;

  let varsChanged = false;
  for (const name of drop) {
    if (state.vars.has(name)) { varsChanged = true; break; }
  }
  const vars = varsChanged ? new Map(state.vars) : state.vars;
  if (varsChanged) {
    for (const name of drop) (vars as Map<string, Ty>).delete(name);
  }

  const paths = state.paths.length === 0 ? state.paths : state.paths.filter(np => {
    for (const v of accessPathVars(np.path)) if (drop.has(v)) return false;
    return true;
  });

  const indices = state.indices.length === 0 ? state.indices : state.indices.filter(ni => {
    for (const v of accessPathVars(ni.obj)) if (drop.has(v)) return false;
    for (const v of accessPathVars(ni.idx)) if (drop.has(v)) return false;
    return true;
  });

  if (!varsChanged && paths.length === state.paths.length && indices.length === state.indices.length) {
    return state;
  }
  return { vars, paths, indices };
}
