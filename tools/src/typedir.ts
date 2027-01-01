/**
 * Typed IR — Raw IR annotated with resolved types and classifications.
 *
 * Produced by the resolve pass. Consumed by the transform.
 * Still TS-shaped (not Lean-shaped).
 */

// Type-only: erased at runtime, so the builtins ↔ typedir reference cycle
// never materializes.
import type { BuiltinId } from "./builtins.js";

// ── Types ────────────────────────────────────────────────────

// `big` marks an int/nat that originated from a TS `bigint` (literal `123n` or
// declared `bigint`). It rides along arithmetic so division can pick the right
// JS semantics: `number / number` is real, but `bigint / bigint` is integer.
export type Ty =
  | { kind: "bool" }
  | { kind: "nat"; big?: boolean }
  | { kind: "int"; big?: boolean }
  | { kind: "real" }
  | { kind: "string"; values?: string[] }   // values: members of an inline string-union (`"a" | "b"`), kept for record-index-by-enum
  | { kind: "void" }
  | { kind: "null" }
  | { kind: "array"; elem: Ty }
  | { kind: "tuple"; elems: Ty[] }           // heterogeneous fixed-arity tuple (`[A, B]`); homogeneous tuples lower to `array`
  | { kind: "map"; key: Ty; value: Ty }
  | { kind: "set"; elem: Ty }
  | { kind: "optional"; inner: Ty; absent?: "undefined" | "null"; fromNullish?: true }
  | { kind: "nullish"; inner: Ty }
  | { kind: "user"; name: string }
  | { kind: "fn"; params: Ty[]; result: Ty }
  | { kind: "unknown" }

/** True for an int/nat that came from a TS `bigint` (integer division semantics). */
export function isBigInt(ty: Ty): boolean {
  return (ty.kind === "int" || ty.kind === "nat") && !!ty.big;
}

/** Follow named type aliases to their underlying type (cycle-safe). */
export function unwrapAlias(
  ty: Ty,
  resolveAlias?: (name: string) => Ty | undefined,
): Ty {
  let cur = ty;
  const seen = new Set<string>();
  while (cur.kind === "user" && resolveAlias && !seen.has(cur.name)) {
    const target = resolveAlias(cur.name);
    if (!target) break;
    seen.add(cur.name);
    cur = target;
  }
  return cur;
}

/** Visit every direct `Ty` child of `ty`. */
export function forEachTyChild(ty: Ty, onTy: (c: Ty) => void): void {
  switch (ty.kind) {
    case "bool": case "nat": case "int": case "real": case "string":
    case "void": case "null": case "user": case "unknown": return;
    case "array": case "set": onTy(ty.elem); return;
    case "tuple": ty.elems.forEach(onTy); return;
    case "map": onTy(ty.key); onTy(ty.value); return;
    case "optional": case "nullish": onTy(ty.inner); return;
    case "fn": ty.params.forEach(onTy); onTy(ty.result); return;
    default: { const _: never = ty; void _; }
  }
}

/** True when `ty` is `nat` or structurally contains a `nat` slot (e.g. `nat[]`,
 *  `Option<nat>`, or a named type alias expanding to `nat`). */
export function containsNat(
  ty: Ty,
  resolveAlias?: (name: string) => Ty | undefined,
  seen: ReadonlySet<string> = new Set(),
): boolean {
  if (ty.kind === "nat") return true;
  if (ty.kind === "user") {
    if (seen.has(ty.name)) return false;
    const unwrapped = unwrapAlias(ty, resolveAlias);
    if (unwrapped.kind === "user") return false;
    const next = new Set(seen);
    next.add(ty.name);
    return containsNat(unwrapped, resolveAlias, next);
  }
  let found = false;
  if (ty.kind !== "fn") {
    forEachTyChild(ty, c => { if (!found && containsNat(c, resolveAlias, seen)) found = true; });
  }
  return found;
}

/** Definite JS runtime kind of a TypeScript type (non-nullish payload), used to
 *  reject contradictory `//@ type` overrides (e.g. `string` → `nat`) while
 *  preserving legitimate refinements (`number` → `nat`/`real`, `any` → `T`,
 *  `T` → `unknown`, `Record` → `Map`, opaque/structural projections). */
export type TsRuntimeKind =
  | { kind: "string" }
  | { kind: "number" }
  | { kind: "bigint" }
  | { kind: "boolean" }
  | { kind: "null" | "void" | "nullish-void" }
  | { kind: "array"; elem: TsRuntimeKind | null }
  | { kind: "set"; elem: TsRuntimeKind | null }
  | { kind: "map"; key: TsRuntimeKind | null; value: TsRuntimeKind | null };

function describeTsRuntimeKind(k: TsRuntimeKind): string {
  switch (k.kind) {
    case "nullish-void": return "null | undefined";
    case "void": return "undefined";
    case "array": return k.elem ? `${describeTsRuntimeKind(k.elem)}[]` : "Array";
    case "set": return k.elem ? `Set<${describeTsRuntimeKind(k.elem)}>` : "Set";
    case "map": return "Map";
    default: return k.kind;
  }
}

function describeTyKind(ty: Ty): string {
  switch (ty.kind) {
    case "int": return ty.big ? "bigint" : "int";
    case "nat": return ty.big ? "bigint" : "nat";
    case "bool": return "boolean";
    case "void": return "undefined";
    case "array": return `${describeTyKind(ty.elem)}[]`;
    case "set": return `Set<${describeTyKind(ty.elem)}>`;
    case "map": return `Map<${describeTyKind(ty.key)}, ${describeTyKind(ty.value)}>`;
    case "optional": return `${describeTyKind(ty.inner)} | ${ty.absent ?? "undefined"}`;
    case "nullish": return `${describeTyKind(ty.inner)} | null | undefined`;
    case "tuple": return `[${ty.elems.map(describeTyKind).join(", ")}]`;
    case "user": return ty.name;
    default: return ty.kind;
  }
}

/** Return a diagnostic reason when `overrideTy` contradicts a definite JS
 *  runtime kind `tsKind`, or `null` when compatible (or undetermined). */
export function checkOverrideCompatibility(
  tsKind: TsRuntimeKind | null,
  overrideTy: Ty,
  resolveTy?: (ty: Ty) => Ty,
  isAllowedUser?: (name: string, expected: TsRuntimeKind["kind"]) => boolean,
): string | null {
  if (!tsKind) return null;
  const expanded = resolveTy ? resolveTy(overrideTy) : overrideTy;
  if (expanded.kind === "unknown") return null;

  if (tsKind.kind === "null" || tsKind.kind === "void" || tsKind.kind === "nullish-void") {
    if (expanded.kind === "null" || expanded.kind === "void" ||
        expanded.kind === "optional" || expanded.kind === "nullish" ||
        expanded.kind === "user") {
      return null;
    }
    return `cannot override ${describeTsRuntimeKind(tsKind)} with '${describeTyKind(expanded)}'`;
  }

  const inner = (expanded.kind === "optional" || expanded.kind === "nullish") ? expanded.inner : expanded;
  const ov = resolveTy ? resolveTy(inner) : inner;
  if (ov.kind === "unknown") return null;
  if (ov.kind === "user") {
    if (!resolveTy || !isAllowedUser || isAllowedUser(ov.name, tsKind.kind)) return null;
    return `cannot override ${describeTsRuntimeKind(tsKind)} with '${ov.name}'`;
  }

  switch (tsKind.kind) {
    case "string":
      return ov.kind === "string" ? null : `cannot override string with '${describeTyKind(ov)}'`;
    case "number":
      return (((ov.kind === "int" || ov.kind === "nat") && !ov.big) || ov.kind === "real")
        ? null : `cannot override number with '${describeTyKind(ov)}'`;
    case "bigint":
      return (ov.kind === "int" || ov.kind === "nat")
        ? null : `cannot override bigint with '${describeTyKind(ov)}'`;
    case "boolean":
      return ov.kind === "bool" ? null : `cannot override boolean with '${describeTyKind(ov)}'`;
    case "array":
      if (ov.kind !== "array") return `cannot override ${describeTsRuntimeKind(tsKind)} with '${describeTyKind(ov)}'`;
      return checkOverrideCompatibility(tsKind.elem, ov.elem, resolveTy, isAllowedUser);
    case "set":
      if (ov.kind !== "set") return `cannot override ${describeTsRuntimeKind(tsKind)} with '${describeTyKind(ov)}'`;
      return checkOverrideCompatibility(tsKind.elem, ov.elem, resolveTy, isAllowedUser);
    case "map":
      if (ov.kind !== "map") return `cannot override ${describeTsRuntimeKind(tsKind)} with '${describeTyKind(ov)}'`;
      return checkOverrideCompatibility(tsKind.key, ov.key, resolveTy, isAllowedUser)
        ?? checkOverrideCompatibility(tsKind.value, ov.value, resolveTy, isAllowedUser);
  }
}

/** Return a diagnostic reason when an initializer's resolved `initTy` contradicts
 *  an overridden local's `declTy` (e.g. `string` or `real` init into `nat`). */
export function checkInitOverrideCompatibility(
  initTy: Ty,
  declTy: Ty,
  resolveTy: (ty: Ty) => Ty,
  isAllowedUser?: (name: string, expected: TsRuntimeKind["kind"]) => boolean,
): string | null {
  const init = resolveTy(initTy);
  const decl = resolveTy(declTy);
  if (init.kind === "unknown" || decl.kind === "unknown") return null;

  if (init.kind === "void" || init.kind === "null") {
    if (decl.kind === "void" || decl.kind === "null" ||
        decl.kind === "optional" || decl.kind === "nullish" ||
        decl.kind === "user") {
      return null;
    }
    return `cannot override ${describeTyKind(init)} initializer with '${describeTyKind(decl)}'`;
  }

  const initPayload = resolveTy((init.kind === "optional" || init.kind === "nullish") ? init.inner : init);
  const declPayload = resolveTy((decl.kind === "optional" || decl.kind === "nullish") ? decl.inner : decl);
  if (initPayload.kind === "unknown" || declPayload.kind === "unknown") return null;

  if (initPayload.kind === "real" && (declPayload.kind === "int" || declPayload.kind === "nat")) {
    return `cannot override real initializer with '${describeTyKind(declPayload)}'`;
  }
  if (initPayload.kind === "int" && initPayload.big && declPayload.kind === "real") {
    return `cannot override bigint initializer with 'real'`;
  }

  const toKind = (t: Ty): TsRuntimeKind | null => {
    const r = resolveTy(t);
    const p = resolveTy((r.kind === "optional" || r.kind === "nullish") ? r.inner : r);
    switch (p.kind) {
      case "string": return { kind: "string" };
      case "bool": return { kind: "boolean" };
      case "real": return { kind: "number" };
      case "int": case "nat": return p.big ? { kind: "bigint" } : { kind: "number" };
      case "array": return { kind: "array", elem: toKind(p.elem) };
      case "set": return { kind: "set", elem: toKind(p.elem) };
      default: return null;
    }
  };
  if (initPayload.kind === "array" && declPayload.kind === "array") {
    return checkInitOverrideCompatibility(initPayload.elem, declPayload.elem, resolveTy, isAllowedUser);
  }
  if (initPayload.kind === "set" && declPayload.kind === "set") {
    return checkInitOverrideCompatibility(initPayload.elem, declPayload.elem, resolveTy, isAllowedUser);
  }
  return checkOverrideCompatibility(toKind(initPayload), declPayload, resolveTy, isAllowedUser);
}

/** Which absent sentinel an `optional` type models (`"undefined"` by default). */
export function optAbsent(ty: Extract<Ty, { kind: "optional" }>): "undefined" | "null" {
  return ty.absent ?? "undefined";
}

/** True when a value's runtime storage is `Nullish<T>` (either unnarrowed
 *  `nullish` or partially narrowed `optional` with `fromNullish: true`). */
export function isNullishStorageTy(ty: Ty): boolean {
  return ty.kind === "nullish" || (ty.kind === "optional" && !!ty.fromNullish);
}

/** Structural equality on Ty. Used to decide whether a tuple type is homogeneous
 *  (all elements equal ⇒ lower to `seq`) vs heterogeneous (⇒ keep as `tuple`). */
export function tyEqual(a: Ty, b: Ty): boolean {
  if (a.kind !== b.kind) return false;
  switch (a.kind) {
    case "array": return tyEqual(a.elem, (b as typeof a).elem);
    case "set":   return tyEqual(a.elem, (b as typeof a).elem);
    case "tuple": {
      const bt = b as typeof a;
      return a.elems.length === bt.elems.length && a.elems.every((e, i) => tyEqual(e, bt.elems[i]));
    }
    case "map": {
      const bm = b as typeof a;
      return tyEqual(a.key, bm.key) && tyEqual(a.value, bm.value);
    }
    case "optional": {
      const bo = b as typeof a;
      return tyEqual(a.inner, bo.inner) && optAbsent(a) === optAbsent(bo) && !!a.fromNullish === !!bo.fromNullish;
    }
    case "nullish": return tyEqual(a.inner, (b as typeof a).inner);
    case "user":     return a.name === (b as typeof a).name;
    case "fn": {
      const bf = b as typeof a;
      return a.params.length === bf.params.length
        && a.params.every((p, i) => tyEqual(p, bf.params[i]))
        && tyEqual(a.result, bf.result);
    }
    case "string": {
      const bs = b as typeof a;
      if (!a.values || !bs.values) return a.values === bs.values;
      const av = new Set(a.values), bv = new Set(bs.values);
      return av.size === bv.size && a.values.every(v => bv.has(v));
    }
    case "int": case "nat": return !!a.big === !!(b as typeof a).big;
    case "bool": case "real": case "void": case "null": case "unknown": return true;   // no payload
  }
}

export type CallKind = "pure" | "method" | "spec-pure" | "unknown"

/** Typed counterpart of RawChainStep. Carries the result-type at this step.
 *  `builtinId` is the builtin identity assigned once by resolve
 *  (DESIGN_LS_IN_LS.md §3): present iff `(receiver type kind, method name)`
 *  matched the registry at resolve time. Downstream passes read
 *  classification off the stamp instead of re-recognizing by spelling. */
export type TChainStep =
  | { kind: "field"; name: string; ty: Ty; intrinsicField?: "size" | "length" | "collectionSize" }
  | { kind: "call"; args: TExpr[]; ty: Ty; callKind: CallKind; builtinId?: BuiltinId }
  | { kind: "index"; idx: TExpr; ty: Ty };

// ── Expressions ──────────────────────────────────────────────

export type TExpr =
  | { kind: "var"; name: string; ty: Ty; freshClone?: true }
  | { kind: "num"; value: number; ty: Ty }
  | { kind: "bigint"; value: string; ty: Ty }   // exact integer, canonical decimal
  | { kind: "str"; value: string; ty: Ty }
  | { kind: "bool"; value: boolean; ty: Ty }
  | { kind: "binop"; op: string; left: TExpr; right: TExpr; ty: Ty }
  | { kind: "unop"; op: string; expr: TExpr; ty: Ty }
  | { kind: "call"; fn: TExpr; args: TExpr[]; ty: Ty; callKind: CallKind;
      builtinId?: BuiltinId;
      /** True when calling a function-typed record/interface property field
       *  (not a builtin method or class/interface method declaration). */
      fnField?: true;
      /** Owning datatype of a compiler-inserted constructor application. */
      ctorOf?: string;
      /** Resolved parameter types for a named callee. Kept so nominal
       *  backends can realize TypeScript structural argument conversions. */
      paramTys?: Ty[];
      /** True when the callee resolves directly to an unshadowed same-file
       *  top-level function declaration (not a local/param callback or extern). */
      topLevelFn?: true;
      /** True for compiler-synthesized intrinsic calls (`Some`, `Perm`, `SetFromSeq`, etc.). */
      intrinsic?: true;
      freshClone?: true }
  | { kind: "index"; obj: TExpr; idx: TExpr; ty: Ty; freshClone?: true; narrowedMapKey?: true }
  | { kind: "field"; obj: TExpr; field: string; ty: Ty;
      isDiscriminant?: boolean;             // true if this is a discriminant field access
      ofVariant?: string;                   // which union variant the field is read from, when narrowing determined it
      intrinsicField?: "size" | "length" | "collectionSize";
      freshClone?: true }
  | { kind: "record"; spread: TExpr | null; fields: { name: string; value: TExpr }[]; ty: Ty;
      ofVariant?: string;
      spreadOfVariant?: string }
  | { kind: "arrayLiteral"; elems: TExpr[]; ty: Ty }
  | { kind: "seqDistinct"; expr: TExpr; ty: Ty; freshClone?: true }
  /** Evaluate a non-literal `null`/`void` expression (preserving preconditions
   *  and side effects) and yield the corresponding `Nullish<T>` sentinel. */
  | { kind: "nullishSentinel"; expr: TExpr; sentinel: "null" | "undefined"; ty: Ty }
  | { kind: "lambda"; params: { name: string; ty: Ty; rest?: true; defaultValue?: TExpr }[]; body: TStmt[]; ty: Ty }
  | { kind: "conditional"; cond: TExpr; then: TExpr; else: TExpr; ty: Ty }
  | { kind: "optChain"; obj: TExpr; chain: TChainStep[]; ty: Ty }
  | { kind: "nullish"; left: TExpr; right: TExpr; ty: Ty }
  | { kind: "someMatch"; scrutinee: TExpr; binder: string; binderTy: Ty;
      someBody: TExpr; noneBody: TExpr; ty: Ty }
  | { kind: "tagMatch"; scrutinee: TExpr; typeName: string;
      cases: { variant: string; body: TExpr }[];
      fallthrough: TExpr | null; ty: Ty }
  | { kind: "checkedUnwrap"; expr: TExpr; ty: Ty }
  // Spec-only (from //@ annotations):
  // Note: \result is desugared by resolve.ts into a regular var named "\\result";
  // there is no kind: "result" variant in the typed IR.
  | { kind: "forall"; var: string; varTy: Ty; body: TExpr; ty: Ty }
  | { kind: "exists"; var: string; varTy: Ty; body: TExpr; ty: Ty }
  // Havoc — nondeterministic value:
  | { kind: "havoc"; ty: Ty }

// ── Statements ───────────────────────────────────────────────

export type TStmt =
  | { kind: "let"; name: string; ty: Ty; mutable: boolean; init: TExpr }
  | { kind: "assign"; target: string; value: TExpr; ownerVariants?: (string | undefined)[] }
  | { kind: "return"; value: TExpr }
  | { kind: "break" }
  | { kind: "continue" }
  | { kind: "expr"; expr: TExpr }
  | { kind: "if"; cond: TExpr; then: TStmt[]; else: TStmt[] }
  | { kind: "while"; cond: TExpr;
      invariants: TExpr[];       // resolved from //@ annotation strings
      decreases: TExpr | null;
      doneWith: TExpr | null;
      body: TStmt[] }
  | { kind: "switch"; expr: TExpr; discriminant: string;
      // Labels are decoded source string-literal values.
      cases: { label: string; body: TStmt[] }[];
      defaultBody: TStmt[] }
  | { kind: "forof"; names: string[]; nameTypes: Ty[]; iterable: TExpr;
      // Loop counter name, minted once by resolve; specs may name it.
      idx: string;
      invariants: TExpr[]; doneWith: TExpr | null; body: TStmt[] }
  | { kind: "throw" }
  | { kind: "ghostLet"; name: string; ty: Ty; init: TExpr }
  | { kind: "ghostAssign"; target: string; value: TExpr }
  | { kind: "assert"; expr: TExpr; assumed?: boolean }
  | { kind: "someMatch"; scrutinee: TExpr; binder: string; binderTy: Ty;
      someBody: TStmt[]; noneBody: TStmt[] }
  | { kind: "tagMatch"; scrutinee: TExpr; typeName: string;
      cases: { variant: string; body: TStmt[] }[];
      fallthrough: TStmt[] }

/** Statement kinds that unconditionally leave the enclosing block. Shared by
 *  resolve (block-tail narrowing) and narrow (isTerminating); works on raw and
 *  typed IR alike since both use these kind strings. */
export function isTerminatorKind(kind: string): boolean {
  return kind === "return" || kind === "throw" || kind === "break" || kind === "continue";
}

// ── Top-level ────────────────────────────────────────────────

export interface TParam {
  name: string;
  ty: Ty;
}

export interface TFunction {
  name: string;
  typeParams: string[];
  params: TParam[];
  returnTy: Ty;
  requires: TExpr[];
  ensures: TExpr[];
  decreases: TExpr | null;
  isPure: boolean;          // no while, no mutable let
  forcePure: boolean;       // //@ pure — emit function by method if body can't be pure
  pureEnsures?: "inline" | "lemma";  // explicit //@ inline-ensures or //@ lemma-ensures override
  autohavoc: boolean;       // //@ autohavoc — abstract unmodellable exprs to havoc
  body: TStmt[];
}

export interface TClass {
  name: string;
  fields: { name: string; ty: Ty }[];
  methods: TFunction[];
}

export interface TConst {
  name: string;
  ty: Ty;
  value: TExpr;
}

/** Resolved counterpart of RawExtern. */
export interface TExtern {
  qualified: string;
  flat: string;
  typeParams: string[];
  params: TParam[];
  returnTy: Ty;
  requires: TExpr[];
  ensures: TExpr[];
  impure: boolean;
  pureEnsures?: "inline" | "lemma";
}

export interface TModule {
  file: string;
  typeDecls: import("./types.js").TypeDeclInfo[];
  externs: TExtern[];
  constants: TConst[];
  functions: TFunction[];
  classes: TClass[];
}

// ── Traversal ────────────────────────────────────────────────

/** Visit every direct `TExpr` child of `e` (and `TStmt` body children of
 *  `lambda` when `onStmt` is provided). */
export function forEachTExprChild(
  e: TExpr,
  onExpr: (c: TExpr) => void,
  onStmt?: (s: TStmt) => void,
): void {
  switch (e.kind) {
    case "var": case "num": case "bigint": case "str": case "bool": case "havoc": return;
    case "binop": case "nullish": onExpr(e.left); onExpr(e.right); return;
    case "unop": case "checkedUnwrap": case "seqDistinct": case "nullishSentinel":
      onExpr(e.expr); return;
    case "field": onExpr(e.obj); return;
    case "index": onExpr(e.obj); onExpr(e.idx); return;
    case "call": onExpr(e.fn); e.args.forEach(onExpr); return;
    case "record": if (e.spread) onExpr(e.spread); e.fields.forEach(f => onExpr(f.value)); return;
    case "arrayLiteral": e.elems.forEach(onExpr); return;
    case "conditional": onExpr(e.cond); onExpr(e.then); onExpr(e.else); return;
    case "optChain":
      onExpr(e.obj);
      for (const st of e.chain) {
        if (st.kind === "call") st.args.forEach(onExpr);
        else if (st.kind === "index") onExpr(st.idx);
      }
      return;
    case "someMatch": onExpr(e.scrutinee); onExpr(e.someBody); onExpr(e.noneBody); return;
    case "tagMatch":
      onExpr(e.scrutinee);
      e.cases.forEach(c => onExpr(c.body));
      if (e.fallthrough) onExpr(e.fallthrough);
      return;
    case "forall": case "exists": onExpr(e.body); return;
    case "lambda":
      for (const p of e.params) if (p.defaultValue) onExpr(p.defaultValue);
      if (onStmt) e.body.forEach(onStmt);
      return;
    default: { const _: never = e; void _; }
  }
}

/** Visit every direct `TExpr` and `TStmt` child of `s`. When `includeSpecs` is
 *  false, loop `invariants` / `decreases` / `doneWith` are skipped. */
export function forEachTStmtChild(
  s: TStmt,
  onExpr?: (e: TExpr) => void,
  onStmt?: (c: TStmt) => void,
  includeSpecs = true,
): void {
  const ex = onExpr ?? (() => {});
  const st = onStmt ?? (() => {});
  switch (s.kind) {
    case "let": case "ghostLet": ex(s.init); return;
    case "assign": case "ghostAssign": case "return": ex(s.value); return;
    case "expr": case "assert": ex(s.expr); return;
    case "break": case "continue": case "throw": return;
    case "if": ex(s.cond); s.then.forEach(st); s.else.forEach(st); return;
    case "while":
      ex(s.cond);
      if (includeSpecs) {
        s.invariants.forEach(ex);
        if (s.decreases) ex(s.decreases);
        if (s.doneWith) ex(s.doneWith);
      }
      s.body.forEach(st);
      return;
    case "forof":
      ex(s.iterable);
      if (includeSpecs) {
        s.invariants.forEach(ex);
        if (s.doneWith) ex(s.doneWith);
      }
      s.body.forEach(st);
      return;
    case "switch": ex(s.expr); s.cases.forEach(c => c.body.forEach(st)); s.defaultBody.forEach(st); return;
    case "someMatch": ex(s.scrutinee); s.someBody.forEach(st); s.noneBody.forEach(st); return;
    case "tagMatch":
      ex(s.scrutinee);
      s.cases.forEach(c => c.body.forEach(st));
      s.fallthrough.forEach(st);
      return;
    default: { const _: never = s; void _; }
  }
}

/** Rebuild `e` by mapping every direct `TExpr` child with `onExpr` (and
 *  `lambda` bodies with `onStmts` when provided). */
export function mapTExprChildren(
  e: TExpr,
  onExpr: (c: TExpr) => TExpr,
  onStmts?: (ss: TStmt[]) => TStmt[],
): TExpr {
  switch (e.kind) {
    case "var": case "num": case "bigint": case "str": case "bool": case "havoc": return e;
    case "binop": return { ...e, left: onExpr(e.left), right: onExpr(e.right) };
    case "unop": case "checkedUnwrap": case "seqDistinct": case "nullishSentinel":
      return { ...e, expr: onExpr(e.expr) };
    case "call": return { ...e, fn: onExpr(e.fn), args: e.args.map(onExpr) };
    case "index": return { ...e, obj: onExpr(e.obj), idx: onExpr(e.idx) };
    case "field": return { ...e, obj: onExpr(e.obj) };
    case "record":
      return { ...e, spread: e.spread ? onExpr(e.spread) : null, fields: e.fields.map(f => ({ ...f, value: onExpr(f.value) })) };
    case "arrayLiteral": return { ...e, elems: e.elems.map(onExpr) };
    case "conditional": return { ...e, cond: onExpr(e.cond), then: onExpr(e.then), else: onExpr(e.else) };
    case "optChain":
      return {
        ...e,
        obj: onExpr(e.obj),
        chain: e.chain.map(st =>
          st.kind === "call" ? { ...st, args: st.args.map(onExpr) }
            : st.kind === "index" ? { ...st, idx: onExpr(st.idx) }
            : st,
        ),
      };
    case "nullish": return { ...e, left: onExpr(e.left), right: onExpr(e.right) };
    case "someMatch": return { ...e, scrutinee: onExpr(e.scrutinee), someBody: onExpr(e.someBody), noneBody: onExpr(e.noneBody) };
    case "tagMatch":
      return {
        ...e,
        scrutinee: onExpr(e.scrutinee),
        cases: e.cases.map(c => ({ ...c, body: onExpr(c.body) })),
        fallthrough: e.fallthrough ? onExpr(e.fallthrough) : null,
      };
    case "forall": case "exists": return { ...e, body: onExpr(e.body) };
    case "lambda": {
      const params = e.params.some(p => p.defaultValue)
        ? e.params.map(p => p.defaultValue ? { ...p, defaultValue: onExpr(p.defaultValue) } : p)
        : e.params;
      return { ...e, params, body: onStmts ? onStmts(e.body) : e.body };
    }
  }
}

/** Rebuild `s` by mapping every direct `TExpr` child with `onExpr` and every
 *  child statement block with `onStmts`. */
export function mapTStmtChildren(
  s: TStmt,
  onExpr: (e: TExpr) => TExpr,
  onStmts: (ss: TStmt[]) => TStmt[],
  includeSpecs = true,
): TStmt {
  switch (s.kind) {
    case "let": case "ghostLet": return { ...s, init: onExpr(s.init) };
    case "assign": case "ghostAssign": case "return": return { ...s, value: onExpr(s.value) };
    case "expr": case "assert": return { ...s, expr: onExpr(s.expr) };
    case "break": case "continue": case "throw": return s;
    case "if": return { ...s, cond: onExpr(s.cond), then: onStmts(s.then), else: onStmts(s.else) };
    case "while":
      return {
        ...s,
        cond: onExpr(s.cond),
        ...(includeSpecs ? {
          invariants: s.invariants.map(onExpr),
          decreases: s.decreases ? onExpr(s.decreases) : null,
          doneWith: s.doneWith ? onExpr(s.doneWith) : null,
        } : {}),
        body: onStmts(s.body),
      };
    case "forof":
      return {
        ...s,
        iterable: onExpr(s.iterable),
        ...(includeSpecs ? {
          invariants: s.invariants.map(onExpr),
          doneWith: s.doneWith ? onExpr(s.doneWith) : null,
        } : {}),
        body: onStmts(s.body),
      };
    case "switch":
      return { ...s, expr: onExpr(s.expr), cases: s.cases.map(c => ({ ...c, body: onStmts(c.body) })), defaultBody: onStmts(s.defaultBody) };
    case "someMatch": return { ...s, scrutinee: onExpr(s.scrutinee), someBody: onStmts(s.someBody), noneBody: onStmts(s.noneBody) };
    case "tagMatch":
      return { ...s, scrutinee: onExpr(s.scrutinee), cases: s.cases.map(c => ({ ...c, body: onStmts(c.body) })), fallthrough: onStmts(s.fallthrough) };
  }
}

/** Top-down expression rewrite over `TExpr` (including lambda defaults/bodies).
 *  `f` returns a replacement to stop recursion, or `null` to recurse into children. */
export function mapTExpr(e: TExpr, f: (e: TExpr) => TExpr | null): TExpr {
  return f(e) ?? mapTExprChildren(e, x => mapTExpr(x, f), ss => ss.map(s => mapTStmt(s, f)));
}

/** Top-down expression rewrite across a `TStmt` tree. */
export function mapTStmt(s: TStmt, f: (e: TExpr) => TExpr | null): TStmt {
  return mapTStmtChildren(s, x => mapTExpr(x, f), ss => ss.map(t => mapTStmt(t, f)));
}

export function anyTExpr(e: TExpr, pred: (x: TExpr) => boolean, enterQuantifiers = false, enterLambdas = false): boolean {
  if (pred(e)) return true;
  if (e.kind === "lambda") return enterLambdas && anyTStmt(e.body, () => false, x => anyTExpr(x, pred, enterQuantifiers, true), true);
  if ((e.kind === "forall" || e.kind === "exists") && !enterQuantifiers) return false;
  let hit = false;
  forEachTExprChild(e, c => { if (!hit && anyTExpr(c, pred, enterQuantifiers, enterLambdas)) hit = true; });
  return hit;
}

/** A pure access path — chain of field accesses rooted at a var. */
export interface AccessPath { rootVar: string; fields: string[] }

export function asTAccessPath(e: TExpr): AccessPath | null {
  if (e.kind === "var") return { rootVar: e.name, fields: [] };
  if (e.kind === "checkedUnwrap") return asTAccessPath(e.expr);
  if (e.kind === "field") {
    const inner = asTAccessPath(e.obj);
    return inner ? { rootVar: inner.rootVar, fields: [...inner.fields, e.field] } : null;
  }
  return null;
}

/** Does TExpr `e` match the given access path exactly? */
export function matchesAccessPath(e: TExpr, path: AccessPath): boolean {
  const collected: string[] = [];
  let cur = e;
  while (cur.kind === "field" || cur.kind === "checkedUnwrap") {
    if (cur.kind === "field") { collected.unshift(cur.field); cur = cur.obj; }
    else { cur = cur.expr; }
  }
  return cur.kind === "var" && cur.name === path.rootVar &&
    collected.length === path.fields.length && collected.every((f, i) => f === path.fields[i]);
}

/** Collect every variable and binder name appearing in `e` (including nested
 *  quantifiers, lambdas, `someMatch` binders, and statement locals). */
export function collectTExprNames(e: TExpr, into = new Set<string>()): Set<string> {
  if (e.kind === "var") into.add(e.name);
  else if (e.kind === "forall" || e.kind === "exists") into.add(e.var);
  else if (e.kind === "someMatch") into.add(e.binder);
  else if (e.kind === "lambda") e.params.forEach(p => into.add(p.name));
  forEachTExprChild(e, c => collectTExprNames(c, into), s => collectTStmtNames(s, into));
  return into;
}

export function collectTStmtNames(s: TStmt, into = new Set<string>()): Set<string> {
  if (s.kind === "let" || s.kind === "ghostLet") into.add(s.name);
  else if (s.kind === "assign" || s.kind === "ghostAssign") into.add(s.target);
  else if (s.kind === "forof") { s.names.forEach(n => into.add(n)); into.add(s.idx); }
  else if (s.kind === "someMatch") into.add(s.binder);
  forEachTStmtChild(s, e => collectTExprNames(e, into), c => collectTStmtNames(c, into), true);
  return into;
}

/** Replace every narrowed (non-nullable) read of `path` with `var(binder, binderTy)`.
 *  Leaves reads still typed optional/nullish (e.g. in copied shared exits or
 *  falsy `else` branches) on the original storage binding. */
function replaceNarrowedPath(e: TExpr, path: AccessPath, binder: string, binderTy: Ty): TExpr | null {
  return matchesAccessPath(e, path) && e.ty.kind !== "optional" && e.ty.kind !== "nullish"
    ? { kind: "var", name: binder, ty: binderTy }
    : null;
}

export function replacePathInTExpr(expr: TExpr, path: AccessPath, binder: string, binderTy: Ty): TExpr {
  return mapTExpr(expr, e => replaceNarrowedPath(e, path, binder, binderTy));
}

export function replacePathInTStmts(stmts: TStmt[], path: AccessPath, binder: string, binderTy: Ty): TStmt[] {
  return stmts.map(s => mapTStmt(s, e => replaceNarrowedPath(e, path, binder, binderTy)));
}

export function anyTStmt(
  stmts: readonly TStmt[],
  onStmt: (s: TStmt) => boolean,
  onExpr?: (e: TExpr) => boolean,
  includeSpecs = false,
): boolean {
  let hit = false;
  const ex = onExpr ? (e: TExpr) => { if (!hit && onExpr(e)) hit = true; } : undefined;
  const walk = (s: TStmt): void => {
    if (hit) return;
    if (onStmt(s)) { hit = true; return; }
    forEachTStmtChild(s, ex, walk, includeSpecs);
  };
  for (const s of stmts) { walk(s); if (hit) return true; }
  return false;
}
