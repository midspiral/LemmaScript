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

/** True when `ty` is `nat` or structurally contains a `nat` slot (e.g. `nat[]`,
 *  `Option<nat>`, or a named type alias expanding to `nat`). */
export function containsNat(
  ty: Ty,
  resolveAlias?: (name: string) => Ty | undefined,
  seen: ReadonlySet<string> = new Set(),
): boolean {
  if (ty.kind === "user") {
    if (seen.has(ty.name)) return false;
    const unwrapped = unwrapAlias(ty, resolveAlias);
    if (unwrapped.kind === "user") return false;
    const next = new Set(seen);
    next.add(ty.name);
    return containsNat(unwrapped, resolveAlias, next);
  }
  switch (ty.kind) {
    case "nat": return true;
    case "array": case "set": return containsNat(ty.elem, resolveAlias, seen);
    case "tuple": return ty.elems.some(e => containsNat(e, resolveAlias, seen));
    case "map": return containsNat(ty.key, resolveAlias, seen) || containsNat(ty.value, resolveAlias, seen);
    case "optional": case "nullish": return containsNat(ty.inner, resolveAlias, seen);
    default: return false;
  }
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
  | { kind: "field"; name: string; ty: Ty }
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
      /** Owning datatype of a compiler-inserted constructor application. */
      ctorOf?: string;
      /** Resolved parameter types for a named callee. Kept so nominal
       *  backends can realize TypeScript structural argument conversions. */
      paramTys?: Ty[];
      /** True when the callee resolves directly to an unshadowed same-file
       *  top-level function declaration (not a local/param callback or extern). */
      topLevelFn?: true;
      freshClone?: true }
  | { kind: "index"; obj: TExpr; idx: TExpr; ty: Ty; freshClone?: true; narrowedMapKey?: true }
  | { kind: "field"; obj: TExpr; field: string; ty: Ty;
      isDiscriminant?: boolean;             // true if this is a discriminant field access
      ofVariant?: string;                   // which union variant the field is read from, when narrowing determined it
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

export function anyTExpr(e: TExpr, pred: (x: TExpr) => boolean, enterQuantifiers = false): boolean {
  if (pred(e)) return true;
  const rec = (x: TExpr) => anyTExpr(x, pred, enterQuantifiers);
  switch (e.kind) {
    case "var": case "num": case "bigint": case "str": case "bool":
    case "havoc": case "lambda": return false;
    case "forall": case "exists": return enterQuantifiers && rec(e.body);
    case "binop": case "nullish": return rec(e.left) || rec(e.right);
    case "unop": case "checkedUnwrap": case "seqDistinct": case "nullishSentinel": return rec(e.expr);
    case "field": return rec(e.obj);
    case "index": return rec(e.obj) || rec(e.idx);
    case "call": return rec(e.fn) || e.args.some(rec);
    case "record": return (e.spread !== null && rec(e.spread)) || e.fields.some(f => rec(f.value));
    case "arrayLiteral": return e.elems.some(rec);
    case "conditional": return rec(e.cond) || rec(e.then) || rec(e.else);
    case "optChain":
      return rec(e.obj) || e.chain.some(c =>
        c.kind === "call" ? c.args.some(rec) : c.kind === "index" ? rec(c.idx) : false);
    case "someMatch": return rec(e.scrutinee) || rec(e.someBody) || rec(e.noneBody);
    case "tagMatch":
      return rec(e.scrutinee) || e.cases.some(c => rec(c.body)) || (e.fallthrough !== null && rec(e.fallthrough));
  }
}
