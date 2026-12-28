/**
 * Resolve — Raw IR → Typed IR.
 *
 * Uses linked environments (Scheme-style) for lexical scoping.
 * No mutation — each let extends the chain, lookup walks it.
 */

import type { RawExpr, RawStmt, RawFunction, RawModule } from "./rawir.js";
import { forEachRawExprChild, forEachRawStmtChild, walkRawStmts } from "./rawir.js";
import type { Ty, TExpr, TStmt, TFunction, TModule, TParam, CallKind } from "./typedir.js";
import { forEachTyChild, isBigInt, optAbsent, tyEqual, isTerminatorKind } from "./typedir.js";
import { tyToCanonical } from "./types.js";
import { parseSpecType } from "./spec-type.js";
import type { FieldInfo, TypeDeclInfo } from "./types.js";
import { parseExpr } from "./specparser.js";
import { freshName } from "./names.js";
import { recognizeBuiltin, builtinSpec, callbackArgumentTypes, callbackBaseArity } from "./builtins.js";
import { declOf, declOfKind, declOfDotted, declOfTy, tyBaseName, remainingVariant } from "./typedecls.js";
import {
  EMPTY_FLOW,
  type FlowState,
  type FlowExit,
  type FlowCtx,
  type InvalidateOpts,
  assume,
  assumePresent,
  invalidate,
  join,
  joinAll,
  leaveScope,
  lookupVarFlow,
  lookupPathTy,
  lookupPathVariant,
  hasNarrowedIndex,
  refineVar,
  addPath,
  addInAtoms,
  assumeVariant,
  extractInAtoms,
  asTExprAccessPath,
  extendAccessPathField,
  extendAccessPathIndex,
  findSynthArrayUnion,
  hasDirectBreak,
  rawCalleeName,
  rawCalleeRoot,
} from "./flow-facts.js";

// ── Environment ──────────────────────────────────────────────

interface Env {
  name: string;
  /** Declared storage type (flow-sensitive refinements live in `FlowState`). */
  ty: Ty;
  parent: Env | null;
  /** Callback bindings are lexical, so a nested declaration shadows them in
   *  exactly the same way as ordinary parameters. */
  onRead?: () => void;
  /** Hygienic backend name when a parameter is referenced before initialization. */
  emittedName?: string;
  value?: TExpr;
  argumentPack?: { length: number; at: (index: number) => TExpr };
}

function binding(env: Env | null, name: string): Env | undefined {
  if (!env) return undefined;
  return env.name === name ? env : binding(env.parent, name);
}

/** Declared storage type of `name` in lexical `env`. */
function lookup(env: Env | null, name: string): Ty | undefined {
  if (!env) return undefined;
  return env.name === name ? env.ty : lookup(env.parent, name);
}

function extend(env: Env | null, name: string, ty: Ty): Env {
  return { name, ty, parent: env };
}

/** A quantified variable that reuses the name of a binding in scope is emitted
 *  under a fresh name, so no later pass confuses it with that binding. */
function quantified(env: Env | null, name: string, ty: Ty): Env {
  const frame = extend(env, name, ty);
  if (binding(env, name)) frame.emittedName = freshName(name);
  return frame;
}

// ── Context ──────────────────────────────────────────────────

interface ExternSignature {
  flat: string;
  typeParams: string[];
  params: Ty[];
  returnTy: Ty;
  impure: boolean;
}

interface Ctx {
  env: Env | null;
  typeDecls: TypeDeclInfo[];
  typeParams: ReadonlySet<string>;  // function/extern generic type parameter names in scope
  overrides: Map<string, string>;
  allowResult: boolean;
  returnTy: Ty;
  pureFns: Set<string>;  // names of pure functions in this module
  fnTypeParams: Map<string, string[]>;  // function/extern name → generic type parameters
  fnParams: Map<string, Ty[]>;  // function name → parameter types
  fnReturns: Map<string, Ty>;  // function name → return type
  externs: Map<string, ExternSignature>;  // qualified name → declared signature (from `//@ extern`)
  shadowedIntrinsics: ReadonlySet<string>;  // intrinsic call names shadowed in the current defining scope
  inSpec: boolean;
  inLambda: boolean;
  flow: FlowState;  // flow-sensitive narrowings (vars, access paths, k in m indices)
  forofCounts: Map<string, number>;  // per-function for-of loops seen, by head name
}

function withEnv(ctx: Ctx, env: Env | null): Ctx {
  return { ...ctx, env };
}

function withFlow(ctx: Ctx, flow: FlowState): Ctx {
  return flow === ctx.flow ? ctx : { ...ctx, flow };
}

function canonicalVarName(env: Env | null, name: string): string {
  if (binding(env, name)) return name;
  for (let e = env; e; e = e.parent) {
    if (e.emittedName === name) return e.name;
  }
  return name;
}

function flowCtxOf(ctx: Ctx): FlowCtx {
  return {
    typeDecls: ctx.typeDecls,
    typeParams: ctx.typeParams,
    inSpec: ctx.inSpec,
    canonicalVar: name => canonicalVarName(ctx.env, name),
  };
}

function invalidateOptsOf(env: Env | null, typeDecls: TypeDeclInfo[]): InvalidateOpts {
  return {
    isDiscriminantWrite: (root, field) => {
      const storage = lookup(env, root);
      if (storage?.kind !== "user") return false;
      const udecl = declOfKind(typeDecls, tyBaseName(storage.name), "discriminated-union");
      return udecl?.discriminant === field;
    },
  };
}

/** Flow-narrowed type of variable `name`, falling back to its declared `Env` type. */
function lookupFlow(ctx: Ctx, name: string): Ty | undefined {
  return lookupVarFlow(ctx.flow, name) ?? lookup(ctx.env, name);
}

// ── TS type → Ty ─────────────────────────────────────────────

function resolveRawType(ty: Ty | undefined, tsType: string, overrides: Map<string, string>, varName?: string): Ty {
  if (varName) {
    const o = overrides.get(varName);
    if (o) return parseSpecType(o);
  }
  return ty ?? parseSpecType(tsType);
}

function joinIntNat(a: Ty, b: Ty): Ty | null {
  if ((a.kind === "int" || a.kind === "nat") &&
      (b.kind === "int" || b.kind === "nat")) {
    if (isBigInt(a) !== isBigInt(b)) {
      throw new Error("cannot mix number and bigint in a single expression (conflates number and bigint)");
    }
    return { ...a, kind: a.kind === "int" || b.kind === "int" ? "int" : "nat" };
  }
  return null;
}

function isNullableTy(ty: Ty): ty is Extract<Ty, { kind: "optional" | "nullish" }> {
  return ty.kind === "optional" || ty.kind === "nullish";
}

/** True when two non-sentinel fallback payloads can share a single backend type
 *  (prevents stamping heterogeneous `arr || flag` / `s ?? flag` with `left.ty.inner`). */
function compatibleFallback(aRaw: Ty, bRaw: Ty, decls: TypeDeclInfo[]): boolean {
  const a = expandAlias(aRaw, decls), b = expandAlias(isNullableTy(bRaw) ? bRaw.inner : bRaw, decls);
  if (a.kind === "unknown" || b.kind === "unknown") return true;
  if (a.kind === b.kind) return a.kind !== "user" || tyBaseName(a.name) === tyBaseName((b as { kind: "user"; name: string }).name);
  const isNum = (t: Ty) => t.kind === "int" || t.kind === "nat" || t.kind === "real";
  if (isNum(a) && isNum(b)) return true;
  const userFits = (u: Ty, o: Ty): boolean => {
    const d = u.kind === "user" ? declOfDotted(decls, tyBaseName(u.name)) : undefined;
    if (d?.kind === "string-union") return o.kind === "string";
    return d?.kind === "discriminated-union" && d.discriminant === "__isArray__" &&
      !!d.variants?.some(v => v.fields[0]?.type && compatibleFallback(v.fields[0].type, o, decls));
  };
  return userFits(a, b) || userFits(b, a);
}

/** Propagate an `int` widening through value-forwarding fallback expressions
 *  (`?:`, `??`, `||`) so nested branch temps do not stay typed as `nat` / `Option<nat>`. */
function widenNatToInt(e: TExpr, targetPayload: Ty): TExpr {
  const payload = isNullableTy(e.ty) ? e.ty.inner : e.ty;
  if (targetPayload.kind !== "int" || payload.kind !== "nat") return e;
  const ty = isNullableTy(e.ty) ? { ...e.ty, inner: targetPayload } : targetPayload;
  if (e.kind === "conditional") return { ...e, then: widenNatToInt(e.then, targetPayload), else: widenNatToInt(e.else, targetPayload), ty };
  if (e.kind === "nullish" || (e.kind === "binop" && e.op === "||")) return { ...e, left: widenNatToInt(e.left, targetPayload), right: widenNatToInt(e.right, targetPayload), ty };
  return e;
}

/** Join a fallback expression's numeric type with `leftTy` (widening `nat` to
 *  `int` across plain or nullable RHS types and nested fallbacks) while
 *  rejecting mixed `number`/`bigint` and heterogeneous non-compatible types. */
function joinFallbackNumeric(
  leftTy: Ty, right: TExpr, fallbackTy: Ty, typeDecls?: TypeDeclInfo[],
): { ty: Ty; right: TExpr } {
  const inner = joinIntNat(leftTy, isNullableTy(right.ty) ? right.ty.inner : right.ty);
  const ty = inner
    ? (isNullableTy(right.ty) ? { ...right.ty, inner } : inner)
    : (typeDecls && !compatibleFallback(leftTy, right.ty, typeDecls) ? { kind: "unknown" as const } : fallbackTy);
  const payload = isNullableTy(ty) ? ty.inner : ty;
  return { ty, right: widenNatToInt(right, payload) };
}

/** Infer a conditional's result type after its branches have been resolved or
 *  contextually coerced. `void` is `undefined`, `null` is `null`; mixing both
 *  sentinels yields `nullish<T>` so `null !== undefined` is preserved (#304). */
function conditionalResultTy(thenTy: Ty, elseTy: Ty): Ty {
  const joinedNum = joinIntNat(thenTy, elseTy);
  if (joinedNum) return joinedNum;
  const hasNull = (t: Ty) => t.kind === "null" || t.kind === "nullish" || (t.kind === "optional" && optAbsent(t) === "null");
  const hasUndef = (t: Ty) => t.kind === "void" || t.kind === "nullish" || (t.kind === "optional" && optAbsent(t) === "undefined");
  const payloadOf = (t: Ty): Ty | null =>
    t.kind === "void" || t.kind === "null" || t.kind === "unknown" ? null
      : (t.kind === "optional" || t.kind === "nullish") ? t.inner : t;
  const bothNull = hasNull(thenTy) || hasNull(elseTy);
  const bothUndef = hasUndef(thenTy) || hasUndef(elseTy);
  if (bothNull || bothUndef) {
    const p1 = payloadOf(thenTy);
    const p2 = payloadOf(elseTy);
    const inner = p1 && p2 ? (joinIntNat(p1, p2) ?? p1) : (p1 ?? p2);
    if (inner) {
      if (bothNull && bothUndef) return { kind: "nullish", inner };
      if (bothNull) return { kind: "optional", inner, absent: "null" };
      return { kind: "optional", inner };
    }
    if (bothNull && bothUndef) return { kind: "nullish", inner: { kind: "void" } };
  }
  return thenTy.kind !== "unknown" ? thenTy : elseTy;
}

/** Contextually type string literals as string-union constructors. Ternary branches inherit
 *  the ternary's target, and an optional/nullish target contributes its payload type —
 *  the caller adds the Some/Value wrapper only after the payload has been coerced. */
function coerceStr(expr: TExpr, targetTy: Ty, typeDecls: TypeDeclInfo[]): TExpr {
  const payloadTy = (targetTy.kind === "optional" || targetTy.kind === "nullish") ? targetTy.inner : targetTy;
  if (expr.kind === "str" && payloadTy.kind === "user") {
    const enumTy = expandAlias(payloadTy, typeDecls);
    // A synthesized string/array union has a string payload, not a constructor
    // for each literal. Leave it for coerceToTargetTy to inject into its branch.
    if (enumTy.kind === "user" && declOfDotted(typeDecls, enumTy.name)?.kind === "string-union")
      return { ...expr, ty: payloadTy };
  }
  if (expr.kind === "conditional") {
    const then_ = coerceStr(expr.then, payloadTy, typeDecls);
    const else_ = coerceStr(expr.else, payloadTy, typeDecls);
    if (then_ === expr.then && else_ === expr.else) return expr;
    return { ...expr, then: then_, else: else_, ty: conditionalResultTy(then_.ty, else_.ty) };
  }
  return expr;
}

// ── Helpers ──────────────────────────────────────────────────

/** Wrap a resolved expression in Some() for optional coercion. */
function wrapSome(value: TExpr, optionalTy: Ty): TExpr {
  return {
    kind: "call", fn: { kind: "var", name: "Some", ty: optionalTy },
    args: [value], ty: optionalTy, callKind: "pure", intrinsic: true,
  };
}

/** Wrap a resolved non-nullish value in Nullish.Value(...) for Nullish<T> coercion. */
function wrapNullishValue(value: TExpr, nullishTy: Ty): TExpr {
  return {
    kind: "call", fn: { kind: "var", name: "NullishValue", ty: nullishTy },
    args: [value], ty: nullishTy, callKind: "pure", intrinsic: true,
  };
}

/** Coerce `value` to `targetTy` at an assignment-position. Contextually types
 *  real literals, then mirrors TS subtyping for the upcast shapes LS synthesizes:
 *    - `T` into `optional<T>` slot  → wrap with `Some(...)`
 *    - `T` / `Option<T>` / `null` / `undefined` into `nullish<T>` slot → `Nullish<T>`
 *    - `fromNullish` into `optional<T>` slot → `__nullishToOption(...)`
 *    - `T[]` into a synth `T[] | U` slot → wrap with `ArrayBranch(...)`
 *    - `U`   into a synth `T[] | U` slot → wrap with `NonArrayBranch(...)`
 *  Returns `value` unchanged if no coercion applies (types already match,
 *  source is unknown, or no rule matches). */
function coerceToTargetTy(value: TExpr, targetTy: Ty, typeDecls: TypeDeclInfo[]): TExpr {
  value = coerceStr(value, targetTy, typeDecls);
  // Real targets also type integer literals, including negative literals and
  // conditional arms. Coerce optional/nullish payloads before adding wrappers.
  const payloadTy = (targetTy.kind === "optional" || targetTy.kind === "nullish") ? targetTy.inner : targetTy;
  if (payloadTy.kind === "real") {
    if (value.kind === "num") {
      value = { ...value, ty: payloadTy };
    } else if (value.kind === "unop" && value.op === "-" && value.expr.kind === "num") {
      value = { ...value, expr: { ...value.expr, ty: payloadTy }, ty: payloadTy };
    } else if (value.kind === "conditional") {
      const then_ = coerceToTargetTy(value.then, payloadTy, typeDecls);
      const else_ = coerceToTargetTy(value.else, payloadTy, typeDecls);
      value = { ...value, then: then_, else: else_, ty: conditionalResultTy(then_.ty, else_.ty) };
    }
  }
  if (targetTy.kind === "nullish") {
    if (value.ty.kind === "unknown") return value;
    if (value.kind === "var" && (value.name === "undefined" || value.name === "null")) {
      return { ...value, ty: targetTy };
    }
    if (value.kind === "conditional") {
      const then_ = coerceToTargetTy(value.then, targetTy, typeDecls);
      const else_ = coerceToTargetTy(value.else, targetTy, typeDecls);
      return { ...value, then: then_, else: else_, ty: targetTy };
    }
    if (value.ty.kind === "void" || value.ty.kind === "null") {
      // Preserve evaluation of non-literal void/null expressions (e.g. calls
      // with preconditions or checked reads) before producing the sentinel.
      return {
        kind: "nullishSentinel",
        expr: value,
        sentinel: value.ty.kind === "null" ? "null" : "undefined",
        ty: targetTy,
      };
    }
    if (value.ty.kind === "nullish") return value;
    if (value.ty.kind === "optional") {
      // Partially narrowed fromNullish already lives in Nullish<T> storage.
      if (value.ty.fromNullish) return { ...value, ty: targetTy };
      const helper = optAbsent(value.ty) === "null" ? "__optNullToNullish" : "__optUndefToNullish";
      return {
        kind: "call",
        fn: { kind: "var", name: helper, ty: targetTy },
        args: [value],
        ty: targetTy,
        callKind: "pure",
        intrinsic: true,
      };
    }
    return wrapNullishValue(value, targetTy);
  }
  if (value.ty.kind === "unknown" || value.ty.kind === "void" || value.ty.kind === "null") return value;
  if (targetTy.kind === "optional") {
    if (value.ty.kind === "nullish" || (value.ty.kind === "optional" && value.ty.fromNullish)) {
      return {
        kind: "call",
        fn: { kind: "var", name: "__nullishToOption", ty: targetTy },
        args: [value],
        ty: targetTy,
        callKind: "pure",
        intrinsic: true,
      };
    }
    if (value.ty.kind !== "optional") {
      return wrapSome(value, targetTy);
    }
  }
  if (targetTy.kind === "user") {
    if (value.ty.kind === "user" && value.ty.name === targetTy.name) return value;
    const synth = findSynthArrayUnion(targetTy.name, typeDecls);
    if (synth && synth.variants && synth.variants.length === 2) {
      const arrVariant = synth.variants.find(v => v.name === "ArrayBranch");
      const nonVariant = synth.variants.find(v => v.name === "NonArrayBranch");
      if (value.ty.kind === "array" && arrVariant) {
        return { kind: "call", fn: { kind: "var", name: "ArrayBranch", ty: targetTy },
          args: [value], ty: targetTy, callKind: "pure", ctorOf: synth.name };
      }
      if (value.ty.kind !== "array" && nonVariant) {
        return { kind: "call", fn: { kind: "var", name: "NonArrayBranch", ty: targetTy },
          args: [value], ty: targetTy, callKind: "pure", ctorOf: synth.name };
      }
    }
  }
  return value;
}

/** Project narrowed union arguments to nominal records expected by a callee
 *  (`helper(sh)` → `helper({ n: sh.n })`), using `ctx.flow` so it works
 *  uniformly on live storage and after reassignment. */
function projectStructuralCallArgs(args: TExpr[], paramTypes: Ty[], ctx: Ctx): TExpr[] {
  return args.map((arg, i) => {
    if (i >= paramTypes.length || arg.ty.kind !== "user") return arg;
    const targetTy = paramTypes[i];
    if (targetTy.kind !== "user") return arg;
    const targetDecl = declOfKind(ctx.typeDecls, targetTy.name, "record");
    if (!targetDecl?.fields) return arg;
    const argPath = asTExprAccessPath(arg);
    if (!argPath) return arg;
    const variantName = lookupPathVariant(ctx.flow, argPath);
    if (!variantName) return arg;
    const unionDecl = declOfKind(ctx.typeDecls, tyBaseName(arg.ty.name), "discriminated-union");
    const variant = unionDecl?.variants?.find(v => v.name === variantName);
    if (!variant) return arg;
    const matched: { targetName: string; sourceName: string; ty: Ty }[] = [];
    for (const tf of targetDecl.fields) {
      const sf = variant.fields.find(f => f.name === tf.name);
      const tfTy = tf.type ?? parseSpecType(tf.tsType);
      const sfTy = sf ? (sf.type ?? parseSpecType(sf.tsType)) : undefined;
      if (!sf || !sfTy || !tyEqual(sfTy, tfTy)) return arg;
      matched.push({ targetName: tf.name, sourceName: sf.name, ty: sfTy });
    }
    return {
      kind: "record" as const,
      spread: null,
      fields: matched.map(m => ({
        name: m.targetName,
        value: { kind: "field" as const, obj: arg, field: m.sourceName, ty: m.ty, ofVariant: variantName },
      })),
      ty: targetTy,
    };
  });
}

/** TS reference types that become value types in Dafny/Lean — const bindings need mutable var. */
function isRefMutableInTS(ty: Ty): boolean {
  return ty.kind === "array" || ty.kind === "map" || ty.kind === "set";
}

function findDecl(ctx: Ctx, name: string): TypeDeclInfo | undefined {
  // Dotted names (e.g. `Agent.Info`, `Permission.Ruleset`) fall back to the
  // last segment, so `//@ declare-type Info { ... }` matches a reference to
  // `Agent.Info` without forcing the user to repeat the namespace.
  return declOfDotted(ctx.typeDecls, name);
}

function splitTypeArgs(raw: string): string[] {
  const out: string[] = [];
  for (let i = 0, depth = 0, start = 0; i <= raw.length; i++) {
    const c = raw[i];
    if (c === "<" || c === "(" || c === "[" || c === "{") depth++;
    else if (c === ">" || c === ")" || c === "]" || c === "}") depth--;
    else if (i === raw.length || (c === "," && depth === 0)) {
      const part = raw.slice(start, i).trim();
      if (part) out.push(part);
      start = i + 1;
    }
  }
  return out;
}

function substTy(ty: Ty, subst: ReadonlyMap<string, { ty: Ty; raw: string | null }>): Ty {
  if (ty.kind === "user") {
    const hit = subst.get(ty.name);
    if (hit) return hit.ty;
    const lt = ty.name.indexOf("<");
    if (lt > 0 && ty.name.endsWith(">")) {
      const subRaw = (s: string): string => {
        const h = subst.get(s);
        if (h) return h.raw ?? s;
        const i = s.indexOf("<");
        return i > 0 && s.endsWith(">")
          ? `${s.slice(0, i)}<${splitTypeArgs(s.slice(i + 1, -1)).map(subRaw).join(", ")}>` : s;
      };
      return { kind: "user", name: `${ty.name.slice(0, lt)}<${splitTypeArgs(ty.name.slice(lt + 1, -1)).map(subRaw).join(", ")}>` };
    }
    return ty;
  }
  if (ty.kind === "array" || ty.kind === "set") return { ...ty, elem: substTy(ty.elem, subst) };
  if (ty.kind === "map") return { ...ty, key: substTy(ty.key, subst), value: substTy(ty.value, subst) };
  if (ty.kind === "optional" || ty.kind === "nullish") return { ...ty, inner: substTy(ty.inner, subst) };
  if (ty.kind === "tuple") return { ...ty, elems: ty.elems.map(e => substTy(e, subst)) };
  if (ty.kind === "fn") return { ...ty, params: ty.params.map(p => substTy(p, subst)), result: substTy(ty.result, subst) };
  return ty;
}

/** Positional substitution for explicit generic instantiations (`Result<Nums, Err>`, `Box<string>`). */
function instantiateGenericTy(fieldTy: Ty, ownerName: string, typeParams: readonly string[] | undefined, typeDecls: TypeDeclInfo[]): Ty {
  const lt = typeParams?.length ? ownerName.indexOf("<") : -1;
  if (lt <= 0 || !ownerName.endsWith(">")) return fieldTy;
  const rawArgs = splitTypeArgs(ownerName.slice(lt + 1, -1));
  if (rawArgs.length !== typeParams!.length) return fieldTy;
  const subst = new Map<string, { ty: Ty; raw: string | null }>();
  for (let i = 0; i < rawArgs.length; i++) {
    try { subst.set(typeParams![i].replace(/\(.*\)$/, ""), { ty: expandAlias(parseSpecType(rawArgs[i]), typeDecls), raw: rawArgs[i] }); } catch { /* ignore */ }
  }
  return subst.size > 0 ? substTy(fieldTy, subst) : fieldTy;
}

const PRIM_TYPE_ARG: Partial<Record<Ty["kind"], string>> = { bool: "boolean", real: "real", void: "undefined", null: "null" };
function tyToTypeArg(ty: Ty): string | null {
  if (PRIM_TYPE_ARG[ty.kind]) return PRIM_TYPE_ARG[ty.kind]!;
  if (ty.kind === "nat" || ty.kind === "int") return ty.big ? "bigint" : ty.kind === "nat" ? "nat" : "number";
  if (ty.kind === "string") return ty.values ? null : "string";
  if (ty.kind === "user") return ty.name;
  if (ty.kind === "array" || ty.kind === "set") {
    const e = tyToTypeArg(ty.elem);
    return !e ? null : ty.kind === "set" ? `Set<${e}>` : `Array<${e}>`;
  }
  if (ty.kind === "map") { const k = tyToTypeArg(ty.key), v = tyToTypeArg(ty.value); return k && v ? `Map<${k}, ${v}>` : null; }
  if (ty.kind === "optional") { const i = ty.fromNullish ? null : tyToTypeArg(ty.inner); return i ? `${i} | ${optAbsent(ty)}` : null; }
  if (ty.kind === "nullish") { const i = tyToTypeArg(ty.inner); return i ? `${i} | null | undefined` : null; }
  if (ty.kind === "tuple") { const es = ty.elems.map(tyToTypeArg); return es.every(Boolean) ? `[${es.join(", ")}]` : null; }
  return null;
}

const TP_CONFLICT = Symbol("conflict");

function markTypeParamsConflicted(ty: Ty, tps: ReadonlySet<string>, out: Map<string, Ty | typeof TP_CONFLICT>): void {
  if (ty.kind === "user") {
    if (tps.has(ty.name)) { out.set(ty.name, TP_CONFLICT); return; }
    const lt = ty.name.indexOf("<");
    if (lt > 0 && ty.name.endsWith(">")) {
      for (const a of splitTypeArgs(ty.name.slice(lt + 1, -1))) {
        try { markTypeParamsConflicted(parseSpecType(a), tps, out); } catch { if (tps.has(a)) out.set(a, TP_CONFLICT); }
      }
    }
    return;
  }
  forEachTyChild(ty, c => markTypeParamsConflicted(c, tps, out));
}

function assertNoGenericConflation(tp: string, a: Ty, b: Ty, typeDecls: TypeDeclInfo[]): void {
  const msg = conflationFromClasses(a, classifyConflation(a, typeDecls), b, classifyConflation(b, typeDecls));
  if (msg) throw new Error(`Cannot instantiate generic type parameter '${tp}': ${msg}`);
}

/** Conservative exact-match matching of formal parameters against arguments.
 *  Requires `tyEqual` agreement across every occurrence of a type parameter;
 *  conflations throw, and any other mismatch conflicts `param`'s type params. */
function unifyTypeParamsStrict(
  param: Ty, arg: Ty, tps: ReadonlySet<string>, typeDecls: TypeDeclInfo[], out: Map<string, Ty | typeof TP_CONFLICT>,
): void {
  if (param.kind === "user" && tps.has(param.name)) {
    const prev = out.get(param.name);
    if (arg.kind === "unknown") { out.set(param.name, TP_CONFLICT); return; }
    if (prev === undefined) { out.set(param.name, arg); return; }
    if (prev !== TP_CONFLICT && !tyEqual(prev, arg)) {
      assertNoGenericConflation(param.name, prev, arg, typeDecls);
      out.set(param.name, TP_CONFLICT);
    }
    return;
  }
  if (param.kind === "user" && arg.kind === "user" && tyBaseName(param.name) === tyBaseName(arg.name)) {
    const pLt = param.name.indexOf("<"), aLt = arg.name.indexOf("<");
    if (pLt > 0 && param.name.endsWith(">") && aLt > 0 && arg.name.endsWith(">")) {
      const pArgs = splitTypeArgs(param.name.slice(pLt + 1, -1)), aArgs = splitTypeArgs(arg.name.slice(aLt + 1, -1));
      if (pArgs.length === aArgs.length) {
        for (let i = 0; i < pArgs.length; i++) {
          let pTy: Ty, aTy: Ty;
          try { pTy = parseSpecType(pArgs[i]); aTy = expandAlias(parseSpecType(aArgs[i]), typeDecls); }
          catch { try { markTypeParamsConflicted(parseSpecType(pArgs[i]), tps, out); } catch { if (tps.has(pArgs[i])) out.set(pArgs[i], TP_CONFLICT); } continue; }
          unifyTypeParamsStrict(pTy, aTy, tps, typeDecls, out);
        }
        return;
      }
    }
  } else if ((param.kind === "array" || param.kind === "set") && arg.kind === param.kind) {
    unifyTypeParamsStrict(param.elem, arg.elem, tps, typeDecls, out); return;
  } else if (param.kind === "map" && arg.kind === "map") {
    unifyTypeParamsStrict(param.key, arg.key, tps, typeDecls, out);
    unifyTypeParamsStrict(param.value, arg.value, tps, typeDecls, out); return;
  } else if ((param.kind === "nullish" && arg.kind === "nullish") ||
             (param.kind === "optional" && arg.kind === "optional" &&
              optAbsent(param) === optAbsent(arg) && !!param.fromNullish === !!arg.fromNullish)) {
    unifyTypeParamsStrict(param.inner, arg.inner, tps, typeDecls, out); return;
  } else if (param.kind === "tuple" && arg.kind === "tuple" && param.elems.length === arg.elems.length) {
    param.elems.forEach((p, i) => unifyTypeParamsStrict(p, arg.elems[i], tps, typeDecls, out)); return;
  }
  markTypeParamsConflicted(param, tps, out);
}

function instantiateCallReturnTy(
  returnTy: Ty, typeParams: readonly string[] | undefined, paramTypes: readonly Ty[] | null,
  args: readonly TExpr[], explicitTypeArgs: readonly Ty[] | undefined, typeDecls: TypeDeclInfo[],
): Ty {
  if (!typeParams?.length) return returnTy;
  const tpNames = typeParams.map(tp => tp.replace(/\(.*\)$/, ""));
  const tps = new Set(tpNames);
  const rawSubst = new Map<string, Ty | typeof TP_CONFLICT>();
  if (paramTypes && args.length === paramTypes.length) {
    for (let i = 0; i < paramTypes.length; i++) {
      unifyTypeParamsStrict(paramTypes[i], expandAlias(args[i].ty, typeDecls), tps, typeDecls, rawSubst);
    }
  }
  const subst = new Map<string, { ty: Ty; raw: string | null }>();
  if (explicitTypeArgs) {
    if (explicitTypeArgs.length !== tpNames.length) return returnTy;
    for (let i = 0; i < tpNames.length; i++) {
      const expanded = expandAlias(explicitTypeArgs[i], typeDecls);
      const inferred = rawSubst.get(tpNames[i]);
      if (inferred && inferred !== TP_CONFLICT) assertNoGenericConflation(tpNames[i], inferred, expanded, typeDecls);
      if (expanded.kind !== "unknown") subst.set(tpNames[i], { ty: expanded, raw: tyToTypeArg(expanded) });
    }
  } else if (paramTypes && args.length === paramTypes.length) {
    for (const [k, v] of rawSubst) if (v !== TP_CONFLICT) subst.set(k, { ty: v, raw: tyToTypeArg(v) });
  }
  return subst.size > 0 ? expandAlias(substTy(returnTy, subst), typeDecls) : returnTy;
}

/** Expand alias-kind typeDecls when the alias target is structural (array,
 *  map, set, optional, or another user type). Primitive-typed aliases like
 *  `type TaskId = number` stay as `user("TaskId")` so the generated Dafny
 *  preserves the alias name. Recursive through compound types; cycle-safe. */
function expandAlias(ty: Ty, typeDecls: TypeDeclInfo[], seen: Set<string> = new Set()): Ty {
  if (ty.kind === "user") {
    if (seen.has(ty.name)) return ty;
    const dot = ty.name.lastIndexOf(".");
    const enumDecl = typeDecls.find(d => d.name === ty.name.slice(0, dot));
    if (dot > 0 && enumDecl?.constEnumMembers?.some(m => m.name === ty.name.slice(dot + 1))) return { kind: "int" };
    const decl = declOfDotted(typeDecls, tyBaseName(ty.name));
    if (decl?.kind === "alias" && decl.aliasOfTy) {
      // Numeric enums must behave as numbers (not truthy user objects).
      if (decl.constEnumMembers) return { kind: "int" };
      const target = instantiateGenericTy(decl.aliasOfTy, ty.name, decl.typeParams, typeDecls);
      // Stop here when target resolves to a primitive (primitiveValueType
      // returns a non-user Ty); fall through to expand structural user aliases.
      if (target.kind === "user" && primitiveValueType(target, typeDecls, seen).kind !== "user") {
        return ty;
      }
      if (target.kind === "array" || target.kind === "map" || target.kind === "set" || target.kind === "optional" || target.kind === "nullish" || target.kind === "user") {
        return expandAlias(target, typeDecls, new Set([...seen, ty.name]));
      }
    }
    return ty;
  }
  if (ty.kind === "optional") {
    const expanded = expandAlias(ty.inner, typeDecls, seen);
    if (expanded.kind === "nullish") return expanded;
    if (expanded.kind === "optional") {
      const mergedNull = optAbsent(ty) === "null" || optAbsent(expanded) === "null";
      const mergedUndef = optAbsent(ty) === "undefined" || optAbsent(expanded) === "undefined";
      if (mergedNull && mergedUndef) return { kind: "nullish", inner: expanded.inner };
      return { ...ty, inner: expanded.inner };
    }
    return { ...ty, inner: expanded };
  }
  if (ty.kind === "nullish") {
    const expanded = expandAlias(ty.inner, typeDecls, seen);
    if (expanded.kind === "nullish") return expanded;
    if (expanded.kind === "optional") return { kind: "nullish", inner: expanded.inner };
    return { kind: "nullish", inner: expanded };
  }
  if (ty.kind === "array") return { kind: "array", elem: expandAlias(ty.elem, typeDecls, seen) };
  if (ty.kind === "tuple") return { kind: "tuple", elems: ty.elems.map(e => expandAlias(e, typeDecls, seen)) };
  if (ty.kind === "set") return { kind: "set", elem: expandAlias(ty.elem, typeDecls, seen) };
  if (ty.kind === "map") return { kind: "map", key: expandAlias(ty.key, typeDecls, seen), value: expandAlias(ty.value, typeDecls, seen) };
  return ty;
}

/** Primitive aliases (number/boolean/string) keep their names in declarations
 *  but use their underlying primitive types in expressions so truthiness,
 *  negation, string comparison, and arithmetic lower with full primitive
 *  semantics (#434). Optional/nullish payloads need the same treatment for
 *  falsy-value checks; collection elements are resolved when read. */
function primitiveValueType(ty: Ty, typeDecls: TypeDeclInfo[], seen: Set<string> = new Set()): Ty {
  if (ty.kind === "optional") return { ...ty, inner: primitiveValueType(ty.inner, typeDecls, seen) };
  if (ty.kind === "nullish") return { kind: "nullish", inner: primitiveValueType(ty.inner, typeDecls, seen) };
  if (ty.kind !== "user" || seen.has(ty.name)) return ty;
  const decl = declOfDotted(typeDecls, ty.name);
  if (decl?.kind === "alias" && decl.aliasOfTy) {
    const target = primitiveValueType(decl.aliasOfTy, typeDecls, new Set([...seen, ty.name]));
    if (target.kind === "int" || target.kind === "nat" || target.kind === "real" ||
        target.kind === "bool" || target.kind === "string") {
      return target;
    }
  }
  return ty;
}

function getDiscriminant(ctx: Ctx, typeName: string): string | undefined {
  return findDecl(ctx, typeName)?.discriminant;
}

// ── Equality hazard: structural in the proof vs reference at runtime ─────────
// `===`/`!==` is modeled as Dafny structural equality, but the SAME TypeScript
// runs `===` as JS *reference* equality on objects/arrays. The two agree only
// when the operand is a primitive at runtime: number / string / bool, or a
// string-union enum (which runs as a plain string). Records, discriminated
// unions, arrays, maps, sets, and unresolved generics are reference-compared at
// runtime, so a structural proof over them is unsound. Returns true for those.
function refEqHazard(ty: Ty, typeDecls: TypeDeclInfo[]): boolean {
  if (ty.kind === "array" || ty.kind === "map" || ty.kind === "set" || ty.kind === "tuple") return true;
  if (ty.kind === "user") {
    const decl = declOfDotted(typeDecls, ty.name);
    if (!decl) return true;                          // generic type parameter / unknown → assume reference
    if (decl.kind === "string-union") return false;  // runs as a JS string → `===` is structural
    if (decl.kind === "alias") return decl.aliasOfTy ? refEqHazard(decl.aliasOfTy, typeDecls) : false;
    return true;                                     // record / discriminated-union → reference at runtime
  }
  return false;                                      // primitives, optional, unknown, fn, void
}

const _warnedRefEq = new Set<string>();
function warnRefEq(op: string, l: Ty, r: Ty): void {
  const label = (t: Ty) => t.kind === "user" ? t.name : t.kind;
  const msg = `'${op}' compares non-primitive operands (${label(l)} ${op} ${label(r)}): structural equality in the proof, but reference equality when this TypeScript runs. Sound only if operands are primitives or a canonical (string/number) encoding; otherwise compare via an explicit structural equals.`;
  if (_warnedRefEq.has(msg)) return;
  _warnedRefEq.add(msg);
  console.error(`WARNING: ${msg}`);
}

/** A type ts-morph handed us that LemmaScript hasn't modeled: contains
 *  `unknown` (TS `any`), or a `user` type whose name isn't a known declaration
 *  (an opaque expanded union like `"AssistantMsg | ToolMsg"` that ts-morph
 *  produced by expanding an alias LS shadows via declare-type). Used by
 *  `case "let"` to decide when LS's own `init.ty` is the better source of
 *  structure. */
function isUnmodeledTy(ty: Ty, typeDecls: TypeDeclInfo[]): boolean {
  if (ty.kind === "unknown") return true;
  if (ty.kind === "optional" || ty.kind === "nullish") return isUnmodeledTy(ty.inner, typeDecls);
  if (ty.kind === "array") return isUnmodeledTy(ty.elem, typeDecls);
  if (ty.kind === "tuple") return ty.elems.some(e => isUnmodeledTy(e, typeDecls));
  if (ty.kind === "set") return isUnmodeledTy(ty.elem, typeDecls);
  if (ty.kind === "map") return isUnmodeledTy(ty.key, typeDecls) || isUnmodeledTy(ty.value, typeDecls);
  if (ty.kind === "user") return declOfTy(typeDecls, ty) === undefined;
  return false;
}

/** A `user` type that resolves to a string-union declare-type — runs as a plain
 *  string at runtime, so it's a refinement of `string`, not an opaque blob. */
function isStringUnionTy(ty: Ty, typeDecls: TypeDeclInfo[]): boolean {
  return declOfTy(typeDecls, ty)?.kind === "string-union";
}

/** Whether ts-morph widened a string-union initializer to the declared string
 *  shape. Inferred optional locals need the same rescue as bare locals:
 *  `Option<string>` from TS must not erase an `Option<Color>` initializer. */
function isWidenedStringUnionTy(declTy: Ty, initTy: Ty, typeDecls: TypeDeclInfo[]): boolean {
  if (declTy.kind === "string" && isStringUnionTy(initTy, typeDecls)) return true;
  if (declTy.kind === "optional" && initTy.kind === "optional") {
    return isWidenedStringUnionTy(declTy.inner, initTy.inner, typeDecls);
  }
  return false;
}

/** Infer quantifier variable type from usage in body.
 *  If the variable is used as a map/set key (e.g. map.has(k), map.get(k)),
 *  return the collection's key type. Otherwise return null (default to int). */
function inferQuantVarType(varName: string, body: RawExpr, ctx: Ctx): Ty | null {
  // Spec membership uses a binary node (`x in collection`), unlike the
  // executable `.has(x)` / `.includes(x)` calls handled below. Infer the
  // quantified variable from the RHS collection so documented forms such as
  // `forall(x, x in \result ==> ...)` do not silently fall back to `int`.
  if (body.kind === "binop" && body.op === "in" &&
      body.left.kind === "var" && body.left.name === varName) {
    const collectionTy = resolveExpr(body.right, ctx).ty;
    if (collectionTy.kind === "map") return collectionTy.key;
    if (collectionTy.kind === "set" || collectionTy.kind === "array") return collectionTy.elem;
  }
  // Look for membership/lookup builtins (map.has(k), map.get(k),
  // array.includes(k) — registry `argIsKey`) where k is our variable
  if (body.kind === "call" && body.fn.kind === "field" &&
      body.args.length === 1 && body.args[0].kind === "var" && body.args[0].name === varName) {
    const objTy = lookupFlow(ctx, body.fn.obj.kind === "var" ? body.fn.obj.name : "");
    const id = objTy ? recognizeBuiltin(objTy, body.fn.field) : null;
    if (id && builtinSpec(id).argIsKey && objTy) {
      if (objTy.kind === "map") return objTy.key;
      if (objTy.kind === "set") return objTy.elem;
      if (objTy.kind === "array") return objTy.elem;
    }
  }
  // Recurse into subexpressions
  if (body.kind === "binop") {
    return inferQuantVarType(varName, body.left, ctx) ?? inferQuantVarType(varName, body.right, ctx);
  }
  if (body.kind === "unop") return inferQuantVarType(varName, body.expr, ctx);
  if (body.kind === "call") {
    for (const a of body.args) { const r = inferQuantVarType(varName, a, ctx); if (r) return r; }
    return inferQuantVarType(varName, body.fn, ctx);
  }
  if (body.kind === "field") return inferQuantVarType(varName, body.obj, ctx);
  if (body.kind === "index") {
    return inferQuantVarType(varName, body.obj, ctx) ?? inferQuantVarType(varName, body.idx, ctx);
  }
  if (body.kind === "conditional") {
    return inferQuantVarType(varName, body.cond, ctx) ??
      inferQuantVarType(varName, body.then, ctx) ?? inferQuantVarType(varName, body.else, ctx);
  }
  if ((body.kind === "forall" || body.kind === "exists") && body.var !== varName) {
    return inferQuantVarType(varName, body.body, ctx);
  }
  if (body.kind === "arrayLiteral") {
    for (const el of body.elems) { const r = inferQuantVarType(varName, el, ctx); if (r) return r; }
  }
  if (body.kind === "record") {
    if (body.spread) { const r = inferQuantVarType(varName, body.spread, ctx); if (r) return r; }
    for (const f of body.fields) { const r = inferQuantVarType(varName, f.value, ctx); if (r) return r; }
  }
  if (body.kind === "recordMerge") {
    return inferQuantVarType(varName, body.base, ctx) ?? inferQuantVarType(varName, body.override, ctx);
  }
  return null;
}

function classifyCall(fn: RawExpr, ctx: Ctx): CallKind {
  if (fn.kind === "var" && binding(ctx.env, fn.name))
    return lookupFlow(ctx, fn.name)?.kind === "fn" ? "pure" : "method";
  if (fn.kind === "field" && fn.obj.kind === "var" && fn.obj.name === "Math") return "pure";
  if (fn.kind === "field" && fn.obj.kind === "var" && fn.obj.name === "Array" && fn.field === "isArray") return "pure";
  if (fn.kind === "field" && fn.obj.kind === "var" && fn.obj.name === "String" && fn.field === "fromCharCode") return "pure";
  if (fn.kind === "field" && fn.obj.kind === "var" && fn.obj.name === "Number" && fn.field === "isSafeInteger") return "pure";
  if (fn.kind === "var" && (ctx.inSpec || ctx.inLambda) && ctx.pureFns.has(fn.name)) return "spec-pure";
  // Effectively pure bare-name externs are function calls. Impure externs are
  // lifted to statement-level method binds so repeated invocations remain
  // independent. A method call cannot occur in a spec or lambda expression.
  if (fn.kind === "var") {
    const ext = ctx.externs.get(fn.name);
    if (ext) {
      if (!ext.impure) return "pure";
      if (ctx.inSpec) throw new Error(`impure extern ${fn.name} cannot be called from a specification`);
      if (ctx.inLambda) throw new Error(`impure extern ${fn.name} cannot be called from a lambda`);
      return "method";
    }
  }
  if (fn.kind === "var" && ctx.inSpec) {
    // Not a known pure function — could be external (Lean-defined spec helper).
    // Pass through as "pure" and let Lean catch any errors.
    return "pure";
  }
  if (fn.kind === "var") return "method";
  return "unknown";
}

// ── Call resolution helpers ─────────────────────────────────

/** Infer lambda param types from function-typed parameters of named callees
 *  (e.g., a `Comparator = (a, b) => bool` parameter propagates structured `Ty`
 *  directly to the lambda's inline params without string round-tripping). */
function inferLambdaParamTypes(fn: TExpr, rawArgs: RawExpr[], ctx?: Ctx): RawExpr[] {
  // Named-callee propagation: when an argument position expects a function
  // type, infer the lambda's param types from that function type. Aliases
  // (e.g., `Comparator`) are expanded via the typeDecls.
  if (fn.kind === "var" && ctx?.fnParams.has(fn.name) && !binding(ctx.env, fn.name)) {
    const paramTys = ctx.fnParams.get(fn.name)!;
    return rawArgs.map((a, i) => {
      if (a.kind !== "lambda" || i >= paramTys.length) return a;
      let pTy = paramTys[i];
      if (pTy.kind === "user") {
        const decl = declOf(ctx.typeDecls, (pTy as any).name);
        if (decl?.kind === "alias" && decl.aliasOfTy) pTy = decl.aliasOfTy;
        else if (decl?.kind === "alias" && decl.aliasOf) pTy = parseSpecType(decl.aliasOf);
      }
      if (pTy.kind !== "fn") return a;
      const updatedParams = a.params.map((p, idx) =>
        p.type || p.tsType || idx >= pTy.params.length ? p : { ...p, type: pTy.params[idx] });
      return { ...a, params: updatedParams };
    });
  }
  return rawArgs;
}

let callbackCounter = 0;

function callbackDefaultState(ty: Ty, ctx: Ctx, seen = new Set<string>()): "missing" | "defined" | "optional" | "unknown" {
  if (ty.kind === "void") return "missing";
  if (ty.kind === "null") return "defined";
  if (ty.kind === "optional") return optAbsent(ty) === "null" ? "defined" : "optional";
  if (ty.kind === "nullish") return "optional";
  if (ty.kind === "unknown") return "unknown";
  if (ty.kind !== "user" || ty.name === "null") return "defined";
  if (seen.has(ty.name)) return "unknown";
  const decl = declOfDotted(ctx.typeDecls, ty.name);
  if (decl?.kind === "alias" && decl.aliasOfTy)
    return callbackDefaultState(decl.aliasOfTy, ctx, new Set([...seen, ty.name]));
  return decl && decl.kind !== "opaque" ? "defined" : "unknown";
}

/** Bind an inline callback against its actual JavaScript argument list.
 * Rest is a symbolic argument pack: observing its length or a fixed position
 * needs no heterogeneous array. Unobserved slots disappear without inspecting
 * identifier spellings or dropping any source computation. */
function resolveCallback(e: Extract<RawExpr, { kind: "lambda" }>, actual: Ty[], baseArity: number, ctx: Ctx): TExpr {
  const id = callbackCounter++;
  const used = actual.map(() => false);
  const defaults = actual.map(ty => callbackDefaultState(ty, ctx));
  const slots = actual.map((ty, i) => {
    const p = e.params[i];
    return {
      name: p && !p.rest && !(p.defaultValue && defaults[i] === "missing") ? p.name : freshName(`_callbackArg${id}_${i}`),
      ty: p && !p.rest && (p.type || p.tsType) ? (p.type ?? parseSpecType(p.tsType!))
        : ty.kind === "nat" ? { ...ty, kind: "int" as const } : ty,
    };
  });
  const read = (i: number): TExpr => {
    if (i >= slots.length) return { kind: "var", name: "undefined", ty: { kind: "void" } };
    used[i] = true;
    return { kind: "var", ...slots[i] };
  };
  const executesDefault = (i: number) => !!e.params[i].defaultValue &&
    (i >= actual.length || defaults[i] === "missing");
  const ready = new Set<number>();
  const eagerReads = new Set<number>();
  let captures: Set<number> | undefined;
  const prefix: TStmt[] = [];
  const pending = new Map<number, { init: TExpr; captures: Set<number> }>();

  // All parameter names are in scope before any initializer. The frames are
  // binding identities; nested declarations shadow them through ordinary lookup.
  let env = ctx.env;
  const frames = e.params.map((p, i): Env => {
    const paramTy: Ty = executesDefault(i)
      ? expandAlias(
          p.inferredType ?? p.type ?? (p.inferredTsType ?? p.tsType ? parseSpecType((p.inferredTsType ?? p.tsType)!) : { kind: "unknown" }),
          ctx.typeDecls,
        )
      : p.rest ? { kind: "unknown" } : slots[i]?.ty ?? { kind: "void" };
    const frame: Env = {
      name: p.name, parent: env,
      ty: paramTy,
      onRead: () => {
        captures?.add(i);
        // A forward reference must never resolve to an outer variable if
        // ordinary backend lowering cannot represent its initialization order.
        if (!ready.has(i)) {
          frame.emittedName ??= freshName(`_callbackParam${id}_${i}`);
          // Keep the read itself: e.g. !array can later fold to false and erase
          // an unresolved reference. An ordinary let retains the scope check.
          if (!captures && !eagerReads.has(i)) {
            eagerReads.add(i);
            prefix.push({ kind: "let", name: freshName(`_callbackRead${id}_${i}`), ty: frame.ty,
              mutable: false, init: { kind: "var", name: frame.emittedName, ty: frame.ty } });
          }
        }
        if (!p.rest && !executesDefault(i) && i < actual.length) used[i] = true;
      },
      get argumentPack() {
        // Folding an eager read of an uninitialized rest binding to a constant
        // would erase a JavaScript error. Leave that read to ordinary lowering.
        return p.rest && (ready.has(i) || captures)
          ? { length: Math.max(0, actual.length - i), at: (k: number) => read(i + k) } : undefined;
      },
      get value() {
        return !p.rest && !executesDefault(i) && i >= actual.length && (ready.has(i) || captures)
          ? { kind: "var" as const, name: "undefined", ty: { kind: "void" as const } } : undefined;
      },
    };
    env = frame;
    return frame;
  });
  const emit = (i: number, init: TExpr) => {
    const frame = frames[i];
    prefix.push({ kind: "let", name: frame.emittedName ?? frame.name, ty: frame.ty, mutable: false, init });
    ready.add(i);
  };
  const flush = () => {
    let progress = true;
    while (progress) {
      progress = false;
      for (const [i, p] of pending) {
        if (![...p.captures].every(j => ready.has(j))) continue;
        emit(i, p.init);
        pending.delete(i);
        progress = true;
      }
    }
  };
  for (const [i, p] of e.params.entries()) {
    if (executesDefault(i)) {
      // Only literal lambda creation is deferred; all source computations keep
      // their order. Resolution is synchronous, so this local collector also
      // sees reads through nested lambdas without threading capture maps in Ctx.
      captures = p.defaultValue!.kind === "lambda" ? new Set<number>() : undefined;
      const init = resolveExpr(p.defaultValue!, { ...ctx, env, inLambda: true });
      const dependencies = captures;
      captures = undefined;
      if (!frames[i].emittedName) frames[i].ty = init.ty;
      if (dependencies) pending.set(i, { init, captures: dependencies });
      else emit(i, init);
    } else {
      // A supplied non-optional value never evaluates a default. An Option
      // cannot distinguish null from undefined, and an unknown value may be
      // either; dropping the initializer could erase a call obligation.
      if (p.defaultValue && defaults[i] === "optional") {
        throw new Error(`callback default for '${p.name}' needs a distinction between null and undefined`);
      }
      if (p.defaultValue && defaults[i] === "unknown") {
        throw new Error(`callback default for '${p.name}' needs a known argument type to decide whether the initializer executes`);
      }
      // Supplied argument slots are backend lambda parameters. A forward source
      // reference needs its own local binding, initialized at the right position.
      if (frames[i].emittedName && !p.rest && i < actual.length) emit(i, read(i));
      else ready.add(i);
    }
    flush();
  }
  // Cycles and uses before closure construction stay in ordinary lowering.
  // Hygienic names make unsupported scope references backend errors, rather
  // than silently capturing an unrelated outer binding. No source call moves.
  for (const [i, p] of pending) emit(i, p.init);
  const returnTy: Ty = e.returnTy ?? (e.returnTsType ? parseSpecType(e.returnTsType) : { kind: "unknown" });
  const lambdaCtx = { ...ctx, env, flow: leaveScope(ctx.flow, e.params.map(p => p.name)), inLambda: true, returnTy };
  const body = [...prefix, ...(Array.isArray(e.body) ? resolveBlock(e.body, lambdaCtx)
    : [{ kind: "return" as const, value: resolveExpr(e.body, lambdaCtx) }])];
  const arity = Math.max(baseArity, used.lastIndexOf(true) + 1);
  const params = slots.slice(0, arity);
  const ty: Ty = (e.returnTy || e.returnTsType) ? { kind: "fn", params: params.map(p => p.ty), result: returnTy } : { kind: "unknown" };
  return { kind: "lambda", params, body, ty };
}

function callbackContext(fn: TExpr, initial?: TExpr): { actual: Ty[]; baseArity: number } | undefined {
  if (fn.kind !== "field") return undefined;
  const id = recognizeBuiltin(fn.obj.ty, fn.field);
  if (!id) return undefined;
  const spec = builtinSpec(id);
  const actual = callbackArgumentTypes(spec, fn.obj.ty, initial?.ty);
  return actual && spec.hof ? { actual, baseArity: callbackBaseArity(spec.hof.shape) } : undefined;
}

function argumentPack(e: RawExpr, ctx: Ctx): Env["argumentPack"] {
  const entry = e.kind === "var" ? binding(ctx.env, e.name) : undefined;
  const pack = entry?.argumentPack;
  if (pack) entry.onRead?.();
  return pack;
}

/** A defined-check filter predicate: `(x) => x !== undefined`, `(x) => x !== null`,
 *  or loose `(x) => x != null` / `(x) => x != undefined`. Returns which sentinel
 *  the filter removes so `filterSome` only fires when it matches the array
 *  element's absent sentinel (`#304`). */
function definedCheckRawLambdaSentinel(raw: RawExpr): "undefined" | "null" | "both" | null {
  if (raw.kind !== "lambda" || raw.params.length !== 1) return null;
  const p = raw.params[0].name;
  const body = Array.isArray(raw.body)
    ? (raw.body.length === 1 && raw.body[0].kind === "return" ? raw.body[0].value : null)
    : raw.body;
  if (!body || body.kind !== "binop" || (body.op !== "!==" && body.op !== "!=")) return null;
  const isParam = (x: RawExpr) => x.kind === "var" && x.name === p;
  const sentinelOf = (x: RawExpr): "undefined" | "null" | null =>
    x.kind === "var" && (x.name === "undefined" || x.name === "null") ? x.name : null;
  const s = isParam(body.left) ? sentinelOf(body.right) : isParam(body.right) ? sentinelOf(body.left) : null;
  if (!s) return null;
  return body.op === "!=" ? "both" : s;
}

/** Coerce call arguments to their declared parameter slots and pad missing optional args. */
function coerceCallArgs(args: TExpr[], fn: TExpr, ctx: Ctx): TExpr[] {
  if (fn.kind !== "var" || binding(ctx.env, fn.name) || !ctx.fnParams.has(fn.name)) return args;
  const paramTys = ctx.fnParams.get(fn.name)!;
  args = args.map((a, i) => {
    if (i >= paramTys.length) return a;
    return coerceToTargetTy(a, paramTys[i], ctx.typeDecls);
  });
  // Pad missing optional/nullish args with undefined (None / Nullish.Undefined)
  for (let i = args.length; i < paramTys.length; i++) {
    if (paramTys[i].kind === "optional" || paramTys[i].kind === "nullish") {
      args.push({ kind: "var" as const, name: "undefined", ty: paramTys[i] });
    }
  }
  return args;
}

/** Join Math.min/max operands without losing bigint or depending on their order. */
function minMaxNumericTy(types: Ty[], name: string): Ty {
  for (const ty of types) {
    if (isBigInt(ty)) throw new Error(`${name} does not accept bigint operands (JavaScript throws TypeError)`);
    if (ty.kind !== "int" && ty.kind !== "nat" && ty.kind !== "real")
      throw new Error(`${name} requires numeric operands, got ${tyToCanonical(ty)}`);
  }
  return types.some(ty => ty.kind === "real") ? { kind: "real" }
    : types.length > 0 && types.every(ty => ty.kind === "nat") ? { kind: "nat" } : { kind: "int" };
}

/** Resolve the concat tree built by extract for Math.min/max spreads. Numeric
 *  literal segments are sequences even when their elements mix int/nat/real;
 *  ordinary array inference would turn those into heterogeneous tuples.
 *  Empty literals contribute no operand type to the surrounding concat. */
function resolveMinMaxSequence(raw: RawExpr, ctx: Ctx, name: string): { expr: TExpr; types: Ty[] } {
  if (raw.kind === "binop" && raw.op === "arrayConcat") {
    const left = resolveMinMaxSequence(raw.left, ctx, name);
    const right = resolveMinMaxSequence(raw.right, ctx, name);
    const types = [...left.types, ...right.types];
    return { expr: { kind: "binop", op: "arrayConcat", left: left.expr, right: right.expr,
      ty: { kind: "array", elem: minMaxNumericTy(types, name) } }, types };
  }
  if (raw.kind === "arrayLiteral") {
    const elems = raw.elems.map(e => resolveExpr(e, ctx));
    const types = elems.map(e => e.ty);
    return { expr: { kind: "arrayLiteral", elems,
      ty: { kind: "array", elem: minMaxNumericTy(types, name) } }, types };
  }
  const expr = resolveExpr(raw, ctx);
  if (expr.ty.kind !== "array") throw new Error(`${name} spread requires a numeric array`);
  minMaxNumericTy([expr.ty.elem], name);
  return { expr, types: [expr.ty.elem] };
}

/** True when Dafny/Lean structural equality agrees with JS SameValueZero
 *  (primitives, string-union enums, and optional/nullish wrappers thereof).
 *  Reference types (arrays, records, unions, maps, sets, functions) and
 *  unconstrained generics/unknown fail closed. */
function hasJsValueEquality(ty: Ty, typeDecls: TypeDeclInfo[], seen = new Set<string>()): boolean {
  switch (ty.kind) {
    case "int": case "nat": case "real": case "bool": case "string": case "void": case "null":
      return true;
    case "optional": case "nullish":
      return hasJsValueEquality(ty.inner, typeDecls, seen);
    case "user": {
      if (seen.has(ty.name)) return false;
      const decl = declOfDotted(typeDecls, ty.name);
      if (!decl) return false;
      if (decl.kind === "string-union") return true;
      if (decl.kind === "alias" && decl.aliasOfTy) {
        return hasJsValueEquality(decl.aliasOfTy, typeDecls, new Set([...seen, ty.name]));
      }
      return false;
    }
    default:
      return false;
  }
}

type ConflationClasses = {
  absent: "null" | "undefined" | "both" | null;
  numeric: "number" | "bigint" | null;
};

/** Classify an element type along the two representation axes that can silently
 *  conflate distinct JS values under a single backend representation:
 *   - sentinel representation (`null` | `undefined` | `both`)
 *   - numeric representation (`number` | `bigint`, including wrapped payloads) */
function classifyConflation(raw: Ty, typeDecls: TypeDeclInfo[]): ConflationClasses {
  const t = primitiveValueType(expandAlias(raw, typeDecls), typeDecls);
  const absent: ConflationClasses["absent"] =
    t.kind === "nullish" || (t.kind === "optional" && t.fromNullish) ? "both"
    : t.kind === "optional" ? optAbsent(t)
    : t.kind === "null" ? "null"
    : t.kind === "void" ? "undefined"
    : null;
  const u = (t.kind === "optional" || t.kind === "nullish") ? t.inner : t;
  const numeric: ConflationClasses["numeric"] =
    isBigInt(u) ? "bigint"
    : (u.kind === "int" || u.kind === "nat" || u.kind === "real") ? "number"
    : null;
  return { absent, numeric };
}

function conflationFromClasses(
  rawA: Ty, a: ConflationClasses,
  rawB: Ty, b: ConflationClasses,
): string | null {
  if (a.absent && b.absent && a.absent !== b.absent) {
    return `mixing ${tyToCanonical(rawA)} and ${tyToCanonical(rawB)} conflates null and undefined`;
  }
  if (a.numeric && b.numeric && a.numeric !== b.numeric) {
    return `mixing ${tyToCanonical(rawA)} and ${tyToCanonical(rawB)} conflates number and bigint`;
  }
  return null;
}

/** Return a reason string if concatenating arrays with element types `rawA` and `rawB`
 *  would silently conflate distinct JS values under a single backend representation
 *  (e.g. `null` vs `undefined` in `Option<T>`, or `number` vs `bigint` in `int`).
 *  Leaves non-conflating spreads (like `TaskId` vs `int` or `seq<int>` vs `seq<nat>`) alone. */
function arrayConcatConflation(rawA: Ty, rawB: Ty, typeDecls: TypeDeclInfo[]): string | null {
  return conflationFromClasses(
    rawA, classifyConflation(rawA, typeDecls),
    rawB, classifyConflation(rawB, typeDecls),
  );
}

/** Normalize a value-equality element type for compatibility comparison:
 *  unwrap aliases (including primitive aliases like `type TaskId = number`) and
 *  widen `nat` to `int` while keeping `big`, `absent`, and `fromNullish` distinct. */
function normalizeValueEqTy(ty: Ty, typeDecls: TypeDeclInfo[]): Ty {
  const t = primitiveValueType(expandAlias(ty, typeDecls), typeDecls);
  if (t.kind === "nat") return t.big ? { kind: "int", big: true } : { kind: "int" };
  if (t.kind === "string") return { kind: "string" };
  if (t.kind === "optional") return { ...t, inner: normalizeValueEqTy(t.inner, typeDecls) };
  if (t.kind === "nullish") return { kind: "nullish", inner: normalizeValueEqTy(t.inner, typeDecls) };
  return t;
}

/** Collect non-empty leaf segments of an array expression (splitting `arrayConcat`). */
function collectArrayConcatLeaves(e: TExpr): TExpr[] {
  if (e.kind === "binop" && e.op === "arrayConcat") {
    return [...collectArrayConcatLeaves(e.left), ...collectArrayConcatLeaves(e.right)];
  }
  if (e.kind === "arrayLiteral" && e.elems.length === 0) return [];
  return [e];
}

/** True when two normalized value-equality leaf element types can share a single
 *  backend sequence representation without conflating distinct JS Set entries. */
function setSpreadElemsCompatible(a: Ty, b: Ty): boolean {
  if (tyEqual(a, b)) return true;
  const sentinelFits = (opt: Ty, sent: Ty): boolean =>
    opt.kind === "optional" && !opt.fromNullish && (
      (sent.kind === "null" && optAbsent(opt) === "null") ||
      (sent.kind === "void" && optAbsent(opt) === "undefined")
    );
  return sentinelFits(a, b) || sentinelFits(b, a);
}

/** Verify that `[...new Set(arr)]` preserves JS SameValueZero distinctions across
 *  both TypeScript's inferred element type and every leaf segment of `arr`. */
function assertSetSpreadPreservesJsEquality(arr: TExpr, inferredElem: Ty | undefined, typeDecls: TypeDeclInfo[]): void {
  const err = (detail: string) =>
    new Error(`Spreading new Set(...) into an array requires value-equality elements (${detail})`);
  const normInferred = inferredElem ? normalizeValueEqTy(inferredElem, typeDecls) : undefined;
  if (normInferred && !hasJsValueEquality(normInferred, typeDecls)) {
    throw err(`got ${tyToCanonical(inferredElem!)}; JavaScript Set compares non-primitives by reference or distinguishes mixed types`);
  }
  const leaves = collectArrayConcatLeaves(arr);
  let common: Ty | null = null;
  for (const leaf of leaves) {
    const leafTy = expandAlias(leaf.ty, typeDecls);
    if (leafTy.kind !== "array") throw err(`got non-array segment ${tyToCanonical(leafTy)}`);
    const elem = normalizeValueEqTy(leafTy.elem, typeDecls);
    if (!hasJsValueEquality(elem, typeDecls)) {
      throw err(`got ${tyToCanonical(leafTy.elem)}; JavaScript Set compares non-primitives by reference`);
    }
    if (normInferred?.kind === "nullish" && elem.kind !== "nullish") {
      throw err(`mixed null/undefined segments (${tyToCanonical(leafTy.elem)} in ${tyToCanonical(inferredElem!)}) cannot be deduplicated without Nullish<T> storage`);
    }
    if (!common) {
      common = elem;
    } else if (!setSpreadElemsCompatible(common, elem)) {
      throw err(`mixed segment element types ${tyToCanonical(common)} and ${tyToCanonical(elem)} would conflate distinct JS values`);
    } else if ((common.kind === "null" || common.kind === "void") && elem.kind === "optional") {
      common = elem;
    }
  }
}

/** Verify that a `Set` element type uses JS value equality (SameValueZero
 *  agrees with structural backend equality). Rejects objects, arrays, tuples,
 *  records, unions, functions, `unknown`, and unconstrained generics. */
function assertSetElemHasJsValueEquality(elemTy: Ty, typeDecls: TypeDeclInfo[]): void {
  const norm = normalizeValueEqTy(elemTy, typeDecls);
  if (!hasJsValueEquality(norm, typeDecls)) {
    throw new Error(
      `new Set(...) requires value-equality elements (got ${tyToCanonical(elemTy)}; JavaScript Set compares non-primitives by reference or distinguishes mixed types)`,
    );
  }
}

/** Verify that constructing `new Set<targetElem>(source)` from an array or
 *  existing `Set` preserves JS value equality and does not silently widen a
 *  narrower storage representation (e.g. `Option<T>` into `Nullish<T>`). */
function assertSetSourceCompatible(
  sourceElem: Ty,
  targetElem: Ty | undefined,
  typeDecls: TypeDeclInfo[],
  sourceKind: "array" | "Set",
  allowEmpty = false,
): void {
  const expandedTarget = targetElem ? expandAlias(targetElem, typeDecls) : undefined;
  if (expandedTarget) {
    assertSetElemHasJsValueEquality(expandedTarget, typeDecls);
  }
  if (allowEmpty) return;
  const expandedSource = expandAlias(sourceElem, typeDecls);
  assertSetElemHasJsValueEquality(expandedSource, typeDecls);
  if (expandedTarget) {
    const conflation = arrayConcatConflation(expandedSource, expandedTarget, typeDecls);
    if (conflation) {
      throw new Error(`Cannot widen ${sourceKind} into new Set(...): ${conflation}`);
    }
    if (expandedTarget.kind === "nullish" && expandedSource.kind !== "nullish") {
      throw new Error(
        `Cannot widen ${sourceKind} of ${tyToCanonical(sourceElem)} into Set<${tyToCanonical(targetElem!)}> without converting elements to Nullish`,
      );
    }
  }
}

/** Resolve an array/call spread segment (`...expr`). Spreading `new Set(...)`
 *  deduplicates in JS insertion order via `seqDistinct` rather than round-tripping
 *  through an unordered `set`/`Std.HashSet`. Restricted to element types whose
 *  modeled equality agrees with JS SameValueZero. */
function resolveSpreadSegment(rawArg: RawExpr, ctx: Ctx): TExpr {
  let inner = rawArg.kind === "nonNull" ? rawArg.expr : rawArg;
  const setCloneTargets: Ty[] = [];
  while (inner.kind === "setClone") {
    if (inner.elemType) setCloneTargets.push(inner.elemType);
    inner = inner.expr.kind === "nonNull" ? inner.expr.expr : inner.expr;
  }
  const distinct = (arr: TExpr, ty: Ty, inferredElem?: Ty): TExpr => {
    if (ty.kind !== "array") {
      throw new Error(`Spreading new Set(...) into an array requires value-equality elements (got ${tyToCanonical(ty)})`);
    }
    assertSetSpreadPreservesJsEquality(arr, inferredElem ?? ty.elem, ctx.typeDecls);
    for (const target of setCloneTargets) {
      assertSetSourceCompatible(inferredElem ?? ty.elem, target, ctx.typeDecls, "Set");
    }
    return { kind: "seqDistinct", expr: arr, ty };
  };
  if (inner.kind === "setFromArray") {
    const arr = resolveExpr(inner.expr, ctx);
    const arrTy = expandAlias(arr.ty, ctx.typeDecls);
    if (arrTy.kind !== "array") throw new Error(`new Set(...) expects an array argument (got ${arrTy.kind})`);
    return distinct(arr, arrTy, inner.elemType);
  }
  if (inner.kind === "emptyCollection" && inner.collectionType === "Set") {
    const setTy = expandAlias(inner.type ?? parseSpecType(inner.tsType), ctx.typeDecls);
    const setElem = setTy.kind === "set" ? setTy.elem : undefined;
    const expectedTy: Ty | null = setElem && setElem.kind !== "unknown"
      ? { kind: "array", elem: setElem } : null;
    const elems = inner.initElems ?? [];
    const arr = resolveExpr({ kind: "arrayLiteral", elems }, expectedTy ? { ...ctx, returnTy: expectedTy } : ctx);
    const arrTy = expectedTy ?? arr.ty;
    return elems.length === 0 ? { ...arr, ty: arrTy } : distinct({ ...arr, ty: arrTy }, arrTy, setElem);
  }
  const expr = resolveExpr(rawArg, ctx);
  const exprTy = expandAlias(expr.ty, ctx.typeDecls);
  if (exprTy.kind === "set") {
    throw new Error(
      "Spreading a Set value into an array is not supported because Set<T> is modeled as unordered; use [...new Set(arr)] to deduplicate an array in insertion order",
    );
  }
  if (exprTy.kind !== "array" && exprTy.kind !== "unknown") {
    throw new Error(`Array spread requires an array or new Set(...) (got ${tyToCanonical(exprTy)})`);
  }
  return expr;
}

/** Infer return type for collection/string method calls. */
function inferMethodReturnTy(fn: TExpr, args: TExpr[], ctx: Ctx): Ty {
  if (fn.kind !== "field") return { kind: "unknown" };
  // `Array.isArray(x)` always returns boolean. narrow.ts recognizes this call as
  // a discriminator predicate when `x` has type of a synthesized array-union.
  if (fn.obj.kind === "var" && fn.obj.name === "Array" && fn.field === "isArray") {
    return { kind: "bool" };
  }
  // `String.fromCharCode(n)` is the inverse of `s.charCodeAt(i)`: an int code
  // point in, a one-character string out.
  if (fn.obj.kind === "var" && fn.obj.name === "String" && fn.field === "fromCharCode") {
    return { kind: "string" };
  }
  if (fn.obj.kind === "var" && fn.obj.name === "Number" && fn.field === "isSafeInteger") {
    return { kind: "bool" };
  }
  // Math.* numeric builtins: abs/min/max preserve the operand's numeric type
  // (real if any operand is real); floor/ceil/round/trunc return an integer.
  if (fn.obj.kind === "var" && fn.obj.name === "Math") {
    if (fn.field === "abs" && args.length === 1) return args[0].ty;
    if (fn.field === "min" || fn.field === "max") {
      if (args.length === 0)
        throw new Error(`Math.${fn.field}() with zero arguments returns ${fn.field === "max" ? "-Infinity" : "Infinity"}, which is not supported by the numeric model`);
      return minMaxNumericTy(args.map(a => a.ty), `Math.${fn.field}`);
    }
    // trunc/round are the identity on an integer, so a nat argument stays nat.
    if ((fn.field === "trunc" || fn.field === "round") && args.length === 1 &&
        args[0].ty.kind === "nat") return { kind: "nat" };
    if (["floor", "ceil", "round", "trunc"].includes(fn.field)) return { kind: "int" };
  }
  const objTy = fn.obj.ty;
  const id = recognizeBuiltin(objTy, fn.field);
  if (id) return builtinSpec(id).ret(objTy, args, { inSpec: ctx.inSpec });
  return { kind: "unknown" };
}

/** Look up the type of `field` on `objTy`. Returns `unknown` if not found. */
function lookupFieldTy(rawObjTy: Ty, field: string, ctx: Ctx): { ty: Ty; isDiscriminant: boolean } {
  const objTy = expandAlias(rawObjTy, ctx.typeDecls);
  if (field === "length" && (objTy.kind === "array" || objTy.kind === "string")) {
    return { ty: { kind: "nat" }, isDiscriminant: false };
  }
  if (field === "size" && (objTy.kind === "map" || objTy.kind === "set")) {
    return { ty: { kind: "nat" }, isDiscriminant: false };
  }
  if (ctx.inSpec && field === "keys" && objTy.kind === "map") {
    return { ty: { kind: "set", elem: objTy.key }, isDiscriminant: false };
  }
  if (objTy.kind === "user") {
    const baseTyName = tyBaseName(objTy.name);
    const isDiscriminant = getDiscriminant(ctx, baseTyName) === field;
    const decl = findDecl(ctx, baseTyName);
    if (decl?.kind === "record") {
      const f = decl.fields?.find(f => f.name === field);
      if (f) return { ty: instantiateGenericTy(f.type!, objTy.name, decl.typeParams, ctx.typeDecls), isDiscriminant };
    }
    if (decl?.kind === "discriminated-union" && decl.variants) {
      const matches = decl.variants
        .map(v => v.fields.find(f => f.name === field)?.type)
        .filter((t): t is Ty => t !== undefined)
        .map(t => instantiateGenericTy(t, objTy.name, decl.typeParams, ctx.typeDecls));
      if (matches.length > 0 && matches.every(t => tyEqual(t, matches[0]))) {
        return { ty: matches[0], isDiscriminant };
      }
      return { ty: { kind: "unknown" }, isDiscriminant };
    }
    return { ty: { kind: "unknown" }, isDiscriminant };
  }
  return { ty: { kind: "unknown" }, isDiscriminant: false };
}

// ── Resolve expressions ──────────────────────────────────────

// Fresh-binder counter for the someMatches synthesized by object-spread merge.
let mergeBinder = 0;

/** Expand `{ ...base, ...override }` into a faithful field-wise merge. Driven by
 *  the result record type's fields: an override field wins when present, else the
 *  base's field shows through. `f?:` fields decide presence at runtime (`Some?`);
 *  required fields (including `T | null`) are always copied from the override.
 *  An `Option`-typed override is the whole merge guarded by its tag. */
function resolveRecordMerge(base: RawExpr, override: RawExpr, ctx: Ctx): TExpr {
  const tbase = resolveExpr(base, ctx);
  const tover = resolveExpr(override, ctx);
  const overInner = (tover.ty.kind === "optional" || tover.ty.kind === "nullish") ? tover.ty.inner : tover.ty;
  // Result record type: prefer the override's (an optional/nullish override still merges
  // into its inner type), else the base's.
  const rTy = overInner.kind === "user" ? overInner
            : tbase.ty.kind === "user" ? tbase.ty : null;
  const decl = rTy ? declOfKind(ctx.typeDecls, rTy.name, "record") : undefined;
  if (!rTy || !decl?.fields) {
    throw new Error(`object spread merge { ...a, ...b } needs a known record type for both operands ` +
      `(base: ${tyToCanonical(tbase.ty)}, override: ${tyToCanonical(tover.ty)})`);
  }
  if (tbase.ty.kind === "optional" || tbase.ty.kind === "nullish") {
    throw new Error(`object spread merge with an optional base operand is not supported (base: ${tyToCanonical(tbase.ty)})`);
  }
  const userTy = rTy;
  const fields = decl.fields;
  // Build the merged literal from concrete base/override values, both : userTy.
  const merged = (bv: TExpr, ov: TExpr): TExpr => ({
    kind: "record", spread: null, ty: userTy,
    fields: fields.map(f => {
      const ft = f.type!;
      const ovf: TExpr = { kind: "field", obj: ov, field: f.name, ty: ft };
      // A required key is always copied, even when its value is null/undefined.
      if (!f.optionalKey || (ft.kind !== "optional" && ft.kind !== "nullish")) return { name: f.name, value: ovf };
      const bvf: TExpr = { kind: "field", obj: bv, field: f.name, ty: ft };
      if (ft.kind === "nullish") {
        // `f?: T | null`: override wins unless `ov.f === undefined` (null still overrides!).
        const isUndef: TExpr = {
          kind: "binop", op: "===",
          left: ovf, right: { kind: "var", name: "undefined", ty: { kind: "void" } },
          ty: { kind: "bool" },
        };
        return { name: f.name, value: { kind: "conditional", cond: isUndef, then: bvf, else: ovf, ty: ft } };
      }
      // `f?:` optional key: override field wins iff present, else base's field
      const binder = freshName(`_m${mergeBinder++}`);
      // someBody is the unwrapped present value; transform re-wraps each arm in
      // the backend's Some constructor (Dafny `Some`, Lean `Option.some`).
      return { name: f.name, value: {
        kind: "someMatch", scrutinee: ovf, binder, binderTy: ft.inner,
        someBody: { kind: "var", name: binder, ty: ft.inner }, noneBody: bvf, ty: ft,
      } };
    }),
  });
  if (tover.ty.kind === "nullish" || tover.ty.kind === "optional") {
    // Nullish/optional override: undefined/null spreads nothing → base unchanged.
    return wrapOptionalSpread(tover, userTy, v => merged(tbase, v), tbase, "_mo");
  }
  return merged(tbase, tover);
}

function wrapOptionalSpread(
  spread: TExpr,
  innerTy: Ty,
  onPresent: (val: TExpr) => TExpr,
  onAbsent: TExpr,
  binderPrefix = "_sp",
): TExpr {
  if (spread.ty.kind === "nullish" || (spread.ty.kind === "optional" && spread.ty.fromNullish)) {
    const isPresent: TExpr = {
      kind: "binop", op: "!=",
      left: spread, right: { kind: "var", name: "null", ty: { kind: "null" } },
      ty: { kind: "bool" },
    };
    const unwrapped: TExpr = { kind: "checkedUnwrap", expr: spread, ty: innerTy };
    return { kind: "conditional", cond: isPresent, then: onPresent(unwrapped), else: onAbsent, ty: innerTy };
  }
  const binder = freshName(`${binderPrefix}${mergeBinder++}`);
  return {
    kind: "someMatch", scrutinee: spread, binder, binderTy: innerTy,
    someBody: onPresent({ kind: "var", name: binder, ty: innerTy }),
    noneBody: onAbsent,
    ty: innerTy,
  };
}

/** `rec[k]` where `rec` is a record and `k` an enum of its field names. A *named*
 *  string-union key is a datatype → `match k { case f => rec.f }`; an *inline*
 *  union (`"a" | "b"`, a bare string carrying its members) → an equality chain
 *  `if k === "a" then rec.a else …`. Either way the chain/match covers exactly
 *  the key's values, so a subset key stays sound. Returns null if the shape
 *  doesn't apply (caller falls back to plain index). */
function tryRecordIndexByEnum(obj: TExpr, idx: TExpr, ctx: Ctx): TExpr | null {
  const objTy = obj.ty, keyTy = idx.ty;
  if (objTy.kind !== "user") return null;
  const rec = declOfKind(ctx.typeDecls, objTy.name, "record");
  if (!rec?.fields) return null;
  const fieldByName = new Map(rec.fields.map(f => [f.name, f]));
  const fieldTy = (v: string): Ty => fieldByName.get(v)!.type ?? { kind: "unknown" };
  const field = (v: string): TExpr => ({ kind: "field", obj, field: v, ty: fieldTy(v) });

  // The key's members, and whether it's a datatype (named) or a bare string (inline).
  let values: string[] | null = null;
  let datatype: string | null = null;
  if (keyTy.kind === "user") {
    const keyEnum = declOfKind(ctx.typeDecls, keyTy.name, "string-union");
    if (keyEnum?.values?.length) { values = keyEnum.values; datatype = keyEnum.name; }
  } else if (keyTy.kind === "string" && keyTy.values?.length) {
    values = keyTy.values;
  }
  if (!values || !values.every(v => fieldByName.has(v))) return null;  // key isn't a subset of fields

  if (datatype) {
    return {
      kind: "tagMatch", scrutinee: idx, typeName: datatype,
      cases: values.map(v => ({ variant: v, body: field(v) })), fallthrough: null, ty: fieldTy(values[0]),
    };
  }
  // Inline union: fold right into an equality chain, last member as the bare else.
  let expr: TExpr = field(values[values.length - 1]);
  for (let i = values.length - 2; i >= 0; i--) {
    expr = {
      kind: "conditional", ty: fieldTy(values[i]), then: field(values[i]), else: expr,
      cond: { kind: "binop", op: "===", left: idx, right: { kind: "str", value: values[i], ty: { kind: "string" } }, ty: { kind: "bool" } },
    };
  }
  return expr;
}

function resolveConstEnumMember(obj: RawExpr, name: string, ctx: Ctx): TExpr | undefined {
  if (obj.kind !== "var" || lookup(ctx.env, obj.name)) return undefined;
  const decl = ctx.typeDecls.find(d => d.name === obj.name);
  if (!decl?.constEnumMembers) return undefined;
  const member = decl.constEnumMembers.find(m => m.name === name);
  if (!member) throw new Error(`Unknown const enum member ${obj.name}.${name}`);
  return resolveExpr({ kind: "num", value: member.value }, ctx);
}

/** Resolve collection literal elements against an optional expected element type,
 *  threading `returnTy` for record/union resolution and coercing each element
 *  (string-union enums, real literals, Option/Nullish wrappers, etc.). */
function resolveCoercedElems(rawElems: RawExpr[], elemTy: Ty | null, ctx: Ctx): TExpr[] {
  const elemCtx = elemTy ? { ...ctx, returnTy: elemTy } : ctx;
  return rawElems.map(el => {
    const r = resolveExpr(el, elemCtx);
    return elemTy ? coerceToTargetTy(r, elemTy, ctx.typeDecls) : r;
  });
}

function resolveExpr(e: RawExpr, ctx: Ctx): TExpr {
  const expr = resolveExprInner(e, ctx);
  const out = { ...expr, ty: primitiveValueType(expr.ty, ctx.typeDecls) };
  if ("freshClone" in e && e.freshClone && (out.kind === "var" || out.kind === "field" || out.kind === "index" || out.kind === "call" || out.kind === "seqDistinct")) {
    return { ...out, freshClone: true };
  }
  return out;
}

function resolveExprInner(e: RawExpr, ctx: Ctx): TExpr {
  switch (e.kind) {
    case "var": {
      if (e.name === "undefined") return { kind: "var", name: "undefined", ty: { kind: "void" } };
      if (e.name === "null") return { kind: "var", name: "null", ty: { kind: "null" } };
      const entry = binding(ctx.env, e.name);
      if (entry?.argumentPack) {
        throw new Error(`cannot materialize callback rest parameter '${e.name}'; use its length or a constant indexed read`);
      }
      entry?.onRead?.();
      return entry?.value ?? {
        kind: "var",
        name: entry?.emittedName ?? e.name,
        ty: lookupVarFlow(ctx.flow, entry?.name ?? e.name) ?? entry?.ty ?? { kind: "unknown" },
      };
    }

    case "num":
      if (!Number.isInteger(e.value)) return { kind: "num", value: e.value, ty: { kind: "real" } };
      return { kind: "num", value: e.value, ty: e.value >= 0 ? { kind: "nat" } : { kind: "int" } };

    // Always `int` (never `nat`, even when non-negative), carrying `big` so the
    // surrounding arithmetic picks bigint division semantics — see `isBigInt`.
    case "bigint":
      return { kind: "bigint", value: e.value, ty: { kind: "int", big: true } };

    case "str":
      return { kind: "str", value: e.value, ty: { kind: "string" } };

    case "bool":
      return { kind: "bool", value: e.value, ty: { kind: "bool" } };

    case "nonNull": {
      const expr = resolveExpr(e.expr, ctx);
      // Unwrap optional type; for map.get()!, force to direct access type
      if (expr.kind === "call" && expr.fn.kind === "field" &&
          expr.fn.obj.ty.kind === "map" && expr.fn.field === "get") {
        return { ...expr, ty: expr.fn.obj.ty.value };
      }
      const ty = (expr.ty.kind === "optional" || expr.ty.kind === "nullish") ? expr.ty.inner : expr.ty;
      return { ...expr, ty };
    }

    case "binop": {
      let left = resolveExpr(e.left, ctx);
      // && and ==> narrowing: left-side optional/nullish checks narrow the right side.
      // (For ==>, the premise is assumed in the conclusion — same principle.)
      let rightCtx = ctx;
      let rawRight = e.right;
      if (e.op === "&&" || e.op === "==>") {
        rightCtx = withFlow(ctx, assume(ctx.flow, left, true, flowCtxOf(ctx)));
      } else if (e.op === "||") {
        // Preserve direct single-optional var comparisons (`opt === null || x < opt`,
        // `excludeTag === undefined || getTagId(t) !== excludeTag`) for transform's
        // native mirrored match lowering, as long as the non-optional side doesn't
        // also depend on a variable narrowed by `left` and neither side is `Nullish<T>`;
        // narrow all other RHS shapes via checked reads.
        const orFlow = assume(ctx.flow, left, false, flowCtxOf(ctx));
        const narrowedVars = new Set<string>();
        for (const [k, v] of orFlow.vars) {
          const prev = ctx.flow.vars.get(k);
          if (!prev || !tyEqual(prev, v)) narrowedVars.add(k);
        }
        const leftTy = rawRight.kind === "binop" && rawRight.left.kind === "var" ? lookupFlow(ctx, rawRight.left.name) : undefined;
        const rightTy = rawRight.kind === "binop" && rawRight.right.kind === "var" ? lookupFlow(ctx, rawRight.right.name) : undefined;
        const leftIsOptVar = leftTy?.kind === "optional" && !leftTy.fromNullish;
        const rightIsOptVar = rightTy?.kind === "optional" && !rightTy.fromNullish;
        const isDirectSingleOptCmp =
          rawRight.kind === "binop" &&
          ["===", "!==", "<", "<=", ">", ">="].includes(rawRight.op) &&
          (leftIsOptVar !== rightIsOptVar) &&
          !rawExprMentionsAny(leftIsOptVar ? rawRight.right : rawRight.left, narrowedVars);
        if (!isDirectSingleOptCmp) {
          rightCtx = withFlow(ctx, orFlow);
        }
      }
      if ((e.op === "===" || e.op === "!==" || e.op === "==" || e.op === "!=") &&
          (rawRight.kind === "record" || rawRight.kind === "recordMerge")) {
        const leftUnwrapped = (left.ty.kind === "optional" || left.ty.kind === "nullish") ? left.ty.inner : left.ty;
        if (leftUnwrapped.kind === "user" || leftUnwrapped.kind === "map") {
          rightCtx = { ...rightCtx, returnTy: left.ty };
        }
      }
      let right = resolveExpr(rawRight, rightCtx);
      if (e.op === "===" || e.op === "!==" || e.op === "==" || e.op === "!=") {
        left = coerceStr(left, right.ty, ctx.typeDecls);
        right = coerceStr(right, left.ty, ctx.typeDecls);
        // Spec (`//@`) comparisons are proof-only, so they can't diverge at
        // runtime; only warn on executable code.
        if (!ctx.inSpec && refEqHazard(left.ty, ctx.typeDecls) && refEqHazard(right.ty, ctx.typeDecls)) {
          warnRefEq(e.op, left.ty, right.ty);
        }
      } else if (e.op === "in") {
        const keySlot = right.ty.kind === "map" ? right.ty.key
          : (right.ty.kind === "set" || right.ty.kind === "array") ? right.ty.elem : null;
        if (keySlot) left = coerceToTargetTy(left, keySlot, ctx.typeDecls);
      }
      let ty: Ty = { kind: "unknown" };
      // <==> is bool like the comparisons; unlike ==>, neither side narrows
      // the other (no premise to assume).
      if (["===", "!==", "==", "!=", ">=", "<=", ">", "<", "in", "<==>"].includes(e.op)) ty = { kind: "bool" };
      else if (e.op === "&&") ty = right.ty;
      else if (e.op === "||" && (left.ty.kind === "optional" || left.ty.kind === "nullish")) {
        // || undefined / || null / || nullable preserves the RHS nullability;
        // otherwise yields inner type.
        if (e.right.kind === "var" && e.right.name === "undefined") {
          ty = left.ty.kind === "optional" && optAbsent(left.ty) === "undefined"
            ? left.ty
            : { kind: "optional", inner: left.ty.inner };
        } else if (e.right.kind === "var" && e.right.name === "null") {
          ty = { kind: "optional", inner: left.ty.inner, absent: "null" };
        } else {
          const fallbackTy = (right.ty.kind === "optional" || right.ty.kind === "nullish") ? right.ty : left.ty.inner;
          ({ ty, right } = joinFallbackNumeric(left.ty.inner, right, fallbackTy, ctx.typeDecls));
        }
      }
      else if (e.op === "||" && (
        left.ty.kind === "int" || left.ty.kind === "nat" ||
        left.ty.kind === "string" || left.ty.kind === "bool" ||
        (left.kind === "index" && left.obj.ty.kind === "map" && left.ty.kind !== "unknown")
      ) && e.right.kind === "var" && (e.right.name === "undefined" || e.right.name === "null")) {
        ty = e.right.name === "null"
          ? { kind: "optional", inner: left.ty, absent: "null" }
          : { kind: "optional", inner: left.ty };
      }
      else if (e.op === "||") {
        ({ ty, right } = joinFallbackNumeric(left.ty, right, right.ty));
      }
      else if (e.op === "/") {
        // `number / number` is real (floating-point) division: 3 / 2 === 1.5,
        // never 1 — an integer quotient requires an explicit Math.floor (which
        // lowers to JSFloorDiv). But `bigint / bigint` is genuinely integer
        // division in JS (3n / 2n === 1n), so keep it integer.
        ty = (isBigInt(left.ty) || isBigInt(right.ty)) ? { kind: "int", big: true } : { kind: "real" };
      }
      else if (["+", "-", "*", "%"].includes(e.op)) {
        if (e.op === "+" && (left.ty.kind === "string" || right.ty.kind === "string")) {
          ty = { kind: "string" };
        } else if (left.ty.kind === "real" || right.ty.kind === "real") {
          ty = { kind: "real" };
        } else if (e.op === "-" || left.ty.kind === "int" || right.ty.kind === "int") {
          ty = (isBigInt(left.ty) || isBigInt(right.ty)) ? { kind: "int", big: true } : { kind: "int" };
        } else {
          ty = left.ty;
        }
      }
      else if (["&", "|", "^", "<<", ">>"].includes(e.op)) {
        const leftTy = expandAlias(left.ty, ctx.typeDecls);
        const rightTy = expandAlias(right.ty, ctx.typeDecls);
        const isNumInt = (t: Ty) => (t.kind === "int" || t.kind === "nat") && !isBigInt(t);
        if (isBigInt(leftTy) && isBigInt(rightTy)) {
          ty = { kind: "int", big: true };
        } else if (isNumInt(leftTy) && isNumInt(rightTy)) {
          ty = { kind: "int" };
        }
      }
      else if (e.op === "arrayConcat") {
        const leftTy = expandAlias(left.ty, ctx.typeDecls);
        const rightTy = expandAlias(right.ty, ctx.typeDecls);
        if (leftTy.kind === "array" && rightTy.kind === "array") {
          const conflation = arrayConcatConflation(leftTy.elem, rightTy.elem, ctx.typeDecls);
          if (conflation) {
            throw new Error(`Cannot concatenate arrays: ${conflation}`);
          }
        }
        ty = (left.ty.kind === "array" && left.ty.elem.kind !== "unknown" &&
              !(left.ty.elem.kind === "nat" && right.ty.kind === "array" && right.ty.elem.kind === "int"))
          ? left.ty : right.ty.kind === "array" ? right.ty : left.ty;
      }
      return { kind: "binop", op: e.op, left, right, ty };
    }

    case "unop": {
      let expr = resolveExpr(e.expr, ctx);
      if (e.op === "typeof" && expr.kind === "var") {
        const storage = lookup(ctx.env, expr.name);
        if (storage?.kind === "user" && findSynthArrayUnion(storage.name, ctx.typeDecls)) {
          expr = { ...expr, ty: storage };
        }
      }
      const ty: Ty = e.op === "!" ? { kind: "bool" } : e.op === "typeof" ? { kind: "string" }
        : e.op === "-" && expr.ty.kind === "nat" ? { ...expr.ty, kind: "int" } : expr.ty;
      return { kind: "unop", op: e.op, expr, ty };
    }

    case "call": {
      const isUnshadowed = (name: string): boolean =>
        !binding(ctx.env, name) && !ctx.shadowedIntrinsics.has(name);
      // Extract rewrites spread min/max calls to a single sequence argument.
      if (e.fn.kind === "var" && (e.fn.name === "MaxOfSeq" || e.fn.name === "MinOfSeq") && e.args.length === 1 &&
          (e.intrinsic || (ctx.inSpec && isUnshadowed(e.fn.name)))) {
        const name = e.fn.name === "MaxOfSeq" ? "Math.max" : "Math.min";
        const { expr, types } = resolveMinMaxSequence(e.args[0], ctx, name);
        // Integral spreads retain the existing int helper/result, including
        // empty literals (whose nonemptiness obligation will fail verification).
        const ty: Ty = minMaxNumericTy(types, name).kind === "real" ? { kind: "real" } : { kind: "int" };
        // Integral helpers keep their historical call classification so method
        // temporaries in existing proof files remain byte-identical. Real calls
        // use the specialized lowering that promotes their sequence segments.
        return { kind: "call", fn: { kind: "var", name: e.fn.name, ty: { kind: "unknown" } },
          args: [expr], ty, callKind: ty.kind === "real" || ctx.inSpec ? "pure" : "method", intrinsic: true };
      }
      // perm(a, b): spec-only permutation predicate — true iff `a` and `b` are
      // reorderings of each other (equal as multisets). Lowers to the `Perm`
      // preamble (Dafny `multiset(a) == multiset(b)`; Lean `a.toList ~ b.toList`).
      // It has no runtime counterpart, so it is rejected outside `//@` specs.
      if (e.fn.kind === "var" && e.fn.name === "perm" && e.args.length === 2 && isUnshadowed("perm")) {
        if (!ctx.inSpec) throw new Error("perm(a, b) may only be used in //@ specifications");
        const a = resolveExpr(e.args[0], ctx);
        const b = resolveExpr(e.args[1], ctx);
        // Let the backend check argument types, including calls to proof helpers.
        const fn: TExpr = { kind: "var", name: "Perm", ty: { kind: "unknown" } };
        return { kind: "call", fn, args: [a, b], ty: { kind: "bool" }, callKind: "pure", intrinsic: true };
      }
      // BigInt(n) / Number(n) between numeric types: identity when unshadowed
      // in the current defining scope (resolved before caller fnReturns/fnParams
      // so caller-local `Number`/`BigInt` cannot capture imported extern specs).
      if (e.fn.kind === "var" && (e.fn.name === "BigInt" || e.fn.name === "Number") &&
          e.args.length === 1 && isUnshadowed(e.fn.name)) {
        const arg = resolveExpr(e.args[0], ctx);
        const argTy = primitiveValueType(expandAlias(arg.ty, ctx.typeDecls), ctx.typeDecls);
        const resTy: Ty | null = argTy.kind === "int" || argTy.kind === "nat"
          ? (e.fn.name === "BigInt" ? { kind: "int", big: true } : { kind: "int" })
          : e.fn.name === "Number" && argTy.kind === "real" ? { kind: "real" } : null;
        if (resTy) {
          return {
            kind: "call", fn: { kind: "var", name: e.fn.name, ty: { kind: "unknown" } },
            args: [arg], ty: resTy, callKind: ctx.inSpec ? "pure" : "method", intrinsic: true,
          };
        }
      }
      // Extern dispatch: `NS.method(args)` / `a.b.method(args)` where the dotted
      // callee is declared via `//@ extern` or cross-file auto-extern, and the
      // root identifier is not shadowed by a local or parameter binding. Rewrite
      // into a flat-name call (`a_b_method(args)`) so the rest of the pipeline
      // sees an ordinary named call. Pure externs remain expressions; `//@ impure`
      // externs are lifted as method calls.
      if (e.fn.kind === "field") {
        const qualified = rawCalleeName(e.fn);
        const root = rawCalleeRoot(e.fn);
        const ext = qualified && root && !binding(ctx.env, root) ? ctx.externs.get(qualified) : undefined;
        if (ext) {
          if (ext.impure && ctx.inSpec)
            throw new Error(`impure extern ${qualified} cannot be called from a specification`);
          if (ext.impure && ctx.inLambda)
            throw new Error(`impure extern ${qualified} cannot be called from a lambda`);
          const args = projectStructuralCallArgs(e.args.map(a => resolveExpr(a, ctx)), ext.params, ctx);
          const fn: TExpr = { kind: "var", name: ext.flat, ty: { kind: "unknown" } };
          return {
            kind: "call", fn, args,
            ty: instantiateCallReturnTy(ext.returnTy, ext.typeParams, ext.params, args, e.typeArgs, ctx.typeDecls),
            callKind: ext.impure ? "method" : "pure",
            paramTys: ext.params,
          };
        }
      }
      const fn = resolveExpr(e.fn, ctx);
      const builtinId = fn.kind === "field" ? recognizeBuiltin(fn.obj.ty, fn.field) : null;
      const bSpec = builtinId ? builtinSpec(builtinId) : null;
      const rawArgs = inferLambdaParamTypes(fn, e.args, ctx);
      // Propagate parameter / builtin-slot types to arguments for record literal
      // resolution and collection element/key/value coercion (e.g., narrowed `T`
      // or literals passed into `Set<T | null>.has`, `Map<K | null, V>.set`, etc.).
      const paramTypes = fn.kind === "var" && !binding(ctx.env, fn.name) ? ctx.fnParams.get(fn.name) ?? null : null;
      const initial = fn.kind === "field" && fn.field === "reduce" && rawArgs.length >= 2
        ? resolveExpr(rawArgs[1], ctx) : undefined;
      const callback = callbackContext(fn, initial);
      let args = coerceCallArgs(rawArgs.map((a, i) => {
        const slotTy = (paramTypes && i < paramTypes.length ? paramTypes[i] : null)
          ?? (bSpec?.argSlot && fn.kind === "field" ? bSpec.argSlot(fn.obj.ty, i) : null);
        let aCtx = ctx;
        if (slotTy &&
            (slotTy.kind === "user" || slotTy.kind === "array" || slotTy.kind === "optional" || slotTy.kind === "nullish")) {
          aCtx = { ...aCtx, returnTy: slotTy };
        }
        if (i === 0 && a.kind === "lambda" && callback)
          return resolveCallback(a, callback.actual, callback.baseArity, aCtx);
        const resolved = i === 1 && initial ? initial : resolveExpr(a, aCtx);
        if (bSpec?.argSlot && fn.kind === "field") {
          const bSlot = bSpec.argSlot(fn.obj.ty, i);
          if (bSlot) return coerceToTargetTy(resolved, bSlot, ctx.typeDecls);
        }
        return resolved;
      }), fn, ctx);
      if (paramTypes) args = projectStructuralCallArgs(args, paramTypes, ctx);
      // Keep the underlying synth array-union storage type on `Array.isArray(x)`
      // arguments even when `x` was already narrowed in flow typing.
      if (fn.kind === "field" && fn.field === "isArray" &&
          fn.obj.kind === "var" && fn.obj.name === "Array" && args.length === 1 && args[0].kind === "var") {
        const storage = lookup(ctx.env, args[0].name);
        if (storage?.kind === "user" && findSynthArrayUnion(storage.name, ctx.typeDecls)) {
          args = [{ ...args[0], ty: storage }];
        }
      }
      if (builtinId === "string.replace") {
        if (args.length !== 2 || args[0].ty.kind !== "string" || args[1].ty.kind !== "string") {
          throw new Error("string.replace() requires two string arguments (RegExp searches and replacer functions are not supported)");
        }
      }
      let ty = inferMethodReturnTy(fn, args, ctx);
      // For same-file function calls, use the known return type; for generic
      // calls, conservatively instantiate only on explicit type args or exact
      // parameter agreement.
      if (ty.kind === "unknown" && fn.kind === "var" && !binding(ctx.env, fn.name) && ctx.fnReturns.has(fn.name)) {
        ty = instantiateCallReturnTy(
          ctx.fnReturns.get(fn.name)!, ctx.fnTypeParams.get(fn.name), paramTypes, args, e.typeArgs, ctx.typeDecls,
        );
      }
      // Call through a function-typed value: its fn type carries the result
      if (ty.kind === "unknown" && fn.ty.kind === "fn") ty = fn.ty.result;
      // filterMap: `seqOfOption.filter(x => x !== undefined)` (a defined-check,
      // typically with an `x is T` type guard) drops the Nones AND unwraps to
      // seq<T>. Rewrite to a synthetic `filterSome` call lowered to the proven
      // SeqFilterSome preamble (a plain `Map(.value, Filter(.Some?))` wouldn't
      // verify — `.value` is partial).
      const filterSentinel = e.fn.kind === "field" && e.fn.field === "filter" && e.args.length === 1
        ? definedCheckRawLambdaSentinel(e.args[0]) : null;
      if (filterSentinel !== null
          && fn.kind === "field" && fn.obj.ty.kind === "array" && fn.obj.ty.elem.kind === "optional"
          && (filterSentinel === "both" || filterSentinel === optAbsent(fn.obj.ty.elem))) {
        return { kind: "call", fn: { ...fn, field: "filterSome" }, args: [], ty: { kind: "array", elem: fn.obj.ty.elem.inner }, callKind: "method" };
      }
      const isTopLevelFn = e.fn.kind === "var" && !binding(ctx.env, e.fn.name) &&
        ctx.fnReturns.has(e.fn.name) && !ctx.externs.has(e.fn.name);
      const isFnField = fn.kind === "field" && fn.ty.kind === "fn" && !builtinId &&
        !isMethodField(fn.obj.ty, fn.field, fn.ofVariant, ctx);
      const callKind: CallKind = isFnField ? "pure" : classifyCall(e.fn, ctx);
      return { kind: "call", fn, args, ty, callKind,
        ...(builtinId ? { builtinId } : {}),
        ...(isFnField ? { fnField: true as const } : {}),
        ...(paramTypes ? { paramTys: paramTypes } : {}),
        ...(isTopLevelFn ? { topLevelFn: true as const } : {}) };
    }

    case "index": {
      const pack = argumentPack(e.obj, ctx);
      if (pack && e.idx.kind === "num" && Number.isInteger(e.idx.value) && e.idx.value >= 0) {
        return pack.at(e.idx.value);
      }
      if (e.idx.kind === "str") {
        const member = resolveConstEnumMember(e.obj, e.idx.value, ctx);
        if (member) return member;
      }
      const obj = resolveExpr(e.obj, ctx);
      let idx = resolveExpr(e.idx, ctx);
      // Map bracket access: default to Option<V>. But if the enclosing scope has a
      // known `k in m` atom matching (obj, idx) — from requires, assert, an enclosing
      // `if (k in m)`, or a loop invariant — narrow to V. Parallels how `narrowedPaths`
      // narrows `obj.field.field` under optional-undefined checks.
      let idxTy: Ty;
      let narrowedMapKey: true | undefined;
      if (obj.ty.kind === "array") {
        idxTy = obj.ty.elem;
      } else if (obj.ty.kind === "string") {
        idxTy = { kind: "string" };
      } else if (obj.ty.kind === "tuple") {
        // Tuple projection: the position must be a literal — a tuple has a
        // distinct type per slot, so a runtime index has no single result type
        // and no backend projection (`t.0`/`t.1`) exists for it.
        const elems = obj.ty.elems;
        if (idx.kind !== "num" || !Number.isInteger(idx.value) || idx.value < 0 || idx.value >= elems.length) {
          throw new Error(`tuple index must be an integer literal in [0, ${elems.length}); got ${tyToCanonical(idx.ty)} index into ${tyToCanonical(obj.ty)}`);
        }
        idxTy = elems[idx.value];
      } else if (obj.ty.kind === "map") {
        idx = coerceToTargetTy(idx, obj.ty.key, ctx.typeDecls);
        const objPath = asTExprAccessPath(obj);
        const idxPath = asTExprAccessPath(idx);
        const narrowed = Boolean(objPath && idxPath && hasNarrowedIndex(ctx.flow, objPath, idxPath));
        if (narrowed) narrowedMapKey = true;
        // Reuse executable `map.get` flattening so `r[k]` on `Record<K, V | null>`
        // resolves to `Nullish<V>` (matching the emitter) rather than `Option<Option<V>>`.
        idxTy = narrowed ? obj.ty.value : builtinSpec("map.get").ret(obj.ty, [idx], { inSpec: false });
      } else {
        const recIdx = tryRecordIndexByEnum(obj, idx, ctx);
        if (recIdx) return recIdx;
        idxTy = { kind: "unknown" as const };
      }
      if (ctx.inSpec && ctx.flow.paths.length > 0) {
        const myPath = extendAccessPathIndex(asTExprAccessPath(obj, true), idx);
        const pathTy = myPath ? lookupPathTy(ctx.flow, myPath) : undefined;
        if (pathTy) idxTy = pathTy;
      }
      return { kind: "index", obj, idx, ty: idxTy, ...(narrowedMapKey ? { narrowedMapKey } : {}) };
    }

    case "field": {
      const pack = argumentPack(e.obj, ctx);
      if (pack && e.field === "length") return { kind: "num", value: pack.length, ty: { kind: "nat" } };
      const member = resolveConstEnumMember(e.obj, e.field, ctx);
      if (member) return member;
      const obj = resolveExpr(e.obj, ctx);
      let isDiscriminant = false;
      let ty: Ty = { kind: "unknown" };

      // Check narrowed path context (from conditional optional/nullish checks).
      // Applies when the current field-access forms a pure access path (including
      // pure index subscripts in spec contexts) present in `ctx.flow.paths`.
      if (ctx.flow.paths.length > 0) {
        const myPath = extendAccessPathField(asTExprAccessPath(obj, ctx.inSpec), e.field);
        const pathTy = myPath ? lookupPathTy(ctx.flow, myPath) : undefined;
        if (pathTy) ty = pathTy;
      }

      // A variant narrowing on the object pins `ofVariant` (even when `myPath`
      // itself was also narrowed in `ctx.flow.paths`, e.g. a nested union) and
      // supplies the field's type when not already narrowed.
      let ofVariant: string | undefined;
      const expandedObjTy = expandAlias(obj.ty, ctx.typeDecls);
      if (ctx.flow.paths.length > 0 && expandedObjTy.kind === "user") {
        const objPath = asTExprAccessPath(obj);
        const variantName = objPath ? lookupPathVariant(ctx.flow, objPath) : undefined;
        if (variantName) {
          const decl = findDecl(ctx, tyBaseName(expandedObjTy.name));
          const f = decl?.variants?.find(v => v.name === variantName)?.fields.find(f => f.name === e.field);
          if (f?.type) {
            ofVariant = variantName;
            if (ty.kind === "unknown") ty = instantiateGenericTy(f.type, expandedObjTy.name, decl?.typeParams, ctx.typeDecls);
          }
        }
      }

      if (ty.kind === "unknown") {
        const lookup = lookupFieldTy(obj.ty, e.field, ctx);
        ty = lookup.ty;
        isDiscriminant = lookup.isDiscriminant;
      }

      return { kind: "field", obj, field: e.field, ty, isDiscriminant, ofVariant };
    }

    case "nullish": {
      // left ?? right — result type is left's inner (when left is optional/nullish)
      // or just left's type, unified with right's type.
      const left = resolveExpr(e.left, ctx);
      const isLeftNullishLit = (left.kind === "var" && (left.name === "undefined" || left.name === "null")) ||
        left.ty.kind === "void" || left.ty.kind === "null";
      const isArrayIndex = left.kind === "index" && left.obj.ty.kind === "array";
      const isLeftNullable = left.ty.kind === "optional" || left.ty.kind === "nullish";
      const inner: Ty = (left.ty.kind === "optional" || left.ty.kind === "nullish") ? left.ty.inner : left.ty;
      // The default shares the result type, so coerce a string literal to a
      // string-union enum (e.g. `availableLevels[0] ?? "off"`).
      const right = coerceToTargetTy(resolveExpr(e.right, ctx), isLeftNullishLit ? { kind: "unknown" } : inner, ctx.typeDecls);
      // When `left` is non-nullable and not an unchecked array index (#352):
      // `undefined ?? right` / `null ?? right` has `right`'s type, and `nonOpt ?? right`
      // evaluates to `left` directly (narrow.ts strips the dead fallback).
      if (!isLeftNullable && !isArrayIndex) {
        return { kind: "nullish", left, right, ty: isLeftNullishLit ? right.ty : left.ty };
      }
      // `??` is only total when its default is: with a nullable/null/undefined
      // right operand (`x ?? undefined`, `ruleA(e) ?? ruleB(e) ?? null`), the
      // result keeps the right operand's nullability.
      if (right.ty.kind === "void" || (right.kind === "var" && right.name === "undefined")) {
        return { kind: "nullish", left, right, ty: { kind: "optional", inner } };
      }
      if (right.ty.kind === "null" || (right.kind === "var" && right.name === "null")) {
        return { kind: "nullish", left, right, ty: { kind: "optional", inner, absent: "null" } };
      }
      const fallbackTy = (right.ty.kind === "optional" || right.ty.kind === "nullish") ? right.ty : inner;
      const joined = joinFallbackNumeric(inner, right, fallbackTy, ctx.typeDecls);
      return { kind: "nullish", left, right: joined.right, ty: joined.ty };
    }

    case "optChain": {
      // obj?.<chain> — obj has type Option<T> or Nullish<T>; we walk the chain
      // stepping through types from T. Short-circuiting always yields `undefined`
      // in JS (so a `T | null` chain step becomes `Nullish<T>`).
      const obj = resolveExpr(e.obj, ctx);
      const isObjNullishLit = (obj.kind === "var" && (obj.name === "undefined" || obj.name === "null")) ||
        obj.ty.kind === "void" || obj.ty.kind === "null";
      const isObjArrayIndex = obj.kind === "index" && obj.obj.ty.kind === "array";
      const isObjNullable = obj.ty.kind === "optional" || obj.ty.kind === "nullish";
      let stepInTy = (obj.ty.kind === "optional" || obj.ty.kind === "nullish") ? obj.ty.inner : obj.ty;
      // Computed keys and call arguments only run with the receiver present.
      if (isObjNullable) ctx = withFlow(ctx, assumePresent(ctx.flow, obj, stepInTy, flowCtxOf(ctx)));
      const chain: import("./typedir.js").TChainStep[] = [];
      for (const step of e.chain) {
        if (step.kind === "field") {
          const fieldTy = lookupFieldTy(stepInTy, step.name, ctx).ty;
          chain.push({ kind: "field", name: step.name, ty: fieldTy });
          stepInTy = fieldTy;
        } else if (step.kind === "index") {
          let idx = resolveExpr(step.idx, ctx);
          if (stepInTy.kind === "map") idx = coerceToTargetTy(idx, stepInTy.key, ctx.typeDecls);
          const idxTy: Ty = stepInTy.kind === "array" ? stepInTy.elem
            : stepInTy.kind === "string" ? { kind: "string" }
            : stepInTy.kind === "map" ? { kind: "optional", inner: stepInTy.value }
            : { kind: "unknown" };
          chain.push({ kind: "index", idx, ty: idxTy });
          stepInTy = idxTy;
        } else {
          // call: prev step yielded a callable (typically a method via field).
          // Build a fake fn TExpr from prev steps to reuse inferMethodReturnTy
          // and inferLambdaParamTypes — without the latter, a lambda arg buried
          // inside `obj?.filter(r => ...)` gets `int`-typed params instead of
          // the array's element type.
          const lastField = chain.length > 0 && chain[chain.length - 1].kind === "field"
            ? chain[chain.length - 1] as { kind: "field"; name: string; ty: Ty } : null;
          let callTy: Ty = { kind: "unknown" };
          let callKind: CallKind = "unknown";
          let rawArgs = step.args;
          if (lastField) {
            const priorInTy = chain.length >= 2 ? chain[chain.length - 2].ty
              : ((obj.ty.kind === "optional" || obj.ty.kind === "nullish") ? obj.ty.inner : obj.ty);
            const fakeObj: TExpr = { kind: "var", name: "_chain_recv", ty: priorInTy };
            const fakeFn: TExpr = { kind: "field", obj: fakeObj, field: lastField.name, ty: lastField.ty };
            const builtinId = recognizeBuiltin(priorInTy, lastField.name);
            const bSpec = builtinId ? builtinSpec(builtinId) : null;
            rawArgs = inferLambdaParamTypes(fakeFn, rawArgs);
            const initial = lastField.name === "reduce" && rawArgs.length >= 2 ? resolveExpr(rawArgs[1], ctx) : undefined;
            const callback = callbackContext(fakeFn, initial);
            const args = rawArgs.map((a, i) => {
              const slotTy = bSpec?.argSlot ? bSpec.argSlot(priorInTy, i) : null;
              const aCtx = slotTy && (slotTy.kind === "user" || slotTy.kind === "array" || slotTy.kind === "optional" || slotTy.kind === "nullish")
                ? { ...ctx, returnTy: slotTy } : ctx;
              const resolved = i === 0 && a.kind === "lambda" && callback
                ? resolveCallback(a, callback.actual, callback.baseArity, aCtx)
                : i === 1 && initial ? initial : resolveExpr(a, aCtx);
              return slotTy ? coerceToTargetTy(resolved, slotTy, ctx.typeDecls) : resolved;
            });
            callTy = inferMethodReturnTy(fakeFn, args, ctx);
            callKind = "method";
            chain.push({ kind: "call", args, ty: callTy, callKind,
              ...(builtinId ? { builtinId } : {}) });
            stepInTy = callTy;
            continue;
          }
          const args = rawArgs.map(a => resolveExpr(a, ctx));
          chain.push({ kind: "call", args, ty: callTy, callKind });
          stepInTy = callTy;
        }
      }
      const finalTy = stepInTy;
      // Non-optional receiver (excluding unchecked array index) never produces
      // None from the `?.` step itself (#352); narrow.ts lowers it directly.
      // When the receiver IS nullable, short-circuiting adds `| undefined`:
      //   - `T | null` + `| undefined` → `Nullish<T>`
      //   - `Nullish<T>` → `Nullish<T>`
      //   - `T | undefined` → `T | undefined`
      //   - `T` → `T | undefined`
      const ty: Ty = isObjNullishLit ? { kind: "void" }
        : (!isObjNullable && !isObjArrayIndex) ? finalTy
        : finalTy.kind === "nullish" ? finalTy
        : finalTy.kind === "optional"
          ? (optAbsent(finalTy) === "null" ? { kind: "nullish", inner: finalTy.inner } : finalTy)
          : { kind: "optional", inner: finalTy };
      return { kind: "optChain", obj, chain, ty };
    }

    case "record": {
      const resolveFields = (
        rawFields: { name: string; value: RawExpr }[],
        declFields: FieldInfo[] | undefined,
        clearReturnTy: boolean,
      ): { name: string; value: TExpr }[] => {
        // Clear returnTy for field values — it applies to THIS record, not nested ones
        const fieldCtx = clearReturnTy ? { ...ctx, returnTy: { kind: "unknown" as const } as Ty } : ctx;
        return rawFields.map(f => {
          const fieldDecl = declFields?.find(df => df.name === f.name);
          // Propagate declared field type into context so nested records resolve
          // their union variant correctly (e.g., { kind: 'Idle' } → EffectMode.Idle).
          // Optional fields propagate their inner type (the Some-wrap is restored
          // by coerceToTargetTy below); array fields propagate whole, so the
          // arrayLiteral case can thread the element type.
          const fdTy = fieldDecl?.type;
          const fdCtxTy = (fdTy?.kind === "optional" || fdTy?.kind === "nullish") ? fdTy.inner : fdTy;
          const valueCtx = fdCtxTy && (fdCtxTy.kind === "user" || fdCtxTy.kind === "array")
            ? { ...fieldCtx, returnTy: fdCtxTy }
            : fieldCtx;
          let value = resolveExpr(f.value, valueCtx);
          if (fieldDecl) {
            const declTy = fieldDecl.type!;
            // Empty {} for map-typed fields → empty map (arrayLiteral with map type → emptyMap in transform)
            if (value.kind === "record" && value.fields.length === 0 && !value.spread && declTy.kind === "map") {
              value = { kind: "arrayLiteral", elems: [], ty: declTy };
            }
            // Assignment-position upcasts: T → Option<T>, T[] → ArrayBranch(T[]),
            // U → NonArrayBranch(U). Handles both optional fields and fields
            // typed as a synth array-union (`T[] | U`).
            value = coerceToTargetTy(value, declTy, ctx.typeDecls);
          }
          return { name: f.name, value };
        });
      };

      const applyMapFields = (base: TExpr, mapTy: Extract<Ty, { kind: "map" }>): TExpr => {
        if (e.fields.length === 0) return base;
        const valSlot = mapTy.value;
        const valCtx = (valSlot.kind === "user" || valSlot.kind === "array" || valSlot.kind === "optional" || valSlot.kind === "nullish" || valSlot.kind === "map")
          ? { ...ctx, returnTy: valSlot }
          : { ...ctx, returnTy: { kind: "unknown" as const } as Ty };
        let acc = base;
        for (const f of e.fields) {
          const key = coerceToTargetTy({ kind: "str", value: f.name, ty: { kind: "string" } }, mapTy.key, ctx.typeDecls);
          const val = coerceToTargetTy(resolveExpr(f.value, valCtx), valSlot, ctx.typeDecls);
          acc = {
            kind: "call",
            fn: { kind: "field", obj: acc, field: "set", ty: { kind: "unknown" } },
            args: [key, val],
            ty: mapTy,
            callKind: "unknown",
            builtinId: "map.set",
          };
        }
        return acc;
      };

      let spread = e.spread ? resolveExpr(e.spread, ctx) : null;
      if (spread) {
        const spreadTy = expandAlias(spread.ty, ctx.typeDecls);
        // Spreading `undefined` or `null` copies zero properties.
        if (spreadTy.kind === "void" || spreadTy.kind === "null") {
          spread = null;
        } else if (spreadTy.kind === "optional" || spreadTy.kind === "nullish") {
          const innerTy = expandAlias(spreadTy.inner, ctx.typeDecls);
          // Optional/nullish map spread: absent spreads to `map[]` / `∅`.
          if (innerTy.kind === "map") {
            const emptyMap: TExpr = { kind: "arrayLiteral", elems: [], ty: innerTy };
            const base = wrapOptionalSpread(
              spread, innerTy,
              v => ({ kind: "record", spread: v, fields: [], ty: innerTy }),
              emptyMap,
            );
            return applyMapFields(base, innerTy);
          }
          // Optional/nullish record spread: sound whenever no required field is missing.
          if (innerTy.kind === "user") {
            const recDecl = declOfKind(ctx.typeDecls, innerTy.name, "record");
            if (recDecl?.fields) {
              const providedNames = new Set(e.fields.map(f => f.name));
              const missing = recDecl.fields.filter(
                df => !providedNames.has(df.name) && !(df.optionalKey && (df.type?.kind === "optional" || df.type?.kind === "nullish")),
              );
              if (missing.length > 0) {
                throw new Error(
                  `cannot spread optional '${tyToCanonical(spread.ty)}' without supplying required field(s): ${missing.map(f => f.name).join(", ")}`,
                );
              }
              const fields = resolveFields(e.fields, recDecl.fields, true);
              const providedByName = new Map(fields.map(f => [f.name, f]));
              const absentFields = recDecl.fields.map(df => {
                const f = providedByName.get(df.name);
                if (f) return f;
                return { name: df.name, value: { kind: "var" as const, name: "undefined", ty: df.type! } };
              });
              const onAbsent: TExpr = { kind: "record", spread: null, fields: absentFields, ty: spreadTy.inner };
              return wrapOptionalSpread(
                spread, spreadTy.inner,
                v => ({ kind: "record", spread: v, fields, ty: spreadTy.inner }),
                onAbsent,
              );
            }
            const udecl = declOfKind(ctx.typeDecls, tyBaseName(innerTy.name), "discriminated-union");
            if (udecl?.discriminant && udecl.variants) {
              const tagRaw = e.fields.find(f => f.name === udecl.discriminant)?.value;
              const targetVariant = (tagRaw?.kind === "str" || tagRaw?.kind === "bool")
                ? udecl.variants.find(v => v.name === String(tagRaw.value))
                : undefined;
              if (targetVariant) {
                const providedNames = new Set(e.fields.map(f => f.name));
                const missing = targetVariant.fields.filter(
                  df => !providedNames.has(df.name) && !(df.optionalKey && (df.type?.kind === "optional" || df.type?.kind === "nullish")),
                );
                if (missing.length === 0) {
                  const fields = resolveFields(e.fields, targetVariant.fields, true);
                  const ofVariant = targetVariant.name;
                  const onAbsent: TExpr = { kind: "record", spread: null, fields, ty: spreadTy.inner, ofVariant };
                  return wrapOptionalSpread(
                    spread, spreadTy.inner,
                    v => ({ kind: "record", spread: v, fields, ty: spreadTy.inner, ofVariant }),
                    onAbsent,
                  );
                }
              }
            }
          }
          throw new Error(`cannot spread optional '${tyToCanonical(spread.ty)}': spread operand may be absent`);
        } else if (spreadTy.kind === "map") {
          return applyMapFields({ kind: "record", spread, fields: [], ty: spread.ty }, spreadTy);
        } else {
          const isRecordOrUnion = spreadTy.kind === "user" &&
            Boolean(declOfKind(ctx.typeDecls, tyBaseName(spreadTy.name), "record", "discriminated-union"));
          if (!isRecordOrUnion && e.fields.length === 0) {
            throw new Error(`cannot spread non-object operand of type '${tyToCanonical(spread.ty)}'`);
          }
        }
      }
      const assertedRaw = e.assertedType ?? (e.assertedTsType ? parseSpecType(e.assertedTsType) : undefined);
      const asserted = assertedRaw && expandAlias(assertedRaw, ctx.typeDecls);
      const assertedUnion = asserted && asserted.kind === "user" &&
        declOfKind(ctx.typeDecls, asserted.name, "discriminated-union");
      const ty = spread ? spread.ty : assertedUnion ? asserted : { kind: "unknown" as const };
      // Record literal in map-typed context (e.g. `const M: Record<string, V> = {a: ...}`):
      // attach the map type so transform/emit can produce a map literal.
      if (!spread && ctx.returnTy.kind === "map") {
        const mapTy = ctx.returnTy;
        const fieldCtx = { ...ctx, returnTy: mapTy.value };
        const fields = e.fields.map(f => ({ name: f.name, value: resolveExpr(f.value, fieldCtx) }));
        return { kind: "record", spread: null, fields, ty: mapTy };
      }
      // Infer record type: from spread, or from return type context. Unwrap
      // an outer Optional/Nullish when looking at returnTy — `return {...} : null`
      // has ctx.returnTy = Option<T>/Nullish<T>, but the record literal's natural type is T.
      const returnTyUnwrapped = (ctx.returnTy.kind === "optional" || ctx.returnTy.kind === "nullish") ? ctx.returnTy.inner : ctx.returnTy;
      const recordTy = ty.kind === "user" ? ty : (!spread && returnTyUnwrapped.kind === "user") ? returnTyUnwrapped : null;
      const decl = recordTy ? declOfKind(ctx.typeDecls, recordTy.name, "record") : undefined;
      // Union-variant literal or spread in union-typed context: contextual field
      // types come from the variant selected by the literal's discriminant field,
      // or from the narrowed variant of the spread path.
      let declFields = decl?.fields;
      let ofVariant: string | undefined;
      let spreadOfVariant: string | undefined;
      if (!declFields && recordTy) {
        const udecl = declOfKind(ctx.typeDecls, tyBaseName(recordTy.name), "discriminated-union");
        if (udecl?.discriminant && udecl.variants) {
          if (spread) {
            if (spread.kind === "record" && spread.ofVariant) {
              spreadOfVariant = spread.ofVariant;
            } else {
              const spPath = asTExprAccessPath(spread);
              spreadOfVariant = spPath ? lookupPathVariant(ctx.flow, spPath) : undefined;
            }
          }
          const tagRaw = e.fields.find(f => f.name === udecl.discriminant)?.value;
          if (tagRaw?.kind === "str" || tagRaw?.kind === "bool") {
            ofVariant = String(tagRaw.value);
            declFields = udecl.variants.find(v => v.name === ofVariant)?.fields;
          } else if (spread && !tagRaw && spreadOfVariant) {
            ofVariant = spreadOfVariant;
            declFields = udecl.variants.find(v => v.name === spreadOfVariant)?.fields;
          }
        }
      }
      const fields = resolveFields(e.fields, declFields, Boolean(recordTy));
      return {
        kind: "record",
        spread,
        fields,
        ty: recordTy ?? ty,
        ...(ofVariant ? { ofVariant } : {}),
        ...(spreadOfVariant ? { spreadOfVariant } : {}),
      };
    }

    case "recordMerge":
      return resolveRecordMerge(e.base, e.override, ctx);

    case "result":
      // \result desugars to a regular var so all the variable-narrowing
      // machinery (env lookup, optional checks, path matching) just works.
      // The env in ensuresCtx is pre-seeded with "\result" → returnTy.
      if (!ctx.allowResult) throw new Error("\\result is only valid in ensures");
      return { kind: "var", name: "\\result", ty: lookupFlow(ctx, "\\result") ?? ctx.returnTy };

    case "forall": {
      const varTy: Ty = e.varType !== "int" ? parseSpecType(e.varType)
        : inferQuantVarType(e.var, e.body, ctx) ?? { kind: "int" };
      const bound = quantified(ctx.env, e.var, varTy);
      const qName = bound.emittedName ?? e.var;
      const bodyCtx: Ctx = { ...withEnv(ctx, bound), flow: leaveScope(ctx.flow, [e.var, qName]) };
      return { kind: "forall", var: qName, varTy, body: resolveExpr(e.body, bodyCtx), ty: { kind: "bool" } };
    }

    case "exists": {
      const varTy: Ty = e.varType !== "int" ? parseSpecType(e.varType)
        : inferQuantVarType(e.var, e.body, ctx) ?? { kind: "int" };
      const bound = quantified(ctx.env, e.var, varTy);
      const qName = bound.emittedName ?? e.var;
      const bodyCtx: Ctx = { ...withEnv(ctx, bound), flow: leaveScope(ctx.flow, [e.var, qName]) };
      return { kind: "exists", var: qName, varTy, body: resolveExpr(e.body, bodyCtx), ty: { kind: "bool" } };
    }

    case "arrayLiteral": {
      // Expected-tuple context: type each element against its own slot type and
      // produce a tuple literal (`[1, "a"]: [number, string]`).
      if (ctx.returnTy.kind === "tuple") {
        const slots = ctx.returnTy.elems;
        const elems = e.elems.map((el, i) => {
          const slot = slots[i];
          const r = resolveExpr(el, slot ? { ...ctx, returnTy: slot } : ctx);
          return slot ? coerceToTargetTy(r, slot, ctx.typeDecls) : r;
        });
        return { kind: "arrayLiteral", elems, ty: { kind: "tuple", elems: elems.map(x => x.ty) } };
      }
      // Thread the expected element type into each element, so a record/union
      // literal in an array resolves to its named datatype rather than an
      // anonymous tuple (mirrors return-position and call-argument records, which
      // get their type via ctx.returnTy). Only narrow when the context type is an
      // array (unwrapping one optional level — `TStmt[] | null` return positions);
      // otherwise leave ctx untouched.
      const rtUnwrapped = (ctx.returnTy.kind === "optional" || ctx.returnTy.kind === "nullish") ? ctx.returnTy.inner : ctx.returnTy;
      const expectedElem = rtUnwrapped.kind === "array" ? rtUnwrapped.elem : null;
      const elems = resolveCoercedElems(e.elems, expectedElem, ctx);
      const elemTy: Ty = elems.length > 0 ? elems[0].ty : { kind: "unknown" };
      // No expected collection type: infer array vs tuple from the elements —
      // heterogeneous element types can't be a homogeneous seq, so they form a
      // tuple (`[1, "a"]` → `(int, string)`); otherwise a seq.
      if (!expectedElem && elems.length >= 2 && !elems.every(x => tyEqual(x.ty, elemTy))) {
        return { kind: "arrayLiteral", elems, ty: { kind: "tuple", elems: elems.map(x => x.ty) } };
      }
      return { kind: "arrayLiteral", elems, ty: { kind: "array", elem: elemTy } };
    }

    case "lambda": {
      // Resolve lambda params — types from explicit annotation or unknown
      const params = e.params.map(p => ({
        name: p.name,
        ty: p.type ?? (p.tsType ? parseSpecType(p.tsType) : { kind: "unknown" as const }),
        ...(p.rest ? { rest: true as const } : {}),
        ...(p.defaultValue ? { defaultValue: resolveExpr(p.defaultValue, ctx) } : {}),
      }));
      // Extend env with lambda params
      let lambdaEnv = ctx.env;
      for (const p of params) lambdaEnv = extend(lambdaEnv, p.name, p.ty);
      // Set returnTy to the lambda's own return annotation (not the enclosing
      // function's), so return-position record literals in the body resolve to
      // their named type rather than an anonymous tuple.
      const lambdaReturnTy: Ty = e.returnTy ?? (e.returnTsType ? parseSpecType(e.returnTsType) : { kind: "unknown" });
      const lambdaCtx = { ...withEnv(ctx, lambdaEnv), flow: leaveScope(ctx.flow, params.map(p => p.name)), inLambda: true, returnTy: lambdaReturnTy };
      // Body: expression (wrap in return stmt) or statement block
      const body = Array.isArray(e.body)
        ? resolveBlock(e.body, lambdaCtx)
        : [{ kind: "return" as const, value: resolveExpr(e.body, lambdaCtx) }];
      // Carry the lambda's type as a fn type when its return is known (or when
      // zero-parameter, so Lean emits `Unit → T` and applies `()` at call sites).
      const lamTy: Ty = (e.returnTy || e.returnTsType) || params.length === 0
        ? { kind: "fn", params: params.map(p => p.ty), result: lambdaReturnTy }
        : { kind: "unknown" };
      return { kind: "lambda", params, body, ty: lamTy };
    }

    case "conditional": {
      const cond = resolveExpr(e.cond, ctx);

      // Type narrowing for the then/else branches. Following TS, we narrow
      // simple vars and any pure access path (`a.b.c.d`) — but not expressions
      // with method calls or index ops (bind-first required).
      // For &&-chains, all positive checks narrow the then-branch; earlier
      // checks are in scope when resolving later ones.
      const fCtx = flowCtxOf(ctx);
      const thenCtx = withFlow(ctx, assume(ctx.flow, cond, true, fCtx));
      const elseCtx = withFlow(ctx, assume(ctx.flow, cond, false, fCtx));

      let then_ = resolveExpr(e.then, thenCtx);
      let else_ = resolveExpr(e.else, elseCtx);
      then_ = coerceStr(then_, else_.ty, ctx.typeDecls);
      else_ = coerceStr(else_, then_.ty, ctx.typeDecls);
      const ty = conditionalResultTy(then_.ty, else_.ty);
      const p = isNullableTy(ty) ? ty.inner : ty;
      return { kind: "conditional", cond, then: widenNatToInt(then_, p), else: widenNatToInt(else_, p), ty };
    }

    case "setFromArray": {
      const targetElem = e.elemType ? expandAlias(e.elemType, ctx.typeDecls) : undefined;
      const arr = resolveExpr(e.expr, ctx);
      const arrTy = expandAlias(arr.ty, ctx.typeDecls);
      if (arrTy.kind !== "array")
        throw new Error(`new Set(...) expects an array argument (got ${arrTy.kind})`);
      const isEmptyLit = arr.kind === "arrayLiteral" && arr.elems.length === 0;
      assertSetSourceCompatible(arrTy.elem, e.elemType, ctx.typeDecls, "array", isEmptyLit);
      const elemTy = arrTy.elem.kind === "unknown" && targetElem ? targetElem : arrTy.elem;
      const fn: TExpr = { kind: "var", name: "SetFromSeq", ty: { kind: "unknown" } };
      return { kind: "call", fn, args: [arr], ty: { kind: "set", elem: elemTy }, callKind: "pure", intrinsic: true };
    }

    case "setClone": {
      const inner = resolveExpr(e.expr, ctx);
      const innerTy = expandAlias(inner.ty, ctx.typeDecls);
      if (innerTy.kind !== "set") {
        throw new Error(`new Set(...) clone expects a Set argument (got ${innerTy.kind})`);
      }
      assertSetSourceCompatible(innerTy.elem, e.elemType, ctx.typeDecls, "Set");
      return inner;
    }

    case "spread":
      return resolveSpreadSegment(e.expr, ctx);

    case "emptyCollection": {
      const ty = e.type ?? parseSpecType(e.tsType);
      const setTy = expandAlias(ty, ctx.typeDecls);
      const hasInitElems = !!(e.initElems && e.initElems.length > 0);
      const elemTy = setTy.kind === "set" ? setTy.elem : null;
      if (hasInitElems && elemTy) {
        assertSetElemHasJsValueEquality(elemTy, ctx.typeDecls);
      }
      const coerceTy = elemTy && elemTy.kind !== "unknown" ? elemTy : null;
      const elems = e.initElems ? resolveCoercedElems(e.initElems, coerceTy, ctx) : [];
      if (hasInitElems) {
        const targetClass = coerceTy ? classifyConflation(coerceTy, ctx.typeDecls) : null;
        let firstAbsent: { raw: Ty; kind: NonNullable<ConflationClasses["absent"]> } | null = null;
        let firstNumeric: { raw: Ty; kind: NonNullable<ConflationClasses["numeric"]> } | null = null;
        for (const el of elems) {
          assertSetElemHasJsValueEquality(el.ty, ctx.typeDecls);
          const cls = classifyConflation(el.ty, ctx.typeDecls);
          if (coerceTy && targetClass) {
            const conflation = conflationFromClasses(el.ty, cls, coerceTy, targetClass);
            if (conflation) {
              throw new Error(`Cannot construct new Set(...): ${conflation}`);
            }
          }
          if (cls.absent) {
            if (!firstAbsent) {
              firstAbsent = { raw: el.ty, kind: cls.absent };
            } else if (firstAbsent.kind !== cls.absent) {
              throw new Error(
                `Cannot construct new Set(...): mixing ${tyToCanonical(firstAbsent.raw)} and ${tyToCanonical(el.ty)} conflates null and undefined`,
              );
            }
          }
          if (cls.numeric) {
            if (!firstNumeric) {
              firstNumeric = { raw: el.ty, kind: cls.numeric };
            } else if (firstNumeric.kind !== cls.numeric) {
              throw new Error(
                `Cannot construct new Set(...): mixing ${tyToCanonical(firstNumeric.raw)} and ${tyToCanonical(el.ty)} conflates number and bigint`,
              );
            }
          }
        }
      }
      return { kind: "arrayLiteral", elems, ty };
    }

    case "havoc":
      return { kind: "havoc", ty: e.type ?? parseSpecType(e.tsType) };
  }
}

// ── Resolve specs ────────────────────────────────────────────

function resolveSpec(spec: string, ctx: Ctx): TExpr {
  return resolveExpr(parseExpr(spec), ctx);
}

function resolveSpecs(
  specs: string[],
  ctx: Ctx,
  threadAcrossSpecs: "none" | "indices" | "all" = "none",
): TExpr[] {
  const result: TExpr[] = [];
  let specCtx = ctx;
  for (const spec of specs) {
    let clauseCtx = specCtx;
    const specResolved: TExpr[] = [];
    for (const clause of splitConj(parseExpr(spec))) {
      const resolved = resolveExpr(clause, clauseCtx);
      result.push(resolved);
      specResolved.push(resolved);
      clauseCtx = withFlow(clauseCtx, assume(clauseCtx.flow, resolved, true, flowCtxOf(clauseCtx)));
    }
    if (threadAcrossSpecs === "all") specCtx = clauseCtx;
    else if (threadAcrossSpecs === "indices") {
      specCtx = withFlow(specCtx, addInAtoms(specCtx.flow, specResolved.flatMap(extractInAtoms)));
    }
  }
  return result;
}

function splitConj(e: RawExpr): RawExpr[] {
  if (e.kind === "binop" && e.op === "&&") return [...splitConj(e.left), ...splitConj(e.right)];
  return [e];
}

// ── Resolve statements ───────────────────────────────────────

/** True if `e` references any variable name in `names`. */
function rawExprMentionsAny(e: RawExpr, names: Set<string>): boolean {
  if (names.size === 0 || e.kind === "lambda" || e.kind === "recordMerge" || e.kind === "emptyCollection") return false;
  if (e.kind === "var") return names.has(e.name);
  if (e.kind === "optChain") return rawExprMentionsAny(e.obj, names);
  let hit = false;
  forEachRawExprChild(e, c => { if (!hit && rawExprMentionsAny(c, names)) hit = true; });
  return hit;
}

function resolveIfWithFlow(
  s: Extract<RawStmt, { kind: "if" }>,
  ctx: Ctx,
): { stmt: TStmt; merged: FlowExit } {
  const resolvedCond = resolveExpr(s.cond, ctx);
  const fCtx = flowCtxOf(ctx);
  const invOpts = invalidateOptsOf(ctx.env, ctx.typeDecls);
  const thenFlow = invalidate(assume(ctx.flow, resolvedCond, true, fCtx), [], s.cond, invOpts);
  const elseFlow = invalidate(assume(ctx.flow, resolvedCond, false, fCtx), [], s.cond, invOpts);
  const thenRes = resolveBlockWithFlow(s.then, withFlow(ctx, thenFlow));
  const elseRes = s.else.length > 0
    ? resolveBlockWithFlow(s.else, withFlow(ctx, elseFlow))
    : { stmts: [] as TStmt[], exit: elseFlow as FlowExit };
  return {
    stmt: { kind: "if", cond: resolvedCond, then: thenRes.stmts, else: elseRes.stmts },
    merged: join(thenRes.exit, elseRes.exit),
  };
}

function resolveSwitchWithFlow(
  s: Extract<RawStmt, { kind: "switch" }>,
  ctx: Ctx,
): { stmt: TStmt; merged: FlowExit } {
  const expr = resolveExpr(s.expr, ctx);
  const baseFlow = invalidate(ctx.flow, [], s.expr, invalidateOptsOf(ctx.env, ctx.typeDecls));
  const fCtx = flowCtxOf(ctx);
  const decl = expr.ty.kind === "user" ? findDecl(ctx, tyBaseName(expr.ty.name)) : undefined;
  const path = decl?.kind === "discriminated-union" && decl.discriminant === s.discriminant
    ? asTExprAccessPath(expr) : null;
  const armCtx = (variant: string | undefined): Ctx =>
    path && variant ? withFlow(ctx, assumeVariant(baseFlow, path, expr.ty, variant, fCtx)) : withFlow(ctx, baseFlow);
  const caseResults = s.cases.map(c => ({ label: c.label, ...resolveBlockWithFlow(c.body, armCtx(c.label)) }));
  const defaultVariant = path && decl ? remainingVariant(decl, s.cases.map(c => c.label))?.name : undefined;
  const covered = new Set(s.cases.map(c => c.label));
  const exhaustive =
    (decl?.kind === "discriminated-union" && decl.discriminant === s.discriminant &&
      !!decl.variants?.length && decl.variants.every(v => covered.has(v.name))) ||
    (decl?.kind === "string-union" && s.discriminant === "" &&
      !!decl.values?.length && decl.values.every(m => covered.has(m)));
  const defaultRes = s.defaultBody.length > 0
    ? resolveBlockWithFlow(s.defaultBody, armCtx(defaultVariant))
    : exhaustive
      ? null
      : { stmts: [] as TStmt[], exit: armCtx(defaultVariant).flow as FlowExit };
  const exits: FlowExit[] = caseResults.map(c => c.exit);
  if (defaultRes) exits.push(defaultRes.exit);
  return {
    stmt: {
      kind: "switch",
      expr,
      discriminant: s.discriminant,
      cases: caseResults.map(c => ({ label: c.label, body: c.stmts })),
      defaultBody: defaultRes ? defaultRes.stmts : [],
    },
    merged: joinAll(exits),
  };
}

function resolveBlock(stmts: RawStmt[], ctx: Ctx): TStmt[] {
  return resolveBlockWithFlow(stmts, ctx).stmts;
}

function resolveBlockWithFlow(stmts: RawStmt[], ctx: Ctx): { stmts: TStmt[]; exit: FlowExit } {
  const result: TStmt[] = [];
  let env = ctx.env;
  let flow = ctx.flow;
  const declared = new Set<string>();
  let terminated = false;

  for (const s of stmts) {
    const currentCtx = { ...ctx, env, flow };
    if (s.kind === "if" || s.kind === "switch") {
      const { stmt, merged } = s.kind === "if"
        ? resolveIfWithFlow(s, currentCtx)
        : resolveSwitchWithFlow(s, currentCtx);
      result.push(stmt);
      if (merged === "terminated") terminated = true;
      else flow = merged;
      continue;
    }

    const [typed, nextEnv] = resolveStmt(s, currentCtx);
    result.push(typed);
    if (s.kind === "let" || s.kind === "ghostLet") {
      declared.add(s.name);
      flow = leaveScope(flow, [s.name]);
    }
    env = nextEnv;
    if (isTerminatorKind(s.kind)) {
      terminated = true;
    }

    // Invalidate any flow facts (vars, paths, k in m indices) mutated by `s`.
    flow = invalidate(flow, [s], undefined, invalidateOptsOf(env, ctx.typeDecls));

    // Assignment narrowing (#340) & union reassignment tracking (#405):
    // re-establish narrowings proved by the assigned RHS.
    if (s.kind === "assign") {
      const fCtx = flowCtxOf(currentCtx);
      const parts = s.target.split(".");
      const root = parts[0]!;
      const isNullLit = s.value.kind === "var" && s.value.name === "null";
      const isUndefLit = s.value.kind === "var" && s.value.name === "undefined";
      const isDefinitelyPresent = (targetStorage: Ty): boolean => {
        if (isUndefLit || isNullLit) return false;
        const rhsCtx: Ctx = { ...currentCtx, returnTy: targetStorage };
        const rawTy = resolveExpr(s.value, rhsCtx).ty;
        return rawTy.kind !== "optional" && rawTy.kind !== "nullish" &&
          rawTy.kind !== "void" && rawTy.kind !== "null" && rawTy.kind !== "unknown";
      };
      if (parts.length > 1) {
        // Dotted assignment to an optional/nullish field (`box.val = 5`):
        // re-narrow that path when the RHS is definitely present.
        let fieldTy: Ty | undefined = lookup(env, root);
        for (let i = 1; i < parts.length && fieldTy; i++) {
          const cur = (fieldTy.kind === "optional" || fieldTy.kind === "nullish") ? fieldTy.inner : fieldTy;
          fieldTy = lookupFieldTy(cur, parts[i]!, currentCtx).ty;
        }
        if ((fieldTy?.kind === "optional" || fieldTy?.kind === "nullish") && isDefinitelyPresent(fieldTy)) {
          flow = addPath(flow, {
            path: { rootVar: root, steps: parts.slice(1).map(name => ({ kind: "field" as const, name })) },
            narrowedTy: fieldTy.inner,
          });
        }
      } else {
        const storage = lookup(env, s.target);
        if ((storage?.kind === "optional" || storage?.kind === "nullish") && isDefinitelyPresent(storage)) {
          flow = refineVar(flow, s.target, storage.inner, fCtx.canonicalVar);
        } else if (storage?.kind === "user") {
          const synth = findSynthArrayUnion(storage.name, ctx.typeDecls);
          if (synth && typed.kind === "assign") {
            if (typed.value.kind === "call" && typed.value.ctorOf === synth.name && typed.value.fn.kind === "var" &&
                (typed.value.fn.name === "ArrayBranch" || typed.value.fn.name === "NonArrayBranch")) {
              flow = assumeVariant(flow, { rootVar: s.target, steps: [] }, storage, typed.value.fn.name, fCtx);
            }
          } else {
            const udecl = declOfKind(ctx.typeDecls, tyBaseName(storage.name), "discriminated-union");
            if (udecl?.discriminant && typed.kind === "assign" && typed.value.kind === "record") {
              let nextVariant: string | undefined;
              const tagF = typed.value.fields.find(f => f.name === udecl.discriminant);
              if (tagF?.value.kind === "str" || tagF?.value.kind === "bool") {
                nextVariant = String(tagF.value.value);
              } else if (typed.value.spread && typed.value.ofVariant && !tagF) {
                nextVariant = typed.value.ofVariant;
              }
              if (nextVariant) {
                flow = addPath(flow, { path: { rootVar: s.target, steps: [] }, narrowedTy: storage, variant: nextVariant });
              }
            }
          }
        }
      }
    }

    // Loop invariants hold on normal loop exit (when no direct `break` can
    // skip the invariant check), so restore outer `k in m` atoms established
    // by the loop's invariants.
    if (((s.kind === "while" && typed.kind === "while") || (s.kind === "forof" && typed.kind === "forof")) &&
        !hasDirectBreak(s.body)) {
      let invFlow = addInAtoms(EMPTY_FLOW, typed.invariants.flatMap(extractInAtoms));
      if (typed.kind === "forof") {
        invFlow = leaveScope(invFlow, [...typed.names, typed.idx]);
      } else if (s.kind === "while") {
        invFlow = invalidate(invFlow, [], s.cond, invalidateOptsOf(env, ctx.typeDecls));
      }
      flow = addInAtoms(flow, invFlow.indices);
    }

    // Assert narrowing: `//@ assert k in m` adds atoms for the rest of the block.
    if (typed.kind === "assert") {
      flow = addInAtoms(flow, extractInAtoms(typed.expr));
    }
  }
  return {
    stmts: result,
    exit: terminated ? "terminated" : leaveScope(flow, declared),
  };
}

function resolveStmt(s: RawStmt, ctx: Ctx): [TStmt, Env | null] {
  switch (s.kind) {
    case "let": {
      // No source annotation → infer type from initializer (resolved first).
      if (s.tsType === null) {
        const init = resolveExpr(s.init, ctx);
        const ty = init.ty;
        const mutable = s.mutable || isRefMutableInTS(ty);
        return [{ kind: "let", name: s.name, ty, mutable, init }, extend(ctx.env, s.name, ty)];
      }
      // expandAlias unwraps an array/collection alias (`type Board = number[]`)
      // to its underlying type, so array methods / index-assignment on the
      // local dispatch correctly (params get the same treatment, see makeParams).
      const declTy = expandAlias(
        ctx.overrides.has(s.name)
          ? parseSpecType(ctx.overrides.get(s.name)!)
          : (s.type ?? parseSpecType(s.tsType)),
        ctx.typeDecls,
      );
      // Propagate declared type as returnTy so nested record expressions resolve
      // union variants correctly (e.g., EffectState → mode: EffectMode → { kind:
      // 'Idle' }). Arrays too, so `const xs: Foo[] = [{...}]` threads the element
      // type into the array literal (see the arrayLiteral case). Optionals too
      // (`const r: TExpr | null = cond ? {…} : null`) — the record case unwraps
      // one optional level when consulting returnTy.
      const initCtx = (declTy.kind === "user" || declTy.kind === "array" || declTy.kind === "optional" || declTy.kind === "nullish")
        ? { ...ctx, returnTy: declTy } : ctx;
      let init = coerceStr(resolveExpr(s.init, initCtx), declTy, ctx.typeDecls);
      // Under noUncheckedIndexedAccess, TS gives `const e = arr[i]` type T | undefined
      // while the index expression itself resolves to T. Leave that mismatch intact:
      // narrow.ts's ruleOptionalIndexBinding adds the runtime bounds guard and the
      // corresponding Some/None branches. Wrapping here would turn it into an
      // unconditional Some(arr[i]) and prevent that JS-semantics rewrite from firing.
      const deferOptionalIndex = declTy.kind === "optional" && init.kind === "index" &&
        init.obj.ty.kind === "array" && init.ty.kind !== "optional";
      if (!deferOptionalIndex) init = coerceToTargetTy(init, declTy, ctx.typeDecls);
      let ty: Ty;
      if (isUnmodeledTy(declTy, ctx.typeDecls) && !isUnmodeledTy(init.ty, ctx.typeDecls)) {
        // ts-morph's declared type is opaque to us (an expanded union it made
        // by inlining an alias we shadow via declare-type, or any-laden), but
        // LS resolved the initializer to something concrete. Take the structure
        // from `init.ty`, keeping only the optionality ts-morph reported.
        ty = declTy.kind === "nullish" && init.ty.kind !== "nullish"
          ? { kind: "nullish", inner: init.ty.kind === "optional" ? init.ty.inner : init.ty }
          : declTy.kind === "optional" && init.ty.kind !== "optional"
            ? { ...declTy, inner: init.ty }
            : init.ty;
      } else if (isWidenedStringUnionTy(declTy, init.ty, ctx.typeDecls) && !ctx.overrides.has(s.name)) {
        // ts-morph widened a string-union to `string`; keep the initializer's
        // datatype so `local === "lit"` lowers to a discriminant test.
        ty = init.ty;
      } else if ((declTy.kind === "int" || declTy.kind === "nat") && init.ty.kind === "real" && !ctx.overrides.has(s.name)) {
        // TS infers `number` (→ int/nat) for an expression LS computes as `real`
        // (e.g. `a / b`, now real division). `number` can't tell them apart, so
        // trust the real-valued initializer — unless the user pinned the type.
        ty = init.ty;
      } else {
        // Map indexing: TS says T, but access can fail → use Optional<T> from init
        ty = (declTy.kind !== "optional" && declTy.kind !== "nullish" && init.ty.kind === "optional") ? init.ty : declTy;
      }
      // const collections are mutable in value-semantics world (TS mutates in place, Dafny/Lean reassign)
      const mutable = s.mutable || isRefMutableInTS(ty);
      return [{ kind: "let", name: s.name, ty, mutable, init }, extend(ctx.env, s.name, ty)];
    }

    case "assign": {
      const entry = binding(ctx.env, s.target);
      if (entry?.argumentPack || entry?.value) {
        throw new Error(`assignment to callback binding '${s.target}' requires materializing its argument value`);
      }
      entry?.onRead?.();
      // For dotted writes (`sh.value = ...`, `b.sh.value = ...`), record any
      // narrowed union variant at each step along the owner chain so
      // transform/emit use the right collision-renamed destructors and Lean
      // inductive match-updates at arbitrary nesting depth.
      let ownerVariants: (string | undefined)[] | undefined;
      let targetTy: Ty = lookup(ctx.env, s.target) ?? { kind: "unknown" as const };
      if (s.target.includes(".") && !s.target.startsWith("this.")) {
        const parts = s.target.split(".");
        const root = parts[0]!;
        const fields = parts.slice(1);
        const variants: (string | undefined)[] = [];
        let curTy: Ty | undefined = lookup(ctx.env, root);
        for (let i = 0; i < fields.length; i++) {
          const v = lookupPathVariant(ctx.flow, { rootVar: root, steps: fields.slice(0, i).map(name => ({ kind: "field" as const, name })) });
          variants.push(v);
          if (curTy) {
            const unwrapped = (curTy.kind === "optional" || curTy.kind === "nullish") ? curTy.inner : curTy;
            if (unwrapped.kind === "user") {
              const decl = findDecl(ctx, tyBaseName(unwrapped.name));
              if (decl?.kind === "discriminated-union" && decl.variants) {
                const variant = (v ? decl.variants.find(vi => vi.name === v) : undefined)
                  ?? decl.variants.find(vi => vi.fields.some(f => f.name === fields[i]));
                curTy = variant?.fields.find(f => f.name === fields[i])?.type;
              } else if (decl?.kind === "record" && decl.fields) {
                curTy = decl.fields.find(f => f.name === fields[i])?.type;
              } else {
                curTy = undefined;
              }
            } else {
              curTy = undefined;
            }
          }
        }
        if (variants.some(v => v !== undefined)) ownerVariants = variants;
        if (curTy) targetTy = curTy;
      }
      // Coerce RHS against the variable's declared storage type (not a narrowed
      // flow type) so reassignments like `v = 7` or `v = undefined` stay typed
      // as `Option<T>`.
      // Propagate the target's type as returnTy, mirroring the annotated-let
      // case, so record/union literals and array literals in the RHS resolve
      // to their named datatypes.
      const valueCtx = (targetTy.kind === "user" || targetTy.kind === "array" || targetTy.kind === "optional" || targetTy.kind === "nullish")
        ? { ...ctx, returnTy: targetTy } : ctx;
      const value = coerceToTargetTy(resolveExpr(s.value, valueCtx), targetTy, ctx.typeDecls);
      return [{ kind: "assign", target: entry?.emittedName ?? s.target, value, ...(ownerVariants ? { ownerVariants } : {}) }, ctx.env];
    }

    case "return": {
      const value = coerceToTargetTy(resolveExpr(s.value, ctx), ctx.returnTy, ctx.typeDecls);
      return [{ kind: "return", value }, ctx.env];
    }

    case "break":
      return [{ kind: "break" }, ctx.env];

    case "continue":
      return [{ kind: "continue" }, ctx.env];

    case "expr":
      return [{ kind: "expr", expr: resolveExpr(s.expr, ctx) }, ctx.env];

    case "if":
      return [resolveIfWithFlow(s, ctx).stmt, ctx.env];

    case "while": {
      // Any variable, path, or map index mutated inside the loop cannot keep a
      // pre-loop narrowing across iterations (including inside the condition
      // and invariants on back-edges).
      const invOpts = invalidateOptsOf(ctx.env, ctx.typeDecls);
      const loopFlow = invalidate(ctx.flow, s.body, s.cond, invOpts);
      const loopCtx: Ctx = withFlow(ctx, loopFlow);
      const loopSpecCtx = { ...loopCtx, inSpec: true };
      const resolvedInvariants = resolveSpecs(s.invariants, loopSpecCtx, "indices");
      // Loop invariants hold before every guard and decreases evaluation, but
      // `done_with` is resolved in `loopSpecCtx` (without invariant atoms) since
      // Lean lowers both `break` and early `return` to loop exits that skip the
      // invariant check.
      const headFlow = addInAtoms(loopFlow, resolvedInvariants.flatMap(extractInAtoms));
      const headCtx: Ctx = withFlow(loopCtx, headFlow);
      const headSpecCtx = { ...headCtx, inSpec: true };
      const resolvedCond = resolveExpr(s.cond, headCtx);
      // Invariants and presence checks in the `while` condition (#339) both hold
      // at the top of the loop body, minus anything the guard itself may mutate.
      const bodyFlow = invalidate(
        assume(headFlow, resolvedCond, true, flowCtxOf(headCtx)),
        [], s.cond, invOpts,
      );
      return [{
        kind: "while",
        cond: resolvedCond,
        invariants: resolvedInvariants,
        decreases: s.decreases ? resolveSpec(s.decreases, headSpecCtx) : null,
        doneWith: s.doneWith ? resolveSpec(s.doneWith, loopSpecCtx) : null,
        body: resolveBlock(s.body, withFlow(headCtx, bodyFlow)),
      }, ctx.env];
    }

    case "forof": {
      const iterable = resolveExpr(s.iterable, ctx);
      // Determine element types for each destructured name
      const nameTypes: Ty[] = [];
      let env = ctx.env;
      if (s.names.length === 1) {
        // Single name: element type from array/set
        const elemTy: Ty = iterable.ty.kind === "array" ? iterable.ty.elem
          : iterable.ty.kind === "set" ? iterable.ty.elem
          : { kind: "unknown" };
        nameTypes.push(elemTy);
      } else if (s.names.length >= 2 && iterable.ty.kind === "map") {
        // Map destructuring: [key, value]
        nameTypes.push(iterable.ty.key, iterable.ty.value);
      } else if (s.names.length >= 2 && iterable.ty.kind === "array" && iterable.ty.elem.kind === "tuple") {
        // Array of tuples: bind each name to its slot type.
        const elems = iterable.ty.elem.elems;
        for (let i = 0; i < s.names.length; i++) nameTypes.push(elems[i] ?? { kind: "unknown" });
      } else {
        // General tuple destructuring: all unknown
        for (const _ of s.names) nameTypes.push({ kind: "unknown" });
      }
      // The loop counter is minted by LexicalNames during extraction (or here
      // for synthetic RawForOf nodes) and recorded on the loop so transform
      // emits the same name a spec here refers to.
      let idxName = s.idx;
      if (!idxName) {
        const count = ctx.forofCounts.get(s.names[0]) ?? 0;
        ctx.forofCounts.set(s.names[0], count + 1);
        idxName = freshName(`_${s.names[0]}_idx${count === 0 ? "" : count + 1}`);
      }
      const loopFlow = leaveScope(
        invalidate(ctx.flow, s.body, s.iterable, invalidateOptsOf(ctx.env, ctx.typeDecls)),
        s.names,
      );
      env = extend(env, idxName, { kind: "nat" });
      for (let j = 0; j < s.names.length; j++) {
        env = extend(env, s.names[j], nameTypes[j] ?? { kind: "unknown" });
      }
      const bodyCtx: Ctx = { ...ctx, env, flow: loopFlow };
      const bodySpecCtx = { ...bodyCtx, inSpec: true };
      const resolvedInvariants = resolveSpecs(s.invariants, bodySpecCtx, "indices");
      const loopBodyCtx = withFlow(bodyCtx, addInAtoms(loopFlow, resolvedInvariants.flatMap(extractInAtoms)));
      return [{
        kind: "forof", names: s.names, nameTypes, iterable, idx: idxName,
        invariants: resolvedInvariants,
        doneWith: s.doneWith ? resolveSpec(s.doneWith, bodySpecCtx) : null,
        body: resolveBlock(s.body, loopBodyCtx),
      }, ctx.env];
    }

    case "throw":
      return [{ kind: "throw" }, ctx.env];

    case "switch":
      return [resolveSwitchWithFlow(s, ctx).stmt, ctx.env];

    case "ghostLet": {
      const specCtx = { ...ctx, inSpec: true };
      // Handle new Set<T>() / new Map<K,V>() constructors
      const collMatch = s.init.match(/^new\s+(Set|Map)<(.+)>\(\)$/);
      const collTsType = collMatch ? `${collMatch[1]}<${collMatch[2]}>` : null;
      const init = collMatch && collTsType
        ? resolveExpr({ kind: "emptyCollection", collectionType: collMatch[1] as "Set" | "Map", tsType: collTsType, type: parseSpecType(collTsType), fromSpec: true }, specCtx)
        : resolveExpr(parseExpr(s.init), specCtx);
      const ty = s.tsType ? parseSpecType(s.tsType) : init.ty;
      return [{ kind: "ghostLet", name: s.name, ty, init }, extend(ctx.env, s.name, ty)];
    }

    case "ghostAssign": {
      const specCtx = { ...ctx, inSpec: true };
      const value = resolveExpr(parseExpr(s.value), specCtx);
      return [{ kind: "ghostAssign", target: s.target, value }, ctx.env];
    }

    case "assert": {
      const specCtx = { ...ctx, inSpec: true };
      const expr = resolveExpr(parseExpr(s.expr), specCtx);
      return [{ kind: "assert", expr, assumed: s.assumed }, ctx.env];
    }
  }
}

// ── Pure / return-in-loop detection ──────────────────────────

/** Syntactic purity: only `return`, immutable `let`, `if`, and `switch` in the
 *  function's own statements, and no `havoc` anywhere (including inside lambdas).
 *  Exhaustive over `RawStmt` so any new statement kind must be classified
 *  explicitly; `computePureFns` propagates syntactic impurity to callers. */
function isSyntacticallyPure(stmts: RawStmt[]): boolean {
  let impure = false;
  // Havoc lowers to Dafny's `*`, which is only valid in a method — scan everywhere.
  walkRawStmts(stmts, undefined, e => { if (e.kind === "havoc") impure = true; });
  if (impure) return false;
  // Statement-level impurity only inspects the function's own blocks, not nested lambdas.
  walkRawStmts(stmts, s => {
    switch (s.kind) {
      case "return":
      case "if":
      case "switch":
        return;
      case "let":
        if (s.mutable) impure = true;
        return;
      case "while":
      case "forof":
      case "assign":
      case "expr":
      case "break":
      case "continue":
      case "throw":
      case "assert":
      case "ghostLet":
      case "ghostAssign":
        impure = true;
        return;
      default: { const _: never = s; void _; }
    }
  });
  return !impure;
}

// ── Call graph ──────────────────────────────────────────────

/** Collect all same-file function calls from statements (including inside lambdas). */
function collectCallsStmts(stmts: RawStmt[], fns: Set<string>, out: Set<string>): void {
  const visitExpr = (e: RawExpr): void => {
    if (e.kind === "emptyCollection" || e.kind === "optChain") return;
    if (e.kind === "call" && e.fn.kind === "var" && fns.has(e.fn.name)) out.add(e.fn.name);
    forEachRawExprChild(e, visitExpr, visitStmt);
  };
  const visitStmt = (s: RawStmt): void => {
    forEachRawStmtChild(s, visitExpr, visitStmt);
  };
  stmts.forEach(visitStmt);
}

function isMethodField(objTy: Ty, field: string, ofVariant: string | undefined, ctx: Ctx): boolean {
  const expanded = expandAlias(objTy, ctx.typeDecls);
  if (expanded.kind !== "user") return false;
  const decl = findDecl(ctx, tyBaseName(expanded.name));
  if (decl?.kind === "record") {
    return decl.fields?.find(f => f.name === field)?.isMethod === true;
  }
  if (decl?.kind === "discriminated-union" && decl.variants) {
    if (ofVariant) {
      return decl.variants.find(v => v.name === ofVariant)?.fields.find(f => f.name === field)?.isMethod === true;
    }
    return decl.variants.some(v => v.fields.find(f => f.name === field)?.isMethod === true);
  }
  return false;
}

/** Whether a raw function body invokes any extern resolved as impure. */
function containsImpureExternCall(stmts: RawStmt[], names: Set<string>): boolean {
  if (names.size === 0) return false;
  let hit = false;
  walkRawStmts(stmts, undefined, e => {
    if (hit || e.kind !== "call") return;
    const callee = rawCalleeName(e.fn);
    if (callee && names.has(callee)) hit = true;
  });
  return hit;
}

function computePureFns(functions: RawFunction[], externDecls: import("./rawir.js").RawExtern[]): Set<string> {
  const allFnNames = new Set(functions.map(fn => fn.name));
  const impureExternNames = new Set(
    externDecls.filter(ext => ext.impure).flatMap(ext => [ext.qualified, ext.flat]),
  );
  // //@ pure functions are always considered pure — never taint callers
  const forcePure = new Set(functions.filter(fn => fn.pure).map(fn => fn.name));

  // Build call graph: fn → set of same-file functions it calls
  const callGraph = new Map<string, Set<string>>();
  for (const fn of functions) {
    const calls = new Set<string>();
    collectCallsStmts(fn.body, allFnNames, calls);
    callGraph.set(fn.name, calls);
  }

  // Seed: syntactically non-pure functions (skip //@ pure)
  const nonPure = new Set(
    functions.filter(fn => !forcePure.has(fn.name) &&
      (!isSyntacticallyPure(fn.body) || containsImpureExternCall(fn.body, impureExternNames)))
      .map(fn => fn.name)
  );

  // Build reverse graph: fn → set of functions that call it
  const callers = new Map<string, Set<string>>();
  for (const name of allFnNames) callers.set(name, new Set());
  for (const [caller, callees] of callGraph) {
    for (const callee of callees) callers.get(callee)!.add(caller);
  }

  // Propagate impurity through reverse call graph (skip //@ pure)
  const worklist = [...nonPure];
  while (worklist.length > 0) {
    const fn = worklist.pop()!;
    for (const caller of callers.get(fn) ?? []) {
      if (!nonPure.has(caller) && !forcePure.has(caller)) {
        nonPure.add(caller);
        worklist.push(caller);
      }
    }
  }

  return new Set(functions.map(fn => fn.name).filter(name => !nonPure.has(name)));
}

// ── Resolve function / module ────────────────────────────────

function resolveFunction(
  fn: RawFunction, typeDecls: TypeDeclInfo[], pureFns: Set<string>,
  fnTypeParams: Map<string, string[]> = new Map(),
  fnParams: Map<string, Ty[]> = new Map(), fnReturns: Map<string, Ty> = new Map(),
  externs: Map<string, ExternSignature> = new Map(),
  moduleConstants: Map<string, Ty> = new Map(),
  shadowedIntrinsics: ReadonlySet<string> = new Set(),
  opts?: { thisBinding?: { name: string; ty: Ty }; forcePure?: boolean }
): TFunction {

  const overrides = new Map(fn.typeAnnotations.map(a => [a.name, a.type]));
  const params: TParam[] = fn.params.map(p => ({ name: p.name, ty: expandAlias(resolveRawType(p.type, p.tsType, overrides, p.name), typeDecls) }));
  const returnTy = expandAlias(resolveRawType(fn.returnTy, fn.returnType, overrides, "\\result"), typeDecls);

  let env: Env | null = null;
  // Module-level constants are in scope for every function body. Added before
  // params so a param named the same as a const would shadow it (param wins).
  for (const [name, ty] of moduleConstants) env = extend(env, name, ty);
  if (opts?.thisBinding) env = extend(env, opts.thisBinding.name, opts.thisBinding.ty);
  for (const p of params) env = extend(env, p.name, p.ty);

  const baseCtx: Ctx = { env, typeDecls, typeParams: new Set(fn.typeParams), overrides, allowResult: false, returnTy, pureFns, fnTypeParams, fnParams, fnReturns, externs, shadowedIntrinsics, inSpec: false, inLambda: false, flow: EMPTY_FLOW, forofCounts: new Map() };
  const requiresCtx: Ctx = { ...baseCtx, inSpec: true };
  const ensuresCtx: Ctx = { ...baseCtx, env: extend(env, "\\result", returnTy), allowResult: true, inSpec: true };

  // Apply type parameter constraints from //@ type T (==) annotations
  const typeParams = fn.typeParams.map(tp => {
    const constraint = overrides.get(tp);
    return constraint ? `${tp}${constraint}` : tp;
  });

  // Resolve requires first so we can extract any `k in m` atoms and seed them
  // into the body context and the ensures context — they hold for the whole
  // body (pure fns) and for post-state references in the ensures (map params
  // aren't mutated through their binding in the Dafny translation).
  const resolvedRequires = resolveSpecs(fn.requires, requiresCtx, "all");
  const requiresAtoms = resolvedRequires.flatMap(extractInAtoms);
  const bodyCtx = withFlow(baseCtx, addInAtoms(baseCtx.flow, requiresAtoms));
  const ensuresCtxNarrowed = withFlow(ensuresCtx, addInAtoms(ensuresCtx.flow, requiresAtoms));

  return {
    name: fn.name, typeParams, params, returnTy,
    requires: resolvedRequires,
    ensures: resolveSpecs(fn.ensures, ensuresCtxNarrowed),
    decreases: fn.decreases ? resolveSpec(fn.decreases, requiresCtx) : null,
    isPure: opts?.forcePure !== undefined ? opts.forcePure : pureFns.has(fn.name),
    forcePure: fn.pure,
    ...(fn.pureEnsures !== undefined ? { pureEnsures: fn.pureEnsures } : {}),
    autohavoc: fn.autohavoc,
    body: resolveBlock(fn.body, bodyCtx),
  };
}

function resolveClass(cls: import("./rawir.js").RawClass, typeDecls: TypeDeclInfo[], pureFns: Set<string>, fnTypeParams: Map<string, string[]> = new Map(), fnParams: Map<string, Ty[]> = new Map(), fnReturns: Map<string, Ty> = new Map(), externs: Map<string, ExternSignature> = new Map(), moduleConstants: Map<string, Ty> = new Map(), shadowedIntrinsics: ReadonlySet<string> = new Set()): import("./typedir.js").TClass {
  const fields = cls.fields.map(f => ({ name: f.name, ty: expandAlias(f.type ?? parseSpecType(f.tsType), typeDecls) }));
  // Create a synthetic record type for 'this' so field access resolves
  const thisType: Ty = { kind: "user", name: cls.name };
  const thisDecl: TypeDeclInfo = { name: cls.name, kind: "record", fields: cls.fields.map((f, i) => ({ name: f.name, tsType: f.tsType, type: fields[i].ty })) };
  const allTypeDecls = [...typeDecls, thisDecl];

  const methods = cls.methods.map(fn =>
    resolveFunction(fn, allTypeDecls, pureFns, fnTypeParams, fnParams, fnReturns, externs, moduleConstants, shadowedIntrinsics, {
      thisBinding: { name: "this", ty: thisType },
      forcePure: false,  // class methods are never pure (they access this)
    })
  );

  return { name: cls.name, fields, methods };
}

/** Pre-compute Ty on all TypeDeclInfo fields/variants/aliases.
 *  Called once per module so consumers can read field.type instead of re-parsing tsType. */
function precomputeFieldTypes(typeDecls: TypeDeclInfo[]) {
  precomputeFieldTypesInner(typeDecls);
  // Expand alias references inside record/variant field types so downstream
  // code doesn't have to follow `user("Ruleset")` indirection at every lookup.
  for (const d of typeDecls) {
    if (d.fields) for (const f of d.fields) if (f.type) f.type = expandAlias(f.type, typeDecls);
    if (d.variants) for (const v of d.variants) for (const f of v.fields) if (f.type) f.type = expandAlias(f.type, typeDecls);
  }
}

function precomputeFieldTypesInner(typeDecls: TypeDeclInfo[]) {
  for (const d of typeDecls) {
    if (d.fields) for (const f of d.fields) if (!f.type) f.type = parseSpecType(f.tsType);
    if (d.variants) for (const v of d.variants) for (const f of v.fields) if (!f.type) f.type = parseSpecType(f.tsType);
    if (d.aliasOf && !d.aliasOfTy) d.aliasOfTy = parseSpecType(d.aliasOf);
  }
}

export function resolveModule(raw: RawModule): TModule {
  callbackCounter = 0;
  mergeBinder = 0;
  _warnedRefEq.clear();
  precomputeFieldTypes(raw.typeDecls);
  const pureFns = computePureFns(raw.functions, raw.externs ?? []);
  // Pre-compute function parameter and return types
  const fnTypeParams = new Map<string, string[]>();
  const fnParams = new Map<string, Ty[]>();
  const fnReturns = new Map<string, Ty>();
  for (const fn of raw.functions) {
    const overrides = new Map(fn.typeAnnotations.map(a => [a.name, a.type]));
    if (fn.typeParams.length > 0) fnTypeParams.set(fn.name, fn.typeParams);
    fnParams.set(fn.name, fn.params.map(p => expandAlias(resolveRawType(p.type, p.tsType, overrides, p.name), raw.typeDecls)));
    fnReturns.set(fn.name, expandAlias(resolveRawType(fn.returnTy, fn.returnType, overrides, "\\result"), raw.typeDecls));
  }
  // Externs: resolve param/return types once. For bare-name externs (no dot),
  // also register in fnReturns so ordinary `foo(args)` calls get the right
  // return type at resolution; dotted externs are handled in resolveExpr's
  // call case via the externs map directly.
  const externs = new Map<string, ExternSignature>();
  const externDeclaredSigs = new Map<string, { params: Ty[]; returnTy: Ty }>();
  // First pass: register expanded signatures for call-site typing and spec
  // resolution (so collection aliases like `Multiset = Map<string, number>`
  // expose `.has`/`.get` inside lifted contracts), while retaining the
  // declared alias names (`AssistantMessage`, `Multiset`) for the emitted
  // extern header so existing generated signatures stay stable.
  for (const ext of raw.externs ?? []) {
    const declaredParams = ext.params.map(p => p.type ?? parseSpecType(p.tsType));
    const declaredReturnTy = ext.returnTy ?? parseSpecType(ext.returnType);
    externDeclaredSigs.set(ext.qualified, { params: declaredParams, returnTy: declaredReturnTy });
    const params = declaredParams.map(ty => expandAlias(ty, raw.typeDecls));
    const returnTy = expandAlias(declaredReturnTy, raw.typeDecls);
    externs.set(ext.qualified, { flat: ext.flat, typeParams: ext.typeParams, params, returnTy, impure: ext.impure });
    if (!ext.qualified.includes(".")) {
      fnReturns.set(ext.qualified, returnTy);
      if (!fnParams.has(ext.qualified)) fnParams.set(ext.qualified, params);
      if (ext.typeParams.length > 0 && !fnTypeParams.has(ext.qualified)) fnTypeParams.set(ext.qualified, ext.typeParams);
    }
  }
  const moduleShadowed = new Set<string>(raw.shadowedIntrinsics ?? [...fnReturns.keys(), ...externs.keys()]);
  // Second pass: resolve the lifted `requires`/`ensures` strings in each
  // extern's own param scope. `\result` is in scope under `ensures`.
  const tExterns = (raw.externs ?? []).map(ext => {
    const sig = externs.get(ext.qualified)!;
    const declared = externDeclaredSigs.get(ext.qualified)!;
    let env: Env | null = null;
    for (let i = 0; i < ext.params.length; i++) {
      env = extend(env, ext.params[i].name, sig.params[i]);
    }
    const extShadowed = new Set<string>(ext.shadowedIntrinsics ?? moduleShadowed);
    const baseCtx: Ctx = { env, typeDecls: raw.typeDecls, typeParams: new Set(ext.typeParams), overrides: new Map(), allowResult: false, returnTy: sig.returnTy, pureFns, fnTypeParams, fnParams, fnReturns, externs, shadowedIntrinsics: extShadowed, inSpec: true, inLambda: false, flow: EMPTY_FLOW, forofCounts: new Map() };
    const ensuresCtx: Ctx = { ...baseCtx, env: extend(env, "\\result", sig.returnTy), allowResult: true };
    const resolveClauses = (kind: "requires" | "ensures", ctx: Ctx) => ext[kind].map(s => {
      try {
        return resolveSpec(s, ctx);
      } catch (e) {
        const reason = e instanceof Error ? e.message : String(e);
        throw new Error(`extern ${ext.qualified}: //@ ${kind} ${s}: ${reason}`);
      }
    });
    return {
      qualified: ext.qualified,
      flat: ext.flat,
      typeParams: ext.typeParams,
      params: ext.params.map((p, i) => ({ name: p.name, ty: declared.params[i] })),
      returnTy: declared.returnTy,
      requires: resolveClauses("requires", baseCtx),
      ensures: resolveClauses("ensures", ensuresCtx),
      impure: ext.impure,
      ...(ext.pureEnsures !== undefined ? { pureEnsures: ext.pureEnsures } : {}),
    };
  });
  const emptyCtx: Ctx = { env: null, typeDecls: raw.typeDecls, typeParams: new Set(), overrides: new Map(), allowResult: false, returnTy: { kind: "int" }, pureFns, fnTypeParams, fnParams, fnReturns, externs, shadowedIntrinsics: moduleShadowed, inSpec: false, inLambda: false, flow: EMPTY_FLOW, forofCounts: new Map() };
  let constantEnv: Env | null = null;
  const constants = (raw.constants ?? []).map(c => {
    const declaredTy = expandAlias(c.type ?? parseSpecType(c.tsType), raw.typeDecls);
    // Propagate the declared type into the value's resolution context so that
    // record literals on map-typed constants (e.g. `Record<string, number>`)
    // get their `ty` set to `map<...>` rather than `user("...")`.
    const valueCtx: Ctx = { ...emptyCtx, env: constantEnv, returnTy: declaredTy };
    const value = resolveExpr(c.value, valueCtx);
    // TypeScript's number defaults to int, but fractional initializers need real.
    const ty = declaredTy.kind === "int" && value.ty.kind === "real" ? value.ty : declaredTy;
    constantEnv = extend(constantEnv, c.name, ty);
    return { name: c.name, ty, value: coerceToTargetTy(value, ty, raw.typeDecls) };
  });
  const moduleConstants = new Map<string, Ty>(constants.map(c => [c.name, c.ty]));

  return {
    file: raw.file,
    typeDecls: raw.typeDecls,
    externs: tExterns,
    constants,
    functions: raw.functions.map(fn => resolveFunction(fn, raw.typeDecls, pureFns, fnTypeParams, fnParams, fnReturns, externs, moduleConstants, moduleShadowed)),
    classes: (raw.classes ?? []).map(cls => resolveClass(cls, raw.typeDecls, pureFns, fnTypeParams, fnParams, fnReturns, externs, moduleConstants, moduleShadowed)),
  };
}
