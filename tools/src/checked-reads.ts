/**
 * Post-narrow checked-read insertion (`midspiral/LemmaScript#387`, Milestone 4 /
 * `robertpenner/LemmaScript#52`).
 *
 * After `narrow.ts`'s `someMatch` / `tagMatch` drivers run, any access path
 * that `resolve.ts` proved non-optional (via `&&`/`||` chains, `if ... else`,
 * `while` presence guards, or definite assignment narrowing) whose underlying
 * storage binding is still `Option<T>` is wrapped in an explicit
 * `{ kind: "checkedUnwrap", expr, ty }`.
 *
 * Lowering `checkedUnwrap` emits a backend-checked projection (`.value` in
 * Dafny, `.get (by grind)` in Lean) directly on the live storage variable,
 * without introducing match-binder copies, sequential `if i_branch0` splits,
 * or unnecessary `i_compareN` temporaries.
 */

import type { TExpr, TFunction, TModule, TStmt, Ty } from "./typedir.js";
import type { FieldInfo, TypeDeclInfo } from "./types.js";
import { builtinSpec } from "./builtins.js";
import { declOfDotted, tyBaseName } from "./typedecls.js";

const ARITH = new Set(["+", "-", "*", "/", "%", "**"]);

interface Scope {
  /** Storage types for variables and `someMatch`-bound paths. */
  types: Map<string, Ty>;
}

export function pathKey(e: TExpr): string | null {
  if (e.kind === "var") return e.name;
  if (e.kind === "checkedUnwrap") return pathKey(e.expr);
  if (e.kind === "field") {
    const inner = pathKey(e.obj);
    return inner === null ? null : `${inner}.${e.field}`;
  }
  return null;
}

export function isNullable(ty: Ty | null): ty is Extract<Ty, { kind: "optional" | "nullish" }> {
  return ty !== null && (ty.kind === "optional" || ty.kind === "nullish");
}

function fieldInfoTy(f: FieldInfo | null): Ty | null {
  if (!f?.type) return null;
  const ty = f.type;
  if (!f.optionalKey) return ty;
  if (ty.kind === "nullish") return ty;
  if (ty.kind === "optional") {
    return ty.absent === "null" ? { kind: "nullish", inner: ty.inner } : ty;
  }
  return { kind: "optional", inner: ty };
}

function declField(decl: TypeDeclInfo, field: string, ofVariant: string | undefined): FieldInfo | null {
  if (decl.kind === "record") return decl.fields?.find(f => f.name === field) ?? null;
  if (decl.kind !== "discriminated-union" || !decl.variants) return null;
  const variants = ofVariant ? decl.variants.filter(v => v.name === ofVariant) : decl.variants;
  const found = variants.map(v => v.fields.find(f => f.name === field)).filter((f): f is FieldInfo => !!f);
  if (found.length === 0) return null;
  const nullable = found.map(f => isNullable(fieldInfoTy(f)));
  return nullable.every(o => o === nullable[0]) ? found[0]! : null;
}

function fieldStorageTy(ty: Ty, field: string, ofVariant: string | undefined, mod: TModule, depth = 0): Ty | null {
  if (depth > 8 || ty.kind !== "user") return null;
  const base = tyBaseName(ty.name);
  const cls = mod.classes.find(c => c.name === base);
  if (cls) return cls.fields.find(f => f.name === field)?.ty ?? null;
  const decl = declOfDotted(mod.typeDecls, base);
  if (!decl) return null;
  if (decl.typeParams && decl.typeParams.length > 0) {
    if (decl.kind === "alias") return null;
    const ft = fieldInfoTy(declField(decl, field, ofVariant));
    return isNullable(ft) ? ft : null;
  }
  if (decl.kind === "alias" && decl.aliasOfTy) {
    return fieldStorageTy(decl.aliasOfTy, field, ofVariant, mod, depth + 1);
  }
  return fieldInfoTy(declField(decl, field, ofVariant));
}

function indexStorageTy(e: Extract<TExpr, { kind: "index" }>, objTy: Ty, mod: TModule, depth = 0): Ty | null {
  if (depth > 8) return null;
  if (objTy.kind === "user") {
    const decl = declOfDotted(mod.typeDecls, tyBaseName(objTy.name));
    if (decl?.kind === "alias" && decl.aliasOfTy && !(decl.typeParams && decl.typeParams.length > 0)) {
      return indexStorageTy(e, decl.aliasOfTy, mod, depth + 1);
    }
    return null;
  }
  if (objTy.kind === "array") return objTy.elem;
  if (objTy.kind === "tuple") {
    if (e.idx.kind === "num" && Number.isInteger(e.idx.value) && e.idx.value >= 0 && e.idx.value < objTy.elems.length) {
      return objTy.elems[e.idx.value]!;
    }
    return null;
  }
  if (objTy.kind === "map") {
    if (e.narrowedMapKey) return objTy.value;
    return builtinSpec("map.get").ret(objTy, [e.idx], { inSpec: false });
  }
  return null;
}

export function storageTyOf(e: TExpr, types: ReadonlyMap<string, Ty>, mod: TModule): Ty | null {
  if (e.kind === "checkedUnwrap") return e.ty;
  const key = pathKey(e);
  if (key !== null) {
    const bound = types.get(key);
    if (bound) return bound;
  }
  if (e.kind === "index") {
    const objTy = storageTyOf(e.obj, types, mod);
    if (!objTy || objTy.kind === "optional" || objTy.kind === "nullish") return null;
    return indexStorageTy(e, objTy, mod);
  }
  if (e.kind !== "field") return null;
  const objTy = storageTyOf(e.obj, types, mod);
  if (!objTy || objTy.kind === "optional" || objTy.kind === "nullish") return null;
  return fieldStorageTy(objTy, e.field, e.ofVariant, mod);
}

export function extendStorageTypes(types: ReadonlyMap<string, Ty>, names: { name: string; ty: Ty }[]): Map<string, Ty> {
  const next = new Map(types);
  for (const n of names) {
    next.set(n.name, n.ty);
    // A rebound name hides any facts about its old subpaths.
    for (const k of [...next.keys()]) if (k.startsWith(`${n.name}.`)) next.delete(k);
  }
  return next;
}

function extendScope(scope: Scope, names: { name: string; ty: Ty }[]): Scope {
  if (names.length === 0) return scope;
  return { types: extendStorageTypes(scope.types, names) };
}

function enterSomeMatch(scope: Scope, scrutinee: TExpr, binder: string, binderTy: Ty): Scope {
  const types = new Map(scope.types);
  types.set(binder, binderTy);
  const key = pathKey(scrutinee);
  if (key !== null) types.set(key, binderTy);
  return { types };
}

function isDefinitelyUnwrappedStamp(ty: Ty): boolean {
  return !isNullable(ty) && ty.kind !== "unknown" && ty.kind !== "void" && ty.kind !== "null";
}

function synthArrayProjection(storage: Ty | null, flowTy: Ty, mod: TModule): { field: string; variant: string } | null {
  if (!storage || storage.kind !== "user") return null;
  if (flowTy.kind === "unknown" || flowTy.kind === "void" || flowTy.kind === "null") return null;
  if (flowTy.kind === "user" && flowTy.name === storage.name) return null;
  const decl = mod.typeDecls.find(d => d.name === storage.name);
  if (!decl || decl.kind !== "discriminated-union" || decl.discriminant !== "__isArray__" || !decl.variants) return null;
  const variantName = flowTy.kind === "array" ? "ArrayBranch" : "NonArrayBranch";
  const variant = decl.variants.find(v => v.name === variantName);
  const field = variant?.fields[0]?.name;
  return field ? { field, variant: variantName } : null;
}

/** Rewrite an expression whose leaf must keep its union storage type (e.g.,
 *  `Array.isArray(x)`, `typeof x`, or `tagMatch` scrutinee) while still
 *  rewriting any optional/synth-union receiver prefix. */
function rewriteUnionScrutinee(e: TExpr, scope: Scope, mod: TModule): TExpr {
  const storage = storageTyOf(e, scope.types, mod);
  if (e.kind === "var" && storage && synthArrayProjection(storage, e.ty, mod)) {
    return { ...e, ty: storage };
  }
  if (e.kind === "field") {
    const obj = rewriteExpr(e.obj, scope, mod);
    const updated: TExpr = obj === e.obj ? e : { ...e, obj };
    const fStorage = storageTyOf(updated, scope.types, mod);
    if (fStorage && synthArrayProjection(fStorage, updated.ty, mod)) {
      return { ...updated, ty: fStorage };
    }
    return updated;
  }
  return rewriteExpr(e, scope, mod);
}

/** Rewrite an expression that is the direct operand of `===`/`!==`/`==`/`!=`
 *  with `undefined` or `null`: never wrap the operand itself in `checkedUnwrap`
 *  (restore its declared `Option<T>` or `Nullish<T>` storage type so
 *  `transform.ts` emits the right presence check), while still rewriting any
 *  optional/nullish receiver prefix. */
function rewritePresenceOperand(e: TExpr, scope: Scope, mod: TModule): TExpr {
  const storage = storageTyOf(e, scope.types, mod);
  if (e.kind === "var" && isNullable(storage)) {
    return { ...e, ty: storage };
  }
  if (e.kind === "field") {
    const obj = rewriteExpr(e.obj, scope, mod);
    const updated: TExpr = obj === e.obj ? e : { ...e, obj };
    const fStorage = storageTyOf(updated, scope.types, mod);
    if (isNullable(fStorage)) return { ...updated, ty: fStorage };
    return updated;
  }
  if (e.kind === "index") {
    const obj = rewriteExpr(e.obj, scope, mod);
    const idx = rewriteExpr(e.idx, scope, mod);
    const updated: TExpr = obj === e.obj && idx === e.idx ? e : { ...e, obj, idx };
    const iStorage = storageTyOf(updated, scope.types, mod);
    if (isNullable(iStorage)) return { ...updated, ty: iStorage };
    return updated;
  }
  return rewriteExpr(e, scope, mod);
}

function isNullishVar(e: TExpr): boolean {
  return e.kind === "var" && (e.name === "undefined" || e.name === "null");
}

function rewriteExpr(e: TExpr, scope: Scope, mod: TModule): TExpr {
  switch (e.kind) {
    case "var": {
      const storage = storageTyOf(e, scope.types, mod);
      if (isNullable(storage)) {
        if (isDefinitelyUnwrappedStamp(e.ty)) {
          return { kind: "checkedUnwrap", expr: { ...e, ty: storage }, ty: e.ty };
        }
        // Partially narrowed `fromNullish` value still lives in `Nullish<T>` storage.
        if (storage.kind === "nullish" && e.ty.kind === "optional" && e.ty.fromNullish) {
          return { ...e, ty: storage };
        }
      }
      const synthProj = synthArrayProjection(storage, e.ty, mod);
      if (synthProj && storage) {
        return { kind: "field", obj: { ...e, ty: storage }, field: synthProj.field, ty: e.ty, ofVariant: synthProj.variant };
      }
      return e;
    }
    case "num": case "bigint": case "str": case "bool": case "havoc":
      return e;
    case "checkedUnwrap":
      return { ...e, expr: rewriteExpr(e.expr, scope, mod) };
    case "seqDistinct":
      return { ...e, expr: rewriteExpr(e.expr, scope, mod) };
    case "nullishSentinel":
      return { ...e, expr: rewriteExpr(e.expr, scope, mod) };
    case "field": {
      // Rewrite receiver first (so an optional/nullish receiver `box` becomes `checkedUnwrap(box)`).
      const obj = rewriteExpr(e.obj, scope, mod);
      const updated: TExpr = obj === e.obj ? e : { ...e, obj };
      // Check if this field itself is optional/nullish by declaration (or bound in scope) while stamped non-nullable.
      const storage = storageTyOf(updated, scope.types, mod);
      if (isNullable(storage)) {
        if (isDefinitelyUnwrappedStamp(updated.ty)) {
          return { kind: "checkedUnwrap", expr: { ...updated, ty: storage }, ty: updated.ty };
        }
        if (storage.kind === "nullish" && updated.ty.kind === "optional" && updated.ty.fromNullish) {
          return { ...updated, ty: storage };
        }
      }
      const synthProj = synthArrayProjection(storage, updated.ty, mod);
      if (synthProj && storage) {
        return { kind: "field", obj: { ...updated, ty: storage }, field: synthProj.field, ty: updated.ty, ofVariant: synthProj.variant };
      }
      return updated;
    }
    case "index": {
      const obj = rewriteExpr(e.obj, scope, mod);
      const idx = rewriteExpr(e.idx, scope, mod);
      const updated: TExpr = obj === e.obj && idx === e.idx ? e : { ...e, obj, idx };
      const storage = storageTyOf(updated, scope.types, mod);
      if (isNullable(storage)) {
        if (isDefinitelyUnwrappedStamp(updated.ty)) {
          return { kind: "checkedUnwrap", expr: { ...updated, ty: storage }, ty: updated.ty };
        }
        if (storage.kind === "nullish" && updated.ty.kind === "optional" && updated.ty.fromNullish) {
          return { ...updated, ty: storage };
        }
      }
      const synthProj = synthArrayProjection(storage, updated.ty, mod);
      if (synthProj && storage) {
        return { kind: "field", obj: { ...updated, ty: storage }, field: synthProj.field, ty: updated.ty, ofVariant: synthProj.variant };
      }
      return updated;
    }
    case "binop": {
      let left: TExpr;
      let right: TExpr;
      if (["===", "!==", "==", "!="].includes(e.op) && (isNullishVar(e.left) || isNullishVar(e.right))) {
        left = isNullishVar(e.right) ? rewritePresenceOperand(e.left, scope, mod) : rewriteExpr(e.left, scope, mod);
        right = isNullishVar(e.left) ? rewritePresenceOperand(e.right, scope, mod) : rewriteExpr(e.right, scope, mod);
      } else {
        left = rewriteExpr(e.left, scope, mod);
        right = rewriteExpr(e.right, scope, mod);
      }
      let ty = e.ty;
      // Clear stale optional/nullish arithmetic stamp once operands are unwrapped.
      if (ARITH.has(e.op) && isNullable(ty) && !isNullable(left.ty) && !isNullable(right.ty)) {
        ty = left.ty;
      }
      return { ...e, left, right, ty };
    }
    case "unop": {
      const expr = e.op === "typeof"
        ? rewriteUnionScrutinee(e.expr, scope, mod)
        : rewriteExpr(e.expr, scope, mod);
      let ty = e.ty;
      if (e.op === "-" && isNullable(ty) && !isNullable(expr.ty)) ty = expr.ty;
      return { ...e, expr, ty };
    }
    case "call": {
      if (e.fn.kind === "field" && e.fn.field === "isArray" &&
          e.fn.obj.kind === "var" && e.fn.obj.name === "Array" && e.args.length === 1) {
        return { ...e, args: [rewriteUnionScrutinee(e.args[0]!, scope, mod)] };
      }
      const fn = rewriteExpr(e.fn, scope, mod);
      const args = e.args.map(a => rewriteExpr(a, scope, mod));
      if (fn.kind === "var" && args.length === 1 && args[0].kind === "checkedUnwrap") {
        const inner = args[0].expr;
        // Re-wrapping a same-storage checkedUnwrap (`Some(x.value)` for Option<T>,
        // `Nullish.Value(x.value)` for Nullish<T>) is a no-op; emit `x` directly.
        if (fn.name === "Some" && inner.ty.kind === "optional" && !inner.ty.fromNullish) {
          return inner;
        }
        if (fn.name === "NullishValue" && inner.ty.kind === "nullish") {
          return inner;
        }
      }
      if (fn.kind === "var" && args.length === 1 && args[0].kind === "field" &&
          ((fn.name === "ArrayBranch" && args[0].ofVariant === "ArrayBranch") ||
           (fn.name === "NonArrayBranch" && args[0].ofVariant === "NonArrayBranch")) &&
          args[0].obj.ty.kind === "user" && e.ty.kind === "user" &&
          args[0].obj.ty.name === e.ty.name) {
        return args[0].obj;
      }
      return { ...e, fn, args };
    }
    case "record":
      return {
        ...e,
        spread: e.spread ? rewriteExpr(e.spread, scope, mod) : null,
        fields: e.fields.map(f => ({ ...f, value: rewriteExpr(f.value, scope, mod) })),
      };
    case "arrayLiteral":
      return { ...e, elems: e.elems.map(el => rewriteExpr(el, scope, mod)) };
    case "lambda": {
      const inner = extendScope(scope, e.params.map(p => ({ name: p.name, ty: p.ty })));
      return { ...e, body: rewriteStmts(e.body, inner, mod) };
    }
    case "conditional":
      return {
        ...e,
        cond: rewriteExpr(e.cond, scope, mod),
        then: rewriteExpr(e.then, scope, mod),
        else: rewriteExpr(e.else, scope, mod),
      };
    case "optChain":
      return {
        ...e,
        obj: rewriteExpr(e.obj, scope, mod),
        chain: e.chain.map(st =>
          st.kind === "call"
            ? { ...st, args: st.args.map(a => rewriteExpr(a, scope, mod)) }
            : st.kind === "index"
              ? { ...st, idx: rewriteExpr(st.idx, scope, mod) }
              : st,
        ),
      };
    case "nullish":
      return { ...e, left: rewriteExpr(e.left, scope, mod), right: rewriteExpr(e.right, scope, mod) };
    case "someMatch": {
      // Do NOT unwrap the scrutinee itself (it is supposed to remain Option<T>),
      // but DO rewrite subexpressions inside non-var scrutinees (e.g. `box.inner`
      // or `(flag ? x : undefined)`).
      const scrutinee = e.scrutinee.kind === "field"
        ? { ...e.scrutinee, obj: rewriteExpr(e.scrutinee.obj, scope, mod) }
        : e.scrutinee.kind === "index"
          ? { ...e.scrutinee, obj: rewriteExpr(e.scrutinee.obj, scope, mod), idx: rewriteExpr(e.scrutinee.idx, scope, mod) }
          : e.scrutinee.kind === "var"
            ? e.scrutinee
            : rewriteExpr(e.scrutinee, scope, mod);
      const someScope = enterSomeMatch(scope, e.scrutinee, e.binder, e.binderTy);
      return {
        ...e,
        scrutinee,
        someBody: rewriteExpr(e.someBody, someScope, mod),
        noneBody: rewriteExpr(e.noneBody, scope, mod),
      };
    }
    case "tagMatch":
      return {
        ...e,
        scrutinee: rewriteUnionScrutinee(e.scrutinee, scope, mod),
        cases: e.cases.map(c => ({ ...c, body: rewriteExpr(c.body, scope, mod) })),
        fallthrough: e.fallthrough ? rewriteExpr(e.fallthrough, scope, mod) : null,
      };
    case "forall":
    case "exists": {
      const inner = extendScope(scope, [{ name: e.var, ty: e.varTy }]);
      return { ...e, body: rewriteExpr(e.body, inner, mod) };
    }
  }
}

function rewriteStmts(stmts: TStmt[], scope: Scope, mod: TModule): TStmt[] {
  let cur = scope;
  const out: TStmt[] = [];
  for (const s of stmts) {
    switch (s.kind) {
      case "let": {
        const init = rewriteExpr(s.init, cur, mod);
        out.push({ ...s, init });
        cur = extendScope(cur, [{ name: s.name, ty: s.ty }]);
        break;
      }
      case "ghostLet": {
        const init = rewriteExpr(s.init, cur, mod);
        out.push({ ...s, init });
        cur = extendScope(cur, [{ name: s.name, ty: s.ty }]);
        break;
      }
      case "assign":
        out.push({ ...s, value: rewriteExpr(s.value, cur, mod) });
        break;
      case "ghostAssign":
        out.push({ ...s, value: rewriteExpr(s.value, cur, mod) });
        break;
      case "return":
        out.push({ ...s, value: rewriteExpr(s.value, cur, mod) });
        break;
      case "expr":
        out.push({ ...s, expr: rewriteExpr(s.expr, cur, mod) });
        break;
      case "assert":
        out.push({ ...s, expr: rewriteExpr(s.expr, cur, mod) });
        break;
      case "break":
      case "continue":
      case "throw":
        out.push(s);
        break;
      case "if":
        out.push({
          ...s,
          cond: rewriteExpr(s.cond, cur, mod),
          then: rewriteStmts(s.then, cur, mod),
          else: rewriteStmts(s.else, cur, mod),
        });
        break;
      case "while":
        out.push({
          ...s,
          cond: rewriteExpr(s.cond, cur, mod),
          invariants: s.invariants.map(inv => rewriteExpr(inv, cur, mod)),
          decreases: s.decreases ? rewriteExpr(s.decreases, cur, mod) : null,
          doneWith: s.doneWith ? rewriteExpr(s.doneWith, cur, mod) : null,
          body: rewriteStmts(s.body, cur, mod),
        });
        break;
      case "forof": {
        const iterable = rewriteExpr(s.iterable, cur, mod);
        const loopScope = extendScope(cur, [
          ...s.names.map((n, i) => ({ name: n, ty: s.nameTypes[i] ?? ({ kind: "unknown" } as Ty) })),
          { name: s.idx, ty: { kind: "nat" } },
        ]);
        out.push({
          ...s,
          iterable,
          invariants: s.invariants.map(inv => rewriteExpr(inv, loopScope, mod)),
          doneWith: s.doneWith ? rewriteExpr(s.doneWith, loopScope, mod) : null,
          body: rewriteStmts(s.body, loopScope, mod),
        });
        break;
      }
      case "switch":
        out.push({
          ...s,
          expr: rewriteExpr(s.expr, cur, mod),
          cases: s.cases.map(c => ({ ...c, body: rewriteStmts(c.body, cur, mod) })),
          defaultBody: rewriteStmts(s.defaultBody, cur, mod),
        });
        break;
      case "someMatch": {
        const scrutinee = s.scrutinee.kind === "field"
          ? { ...s.scrutinee, obj: rewriteExpr(s.scrutinee.obj, cur, mod) }
          : s.scrutinee.kind === "index"
            ? { ...s.scrutinee, obj: rewriteExpr(s.scrutinee.obj, cur, mod), idx: rewriteExpr(s.scrutinee.idx, cur, mod) }
            : s.scrutinee;
        const someScope = enterSomeMatch(cur, s.scrutinee, s.binder, s.binderTy);
        out.push({
          ...s,
          scrutinee,
          someBody: rewriteStmts(s.someBody, someScope, mod),
          noneBody: rewriteStmts(s.noneBody, cur, mod),
        });
        break;
      }
      case "tagMatch":
        out.push({
          ...s,
          scrutinee: rewriteUnionScrutinee(s.scrutinee, cur, mod),
          cases: s.cases.map(c => ({ ...c, body: rewriteStmts(c.body, cur, mod) })),
          fallthrough: rewriteStmts(s.fallthrough, cur, mod),
        });
        break;
    }
  }
  return out;
}

function rewriteFunction(fn: TFunction, className: string | null, globals: Map<string, Ty>, mod: TModule): TFunction {
  const types = new Map(globals);
  for (const p of fn.params) types.set(p.name, p.ty);
  if (className !== null) types.set("this", { kind: "user", name: className });
  const scope: Scope = { types };
  const postTypes = new Map(types);
  postTypes.set("\\result", fn.returnTy);
  const postScope: Scope = { types: postTypes };

  return {
    ...fn,
    requires: fn.requires.map(r => rewriteExpr(r, scope, mod)),
    decreases: fn.decreases ? rewriteExpr(fn.decreases, scope, mod) : null,
    ensures: fn.ensures.map(e => rewriteExpr(e, postScope, mod)),
    body: rewriteStmts(fn.body, scope, mod),
  };
}

/** Reconcile any narrowed-but-not-someMatch-bound optional reads by inserting
 *  explicit `checkedUnwrap` nodes. */
export function insertCheckedUnwraps(mod: TModule): TModule {
  const globals = new Map<string, Ty>();
  for (const c of mod.constants) globals.set(c.name, c.ty);

  return {
    ...mod,
    constants: mod.constants.map(c => ({
      ...c,
      value: rewriteExpr(c.value, { types: new Map(globals) }, mod),
    })),
    functions: mod.functions.map(fn => rewriteFunction(fn, null, globals, mod)),
    classes: mod.classes.map(cls => ({
      ...cls,
      methods: cls.methods.map(m => rewriteFunction(m, cls.name, globals, mod)),
    })),
  };
}
