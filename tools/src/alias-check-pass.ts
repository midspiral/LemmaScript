/**
 * Intra-procedural live-alias mutation checker (`midspiral/LemmaScript#387`,
 * Milestone 3b / `robertpenner/LemmaScript#50`).
 *
 * Mirrors `NoLiveAliasAtTarget` in `formal/narrowing-model.dfy`:
 *   - Read-only aliases (`const b = a; return a.length + b.length`) are ALLOWED.
 *   - Dead-source moves (`const b = a; b.push(1); return b.length`) are ALLOWED.
 *   - Live-alias mutations (`const b = a; b.push(1); return a.length`) are
 *     REJECTED with a diagnostic naming both bindings.
 *
 * Uses the self-verified alias conflict kernel from `alias-check.ts`.
 */

import type { TExpr, TFunction, TModule, TStmt, Ty } from "./typedir.js";
import type { TypeDeclInfo } from "./types.js";
import { declOfTy } from "./typedecls.js";
import { isMutatingCollectionMethod } from "./place-lowering.js";
import { bindCopyGroup, bindFreshGroup, findLiveAliasConflict } from "./alias-check.js";

export interface LiveAliasConflict {
  fn: string;
  mutatedVar: string;
  liveAlias: string;
  detail: string;
}

type AliasMap = Map<string, number>;

interface AliasState {
  map: AliasMap;
  /** Variables whose *nested* mutable fields/elements share references with
   *  the listed ancestor variables via a shallow copy (`{ ...a, ... }`,
   *  `[...a]`, `new Map(m)`). Top-level mutations on either side are safe in JS;
   *  nested mutations or extracting a nested mutable member alias the shallow parents. */
  shallowParents: Map<string, Set<string>>;
  /** Variables whose elements/fields directly hold references to the listed
   *  mutable-ref variables (`const b = [a]`, `const b = { items: a }`,
   *  `b.push(a)`, `const r = makeR(a)`). Mutating a contained ref `a` (even at
   *  top level) is observed through live `b`, and nested mutations on `b` are
   *  observed through live `a`. */
  containedRefs: Map<string, Set<string>>;
  nextId: number;
}

function cloneAliasState(s: AliasState): AliasState {
  const sp = new Map<string, Set<string>>();
  for (const [k, v] of s.shallowParents.entries()) sp.set(k, new Set(v));
  const cr = new Map<string, Set<string>>();
  for (const [k, v] of s.containedRefs.entries()) cr.set(k, new Set(v));
  return { map: new Map(s.map), shallowParents: sp, containedRefs: cr, nextId: s.nextId };
}

/** True for JS types whose values have mutable reference identity in JS
 *  (arrays, maps, sets, tuples, records, discriminated unions, and optionals
 *  wrapping them). Primitives and string-unions are immutable values. */
export function isMutableRefTy(ty: Ty, typeDecls: TypeDeclInfo[]): boolean {
  switch (ty.kind) {
    case "array":
    case "map":
    case "set":
    case "tuple":
      return true;
    case "optional":
    case "nullish":
      return isMutableRefTy(ty.inner, typeDecls);
    case "user": {
      const decl = declOfTy(typeDecls, ty);
      if (!decl) return false;
      if (decl.kind === "string-union" || decl.kind === "opaque") return false;
      if (decl.kind === "alias") return decl.aliasOfTy ? isMutableRefTy(decl.aliasOfTy, typeDecls) : false;
      return true; // record or discriminated-union
    }
    default:
      return false;
  }
}

/** True if values of `ty` contain nested mutable references (so a shallow copy
 *  such as `[...a]`, `new Map(m)`, or `{ ...obj }` still shares inner mutable
 *  objects with the source). */
function hasNestedMutableRef(ty: Ty, typeDecls: TypeDeclInfo[], seen = new Set<string>()): boolean {
  switch (ty.kind) {
    case "array":
    case "set":
      return isMutableRefTy(ty.elem, typeDecls);
    case "map":
      return isMutableRefTy(ty.value, typeDecls);
    case "tuple":
      return ty.elems.some(e => isMutableRefTy(e, typeDecls));
    case "optional":
    case "nullish":
      return hasNestedMutableRef(ty.inner, typeDecls, seen);
    case "user": {
      const decl = declOfTy(typeDecls, ty);
      if (!decl || seen.has(decl.name)) return false;
      seen.add(decl.name);
      if (decl.kind === "record" && decl.fields) {
        return decl.fields.some(f => f.type ? isMutableRefTy(f.type, typeDecls) : false);
      }
      if (decl.kind === "discriminated-union" && decl.variants) {
        return decl.variants.some(v => v.fields.some(f => f.type ? isMutableRefTy(f.type, typeDecls) : false));
      }
      if (decl.kind === "alias" && decl.aliasOfTy) {
        return hasNestedMutableRef(decl.aliasOfTy, typeDecls, seen);
      }
      return false;
    }
    default:
      return false;
  }
}

/** Coarse runtime reference-object category for parameter-aliasing overlap checks. */
type RefCategory = "array" | "map" | "set" | "object" | "any";

function directRefCategories(ty: Ty, typeDecls: TypeDeclInfo[], seen = new Set<string>()): Set<RefCategory> {
  const out = new Set<RefCategory>();
  switch (ty.kind) {
    case "array":
    case "tuple":
      out.add("array");
      break;
    case "map":
      out.add("map");
      break;
    case "set":
      out.add("set");
      break;
    case "optional":
    case "nullish":
      for (const c of directRefCategories(ty.inner, typeDecls, seen)) out.add(c);
      break;
    case "unknown":
      out.add("any");
      break;
    case "user": {
      const decl = declOfTy(typeDecls, ty);
      if (!decl || seen.has(decl.name)) break;
      seen.add(decl.name);
      if (decl.kind === "alias" && decl.aliasOfTy) {
        for (const c of directRefCategories(decl.aliasOfTy, typeDecls, seen)) out.add(c);
      } else if (decl.kind === "record" || decl.kind === "discriminated-union") {
        out.add("object");
      }
      break;
    }
    default:
      break;
  }
  return out;
}

function nestedRefCategories(ty: Ty, typeDecls: TypeDeclInfo[], seen = new Set<string>()): Set<RefCategory> {
  const out = new Set<RefCategory>();
  const addWithNested = (child: Ty) => {
    for (const c of directRefCategories(child, typeDecls)) out.add(c);
    for (const c of nestedRefCategories(child, typeDecls, seen)) out.add(c);
  };
  switch (ty.kind) {
    case "array":
    case "set":
      addWithNested(ty.elem);
      break;
    case "map":
      addWithNested(ty.key);
      addWithNested(ty.value);
      break;
    case "tuple":
      for (const el of ty.elems) addWithNested(el);
      break;
    case "optional":
    case "nullish":
      for (const c of nestedRefCategories(ty.inner, typeDecls, seen)) out.add(c);
      break;
    case "user": {
      const decl = declOfTy(typeDecls, ty);
      if (!decl || seen.has(decl.name)) break;
      seen.add(decl.name);
      if (decl.kind === "record" && decl.fields) {
        for (const f of decl.fields) if (f.type) addWithNested(f.type);
      } else if (decl.kind === "discriminated-union" && decl.variants) {
        for (const v of decl.variants) for (const f of v.fields) if (f.type) addWithNested(f.type);
      } else if (decl.kind === "alias" && decl.aliasOfTy) {
        for (const c of nestedRefCategories(decl.aliasOfTy, typeDecls, seen)) out.add(c);
      }
      break;
    }
    default:
      break;
  }
  return out;
}

function categoriesOverlap(a: ReadonlySet<RefCategory>, b: ReadonlySet<RefCategory>): boolean {
  if (a.size === 0 || b.size === 0) return false;
  if (a.has("any") || b.has("any")) return true;
  for (const c of a) if (b.has(c)) return true;
  return false;
}

/** True when a value of `a` and a value of `b` can be the exact same JS heap object. */
function canBeSameRefObject(a: Ty, b: Ty, typeDecls: TypeDeclInfo[]): boolean {
  return categoriesOverlap(directRefCategories(a, typeDecls), directRefCategories(b, typeDecls));
}

/** True when a container of type `outer` can hold a reference of type `inner` inside its fields/elements. */
function canContainRefObject(outer: Ty, inner: Ty, typeDecls: TypeDeclInfo[]): boolean {
  return categoriesOverlap(nestedRefCategories(outer, typeDecls), directRefCategories(inner, typeDecls));
}

/** Root variable of a pure access path `x`, `x.a`, `x.a.b` (or null). */
function accessPathRoot(e: TExpr): string | null {
  if (e.kind === "var") return e.name;
  if (e.kind === "field") return accessPathRoot(e.obj);
  if (e.kind === "checkedUnwrap") return accessPathRoot(e.expr);
  return null;
}

interface AliasSourceInfo {
  /** Direct same-object alias roots (e.g. `const b = a`, `const b = flag ? a : c`). */
  direct: string[];
  /** Shallow-copy parent roots whose nested mutable members are shared
   *  (e.g. `const b = { ...a, count: 2 }`, `const b = [...matrix]`, `const m2 = new Map(m)`). */
  shallow: string[];
  /** Mutable-ref roots directly stored inside this newly constructed container
   *  (e.g. `const b = [a]`, `const b = { items: a }`, `const r = makeR(a)`). */
  contained: string[];
  /** True when reading a nested mutable member from a base expression (e.g. `b[0]`, `b.items`, `m2.get(k)`),
   *  which promotes `b`'s `shallowParents`/`containedRefs` into the result's direct aliases! */
  derefBases: string[];
}

function mergeSourceInfo(parts: AliasSourceInfo[]): AliasSourceInfo {
  const direct = new Set<string>();
  const shallow = new Set<string>();
  const contained = new Set<string>();
  const derefBases = new Set<string>();
  for (const p of parts) {
    for (const v of p.direct) direct.add(v);
    for (const v of p.shallow) shallow.add(v);
    for (const v of p.contained) contained.add(v);
    for (const v of p.derefBases) derefBases.add(v);
  }
  return { direct: [...direct], shallow: [...shallow], contained: [...contained], derefBases: [...derefBases] };
}

const FRESH_COLLECTION_METHODS = new Set([
  "slice", "concat", "filter", "map", "flat", "with", "split",
]);

/** Collect all direct, shallow-copy, and contained alias sources of `e` (handling
 *  conditionals, `??`, `?.`, `||`/`&&`, `record`, `arrayLiteral`, `m.get`,
 *  `m.values()`, `m.entries()`, user calls, and `freshClone` shallow clones). */
function aliasSourceInfo(e: TExpr, typeDecls: TypeDeclInfo[], allowNonMutableWrap = false): AliasSourceInfo {
  const empty: AliasSourceInfo = { direct: [], shallow: [], contained: [], derefBases: [] };
  if (!allowNonMutableWrap && !isMutableRefTy(e.ty, typeDecls)) return empty;

  const isClone = "freshClone" in e && !!e.freshClone;
  if (isClone) {
    // Explicit JS shallow clone (`[...a]`, `new Map(m)`, `new Set(s)`, `{ ...a }`):
    // Top-level object is fresh (no direct alias!), but if the cloned container
    // holds nested mutable references, record its underlying roots as `shallow`.
    if (!hasNestedMutableRef(e.ty, typeDecls)) return empty;
    const inner = aliasSourceInfo({ ...e, freshClone: undefined } as TExpr, typeDecls, true);
    return {
      direct: [],
      shallow: [...new Set([...inner.direct, ...inner.shallow, ...inner.derefBases])],
      contained: [...inner.contained],
      derefBases: [],
    };
  }

  switch (e.kind) {
    case "var":
      return e.name === "undefined" || e.name === "null"
        ? empty
        : { direct: [e.name], shallow: [], contained: [], derefBases: [] };
    case "field": {
      const base = aliasSourceInfo(e.obj, typeDecls, true);
      const root = accessPathRoot(e.obj);
      const derefs = root ? [root, ...base.derefBases] : base.derefBases;
      return {
        direct: [],
        shallow: [...base.shallow],
        contained: [...base.contained],
        derefBases: [...new Set([...derefs, ...base.direct])],
      };
    }
    case "index": {
      const base = aliasSourceInfo(e.obj, typeDecls, true);
      const root = accessPathRoot(e.obj);
      const derefs = root ? [root, ...base.derefBases] : base.derefBases;
      return {
        direct: [],
        shallow: [...base.shallow],
        contained: [...base.contained],
        derefBases: [...new Set([...derefs, ...base.direct])],
      };
    }
    case "call": {
      if (e.fn.kind === "var" && e.args.length === 1 && (
        e.fn.name === "Some" ||
        e.fn.name === "NullishValue" ||
        e.fn.name === "__optNullToNullish" ||
        e.fn.name === "__optUndefToNullish" ||
        e.fn.name === "__nullishToOption" ||
        e.fn.name === "ArrayBranch" ||
        e.fn.name === "NonArrayBranch"
      )) {
        return aliasSourceInfo(e.args[0], typeDecls, true);
      }
      if (e.fn.kind === "field") {
        const m = e.fn.field;
        const objTy = e.fn.obj.ty.kind;
        if (
          (objTy === "map" && (m === "get" || m === "values" || m === "entries")) ||
          ((objTy === "set" || objTy === "array") && (m === "values" || m === "entries"))
        ) {
          const base = aliasSourceInfo(e.fn.obj, typeDecls, true);
          const root = accessPathRoot(e.fn.obj);
          const derefs = root ? [root, ...base.derefBases] : base.derefBases;
          return {
            direct: [],
            shallow: [...base.shallow],
            contained: [...base.contained],
            derefBases: [...new Set([...derefs, ...base.direct])],
          };
        }
        // Builtin collection methods that allocate a fresh outer collection
        // (e.g. `arr.slice()`, `arr.filter(...)`, `arr.with(...)`, `Object.values(obj)`):
        // no direct alias of receiver; if nested mutable refs exist, shallow-copy them.
        if (FRESH_COLLECTION_METHODS.has(m)) {
          if (!hasNestedMutableRef(e.ty, typeDecls)) return empty;
          const base = aliasSourceInfo(e.fn.obj, typeDecls, true);
          const shallow = new Set<string>([...base.direct, ...base.shallow, ...base.derefBases]);
          const contained = new Set<string>(base.contained);
          if (m === "with" && e.args.length >= 2 && isMutableRefTy(e.args[1]!.ty, typeDecls)) {
            const vi = aliasSourceInfo(e.args[1]!, typeDecls, true);
            for (const v of [...vi.direct, ...vi.shallow, ...vi.contained, ...vi.derefBases]) contained.add(v);
          }
          return { direct: [], shallow: [...shallow], contained: [...contained], derefBases: [] };
        }
        if (e.fn.obj.kind === "var" && e.fn.obj.name === "Object" &&
            (m === "keys" || m === "values" || m === "entries" || m === "fromEntries")) {
          if (!hasNestedMutableRef(e.ty, typeDecls) || e.args.length === 0) return empty;
          const arg = aliasSourceInfo(e.args[0]!, typeDecls, true);
          return {
            direct: [],
            shallow: [...new Set([...arg.direct, ...arg.shallow, ...arg.derefBases])],
            contained: [...arg.contained],
            derefBases: [],
          };
        }
      }
      // User / extern function call returning a mutable-ref value: conservatively
      // assume the return value may alias any type-compatible mutable-ref argument
      // directly or hold any mutable-ref argument inside a returned container
      // (e.g. `const r = makeR(a); a.push(1); return r.a.length` — #461).
      if (isMutableRefTy(e.ty, typeDecls)) {
        const direct = new Set<string>();
        const contained = new Set<string>();
        for (const arg of e.args) {
          if (!isMutableRefTy(arg.ty, typeDecls)) continue;
          const ai = aliasSourceInfo(arg, typeDecls, true);
          if (canBeSameRefObject(e.ty, arg.ty, typeDecls)) {
            for (const v of ai.direct) direct.add(v);
          }
          if (canContainRefObject(e.ty, arg.ty, typeDecls)) {
            for (const v of [...ai.direct, ...ai.shallow, ...ai.contained, ...ai.derefBases]) contained.add(v);
          }
        }
        return { direct: [...direct], shallow: [], contained: [...contained], derefBases: [] };
      }
      return empty;
    }
    case "conditional":
      return mergeSourceInfo([
        aliasSourceInfo(e.then, typeDecls),
        aliasSourceInfo(e.else, typeDecls),
      ]);
    case "nullish":
      return mergeSourceInfo([
        aliasSourceInfo(e.left, typeDecls),
        aliasSourceInfo(e.right, typeDecls),
      ]);
    case "optChain": {
      const base = aliasSourceInfo(e.obj, typeDecls, true);
      const root = accessPathRoot(e.obj);
      const derefs = root ? [root, ...base.derefBases] : base.derefBases;
      return {
        direct: [],
        shallow: [...base.shallow],
        contained: [...base.contained],
        derefBases: [...new Set([...derefs, ...base.direct])],
      };
    }
    case "binop":
      if (e.op === "||" || e.op === "&&") {
        return mergeSourceInfo([
          aliasSourceInfo(e.left, typeDecls),
          aliasSourceInfo(e.right, typeDecls),
        ]);
      }
      if (e.op === "arrayConcat") {
        if (!hasNestedMutableRef(e.ty, typeDecls)) return empty;
        const merged = mergeSourceInfo([
          aliasSourceInfo(e.left, typeDecls, true),
          aliasSourceInfo(e.right, typeDecls, true),
        ]);
        return {
          direct: [],
          shallow: [...new Set([...merged.direct, ...merged.shallow, ...merged.derefBases])],
          contained: [...merged.contained],
          derefBases: [],
        };
      }
      return empty;
    case "record": {
      // A record literal / spread `{ ...a, count: 2 }` or `{ items: a }` allocates a
      // fresh outer object, so it has no `direct` alias:
      // - spread `{ ...a }` shares nested refs of `a` (`shallow`)
      // - explicit mutable-ref field `{ items: a }` directly *contains* `a` (`contained`),
      //   so even a top-level mutation of `a` (`a.push(1)`) is seen through the record (#467).
      const shallow = new Set<string>();
      const contained = new Set<string>();
      if (e.spread && hasNestedMutableRef(e.ty, typeDecls)) {
        const sp = aliasSourceInfo(e.spread, typeDecls, true);
        for (const v of [...sp.direct, ...sp.shallow, ...sp.derefBases]) shallow.add(v);
        for (const v of sp.contained) contained.add(v);
      }
      for (const f of e.fields) {
        if (isMutableRefTy(f.value.ty, typeDecls)) {
          const fi = aliasSourceInfo(f.value, typeDecls, true);
          for (const v of [...fi.direct, ...fi.shallow, ...fi.contained, ...fi.derefBases]) contained.add(v);
        }
      }
      return { direct: [], shallow: [...shallow], contained: [...contained], derefBases: [] };
    }
    case "arrayLiteral": {
      // `[a, b]` allocates a fresh outer array whose elements directly *contain*
      // each mutable-ref element (`contained`), so mutating `a` (`a.push(1)`)
      // is observed through `b[0]` (#467).
      const contained = new Set<string>();
      for (const el of e.elems) {
        if (isMutableRefTy(el.ty, typeDecls)) {
          const ei = aliasSourceInfo(el, typeDecls, true);
          for (const v of [...ei.direct, ...ei.shallow, ...ei.contained, ...ei.derefBases]) contained.add(v);
        }
      }
      return { direct: [], shallow: [], contained: [...contained], derefBases: [] };
    }
    case "someMatch":
      return mergeSourceInfo([
        aliasSourceInfo(e.someBody, typeDecls),
        aliasSourceInfo(e.noneBody, typeDecls),
      ]);
    case "checkedUnwrap": case "seqDistinct":
      return aliasSourceInfo(e.expr, typeDecls, true);
    default:
      return empty;
  }
}

// ── Free variable collection ────────────────────────────────

function collectFreeVarsExpr(e: TExpr, out: Set<string>): void {
  switch (e.kind) {
    case "var":
      if (e.name !== "undefined" && e.name !== "null" && e.name !== "\\result") out.add(e.name);
      return;
    case "num": case "bigint": case "str": case "bool": case "havoc":
      return;
    case "binop":
      collectFreeVarsExpr(e.left, out);
      collectFreeVarsExpr(e.right, out);
      return;
    case "unop":
      collectFreeVarsExpr(e.expr, out);
      return;
    case "checkedUnwrap": case "seqDistinct":
      collectFreeVarsExpr(e.expr, out);
      return;
    case "call":
      collectFreeVarsExpr(e.fn, out);
      for (const a of e.args) collectFreeVarsExpr(a, out);
      return;
    case "index":
      collectFreeVarsExpr(e.obj, out);
      collectFreeVarsExpr(e.idx, out);
      return;
    case "field":
      collectFreeVarsExpr(e.obj, out);
      return;
    case "record":
      if (e.spread) collectFreeVarsExpr(e.spread, out);
      for (const f of e.fields) collectFreeVarsExpr(f.value, out);
      return;
    case "arrayLiteral":
      for (const el of e.elems) collectFreeVarsExpr(el, out);
      return;
    case "lambda": {
      const inner = liveBeforeStmts(e.body, new Set(), new Set(), new Set(), new Set());
      for (const p of e.params) inner.delete(p.name);
      for (const v of inner) out.add(v);
      return;
    }
    case "conditional":
      collectFreeVarsExpr(e.cond, out);
      collectFreeVarsExpr(e.then, out);
      collectFreeVarsExpr(e.else, out);
      return;
    case "optChain":
      collectFreeVarsExpr(e.obj, out);
      for (const step of e.chain) {
        if (step.kind === "call") for (const a of step.args) collectFreeVarsExpr(a, out);
        else if (step.kind === "index") collectFreeVarsExpr(step.idx, out);
      }
      return;
    case "nullish":
      collectFreeVarsExpr(e.left, out);
      collectFreeVarsExpr(e.right, out);
      return;
    case "someMatch":
      collectFreeVarsExpr(e.scrutinee, out);
      {
        const sb = new Set<string>();
        collectFreeVarsExpr(e.someBody, sb);
        sb.delete(e.binder);
        for (const v of sb) out.add(v);
      }
      collectFreeVarsExpr(e.noneBody, out);
      return;
    case "tagMatch":
      collectFreeVarsExpr(e.scrutinee, out);
      for (const c of e.cases) collectFreeVarsExpr(c.body, out);
      if (e.fallthrough) collectFreeVarsExpr(e.fallthrough, out);
      return;
    case "forall":
    case "exists": {
      const inner = new Set<string>();
      collectFreeVarsExpr(e.body, inner);
      inner.delete(e.var);
      for (const v of inner) out.add(v);
      return;
    }
  }
}

function freeVarsExpr(e: TExpr): Set<string> {
  const s = new Set<string>();
  collectFreeVarsExpr(e, s);
  return s;
}

function unionSets(...sets: ReadonlySet<string>[]): Set<string> {
  const out = new Set<string>();
  for (const s of sets) for (const v of s) out.add(v);
  return out;
}

function setsEqual(a: ReadonlySet<string>, b: ReadonlySet<string>): boolean {
  if (a.size !== b.size) return false;
  for (const v of a) if (!b.has(v)) return false;
  return true;
}

// ── In-place mutation target detection ──────────────────────

interface MutationInfo {
  root: string;
  /** True when the mutation modifies a *nested* member of `root` (e.g.
   *  `b.items.push(99)`, `m.get(k)?.push(99)`, `b.a.x = 1`) rather than the
   *  top-level container `root` itself (`b.count = 5`, `m.set(k, v)`, `a.push(1)`). */
  nested: boolean;
}

/** If statement `s` mutates a storage variable in place (rather than merely
 *  rebinding a local variable to a fresh object), return `{ root, nested }`. */
function mutationInfoOfStmt(s: TStmt): MutationInfo | null {
  if (s.kind === "expr") {
    const e = s.expr;
    if (e.kind === "call" && e.fn.kind === "field" && (
      isMutatingCollectionMethod(e.fn.obj.ty, e.fn.field) ||
      ((e.fn.field === "pop" || e.fn.field === "shift") && e.fn.obj.ty.kind === "array") ||
      (e.fn.obj.ty.kind === "unknown" && ["push", "unshift", "sort", "pop", "shift", "set", "add", "delete"].includes(e.fn.field))
    )) {
      const root = accessPathRoot(e.fn.obj);
      if (!root) return null;
      return { root, nested: e.fn.obj.kind === "field" };
    }
    // Optional chaining mutation before narrow: `m.get(k)?.push(v)` or `b?.items?.push(v)` or `arr?.push(v)`
    if (e.kind === "optChain" && e.chain.length >= 2) {
      const last = e.chain[e.chain.length - 1]!;
      const prev = e.chain[e.chain.length - 2]!;
      if (last.kind === "call" && prev.kind === "field") {
        const method = prev.name;
        if (["push", "unshift", "sort", "set", "add", "delete"].includes(method)) {
          if (e.obj.kind === "call" && e.obj.fn.kind === "field" && e.obj.fn.field === "get") {
            const root = accessPathRoot(e.obj.fn.obj);
            return root ? { root, nested: true } : null;
          }
          const root = accessPathRoot(e.obj);
          const nested = e.obj.kind === "field" || e.chain.length > 2;
          return root ? { root, nested } : null;
        }
      }
    }
    // Post-narrow `m.get(k)?.push(v)` lowered to expression `someMatch`
    if (e.kind === "someMatch" &&
        e.scrutinee.kind === "call" && e.scrutinee.fn.kind === "field" &&
        e.scrutinee.fn.field === "get" && e.scrutinee.fn.obj.ty.kind === "map" &&
        e.someBody.kind === "call" && e.someBody.fn.kind === "field" &&
        ["push", "unshift", "sort", "set", "add", "delete"].includes(e.someBody.fn.field)) {
      const root = accessPathRoot(e.scrutinee.fn.obj);
      return root ? { root, nested: true } : null;
    }
    return null;
  }
  if (s.kind === "let" && s.init.kind === "call" && s.init.fn.kind === "field" &&
      (s.init.fn.field === "pop" || s.init.fn.field === "shift") && s.init.fn.obj.ty.kind === "array") {
    const root = accessPathRoot(s.init.fn.obj);
    return root ? { root, nested: s.init.fn.obj.kind === "field" } : null;
  }
  if (s.kind === "assign") {
    if (s.value.kind === "call" && s.value.fn.kind === "field" &&
        (s.value.fn.field === "pop" || s.value.fn.field === "shift") && s.value.fn.obj.ty.kind === "array") {
      const root = accessPathRoot(s.value.fn.obj);
      return root ? { root, nested: s.value.fn.obj.kind === "field" } : null;
    }
    // Dotted field assignment (`b.count = ...` -> top-level field of `b`; `b.a.x = ...` -> nested).
    if (s.target.includes(".")) {
      const parts = s.target.split(".");
      const root = parts[0]!;
      return { root, nested: parts.length > 2 };
    }
    // Array index assignment (`arr[i] = v` desugared to `arr = arr.with(i, v)`): mutates `arr` in place.
    if (s.value.kind === "call" && s.value.fn.kind === "field" && s.value.fn.field === "with" &&
        s.value.fn.obj.kind === "var" && s.value.fn.obj.name === s.target) {
      return { root: s.target, nested: false };
    }
    return null;
  }
  return null;
}

// ── Backward liveness analysis (with explicit break/continue targets) ──

function liveBeforeStmt(
  s: TStmt,
  liveAfter: ReadonlySet<string>,
  ensuresVars: ReadonlySet<string>,
  breakLive: ReadonlySet<string>,
  continueLive: ReadonlySet<string>,
): Set<string> {
  switch (s.kind) {
    case "return":
      return unionSets(freeVarsExpr(s.value), ensuresVars);
    case "throw":
      return new Set();
    case "break":
      return new Set(breakLive);
    case "continue":
      return new Set(continueLive);
    case "let": {
      const next = new Set(liveAfter);
      next.delete(s.name);
      return unionSets(next, freeVarsExpr(s.init));
    }
    case "ghostLet": {
      const next = new Set(liveAfter);
      next.delete(s.name);
      return unionSets(next, freeVarsExpr(s.init));
    }
    case "assign": {
      const mut = mutationInfoOfStmt(s);
      const next = new Set(liveAfter);
      if (mut) {
        next.add(mut.root);
      } else if (!s.target.includes(".")) {
        next.delete(s.target);
      }
      return unionSets(next, freeVarsExpr(s.value));
    }
    case "ghostAssign": {
      const next = new Set(liveAfter);
      next.delete(s.target);
      return unionSets(next, freeVarsExpr(s.value));
    }
    case "expr":
      return unionSets(liveAfter, freeVarsExpr(s.expr));
    case "assert":
      return unionSets(liveAfter, freeVarsExpr(s.expr));
    case "if":
      return unionSets(
        freeVarsExpr(s.cond),
        liveBeforeStmts(s.then, liveAfter, ensuresVars, breakLive, continueLive),
        liveBeforeStmts(s.else, liveAfter, ensuresVars, breakLive, continueLive),
      );
    case "someMatch": {
      const someLive = liveBeforeStmts(s.someBody, liveAfter, ensuresVars, breakLive, continueLive);
      someLive.delete(s.binder);
      return unionSets(
        freeVarsExpr(s.scrutinee),
        someLive,
        liveBeforeStmts(s.noneBody, liveAfter, ensuresVars, breakLive, continueLive),
      );
    }
    case "tagMatch": {
      const parts: Set<string>[] = [
        freeVarsExpr(s.scrutinee),
        liveBeforeStmts(s.fallthrough, liveAfter, ensuresVars, breakLive, continueLive),
      ];
      for (const c of s.cases) parts.push(liveBeforeStmts(c.body, liveAfter, ensuresVars, breakLive, continueLive));
      return unionSets(...parts);
    }
    case "switch": {
      const parts: Set<string>[] = [
        freeVarsExpr(s.expr),
        liveBeforeStmts(s.defaultBody, liveAfter, ensuresVars, liveAfter, continueLive),
      ];
      for (const c of s.cases) parts.push(liveBeforeStmts(c.body, liveAfter, ensuresVars, liveAfter, continueLive));
      return unionSets(...parts);
    }
    case "while": {
      const headVars = unionSets(
        freeVarsExpr(s.cond),
        ...s.invariants.map(freeVarsExpr),
        ...(s.decreases ? [freeVarsExpr(s.decreases)] : []),
        ...(s.doneWith ? [freeVarsExpr(s.doneWith)] : []),
      );
      let loopLive = unionSets(liveAfter, headVars);
      for (let iter = 0; iter < 32; iter++) {
        const next = unionSets(loopLive, liveBeforeStmts(s.body, loopLive, ensuresVars, liveAfter, loopLive));
        if (setsEqual(next, loopLive)) break;
        loopLive = next;
      }
      return loopLive;
    }
    case "forof": {
      const headVars = unionSets(
        freeVarsExpr(s.iterable),
        ...s.invariants.map(freeVarsExpr),
        ...(s.doneWith ? [freeVarsExpr(s.doneWith)] : []),
      );
      let loopLive = unionSets(liveAfter, headVars);
      for (let iter = 0; iter < 32; iter++) {
        const bodyLive = liveBeforeStmts(s.body, loopLive, ensuresVars, liveAfter, loopLive);
        for (const n of s.names) bodyLive.delete(n);
        bodyLive.delete(s.idx);
        const next = unionSets(loopLive, bodyLive);
        if (setsEqual(next, loopLive)) break;
        loopLive = next;
      }
      return loopLive;
    }
  }
}

function liveBeforeStmts(
  stmts: readonly TStmt[],
  liveAfter: ReadonlySet<string>,
  ensuresVars: ReadonlySet<string>,
  breakLive: ReadonlySet<string>,
  continueLive: ReadonlySet<string>,
): Set<string> {
  let cur = new Set(liveAfter);
  for (let i = stmts.length - 1; i >= 0; i--) {
    cur = liveBeforeStmt(stmts[i]!, cur, ensuresVars, breakLive, continueLive);
  }
  return cur;
}

/** Precompute `liveAfter[i]` for every statement `stmts[i]`. */
function computeStmtLiveAfter(
  stmts: readonly TStmt[],
  liveAfterBlock: ReadonlySet<string>,
  ensuresVars: ReadonlySet<string>,
  breakLive: ReadonlySet<string>,
  continueLive: ReadonlySet<string>,
): Set<string>[] {
  const result: Set<string>[] = new Array(stmts.length);
  let cur = new Set(liveAfterBlock);
  for (let i = stmts.length - 1; i >= 0; i--) {
    result[i] = cur;
    cur = liveBeforeStmt(stmts[i]!, cur, ensuresVars, breakLive, continueLive);
  }
  return result;
}

// ── Conservative alias-map + shallowParents join ────────────

function uniteGroups(map: AliasMap, vars: string[]): AliasMap {
  const present = vars.filter(v => map.has(v));
  if (present.length < 2) return map;
  const targetGroup = map.get(present[0]!)!;
  const groupsToMerge = new Set(present.map(v => map.get(v)!));
  const next = new Map(map);
  for (const [k, g] of next.entries()) {
    if (groupsToMerge.has(g)) next.set(k, targetGroup);
  }
  return next;
}

function joinAliasStates(states: AliasState[]): AliasState {
  if (states.length === 0) return { map: new Map(), shallowParents: new Map(), containedRefs: new Map(), nextId: 0 };
  if (states.length === 1) return cloneAliasState(states[0]!);

  const allVars = new Set<string>();
  let nextId = 0;
  for (const st of states) {
    if (st.nextId > nextId) nextId = st.nextId;
    for (const k of st.map.keys()) allVars.add(k);
  }

  const parent = new Map<string, string>();
  for (const v of allVars) parent.set(v, v);
  const find = (x: string): string => {
    let r = x;
    while (parent.get(r)! !== r) r = parent.get(r)!;
    let cur = x;
    while (cur !== r) {
      const p = parent.get(cur)!;
      parent.set(cur, r);
      cur = p;
    }
    return r;
  };
  const unite = (a: string, b: string): void => {
    const ra = find(a);
    const rb = find(b);
    if (ra !== rb) parent.set(ra, rb);
  };

  for (const st of states) {
    const byGroup = new Map<number, string>();
    for (const [v, g] of st.map.entries()) {
      const rep = byGroup.get(g);
      if (rep !== undefined) unite(rep, v);
      else byGroup.set(g, v);
    }
  }

  const rootToId = new Map<string, number>();
  const joined: AliasMap = new Map();
  for (const v of allVars) {
    const r = find(v);
    let id = rootToId.get(r);
    if (id === undefined) {
      id = nextId++;
      rootToId.set(r, id);
    }
    joined.set(v, id);
  }

  const shallowParents = new Map<string, Set<string>>();
  const containedRefs = new Map<string, Set<string>>();
  for (const st of states) {
    for (const [k, ps] of st.shallowParents.entries()) {
      let dst = shallowParents.get(k);
      if (!dst) {
        dst = new Set();
        shallowParents.set(k, dst);
      }
      for (const p of ps) dst.add(p);
    }
    for (const [k, cs] of st.containedRefs.entries()) {
      let dst = containedRefs.get(k);
      if (!dst) {
        dst = new Set();
        containedRefs.set(k, dst);
      }
      for (const c of cs) dst.add(c);
    }
  }

  return { map: joined, shallowParents, containedRefs, nextId };
}

function aliasStatesEqual(a: AliasState, b: AliasState): boolean {
  if (a.map.size !== b.map.size) return false;
  for (const [k1, g1] of a.map.entries()) {
    if (!b.map.has(k1)) return false;
    const b1 = b.map.get(k1)!;
    for (const [k2, g2] of a.map.entries()) {
      if ((g1 === g2) !== (b1 === b.map.get(k2)!)) return false;
    }
  }
  if (a.shallowParents.size !== b.shallowParents.size) return false;
  for (const [k, s1] of a.shallowParents.entries()) {
    const s2 = b.shallowParents.get(k);
    if (!s2 || !setsEqual(s1, s2)) return false;
  }
  if (a.containedRefs.size !== b.containedRefs.size) return false;
  for (const [k, c1] of a.containedRefs.entries()) {
    const c2 = b.containedRefs.get(k);
    if (!c2 || !setsEqual(c1, c2)) return false;
  }
  return true;
}

/** Remove `dst` from every other variable's `shallowParents` / `containedRefs`
 *  when `dst` is rebound to a new value (transferring any remaining direct-group
 *  partners so aliases to the *old* object stay tracked). */
function detachReboundVar(state: AliasState, dst: string): void {
  const oldGroup = state.map.get(dst);
  const oldPartners: string[] = [];
  if (oldGroup !== undefined) {
    for (const [k, g] of state.map.entries()) {
      if (k !== dst && g === oldGroup) oldPartners.push(k);
    }
  }
  for (const map of [state.shallowParents, state.containedRefs]) {
    for (const [owner, refs] of map.entries()) {
      if (!refs.has(dst)) continue;
      refs.delete(dst);
      for (const p of oldPartners) {
        if (p !== owner) refs.add(p);
      }
      if (refs.size === 0) map.delete(owner);
    }
  }
}

/** Apply binding `dst = initExpr` to `state`, updating direct alias groups,
 *  `shallowParents`, and `containedRefs`. Dereferencing a container (`const row = b[0]`,
 *  `const sub = b.items`) records `dst` as contained inside `b` (and `b`'s shallow
 *  parents) AND links `dst` to any previously recorded `containedRefs` of `b`,
 *  without falsely uniting `b` with its own shallow parents. */
function bindAliasFromExpr(
  state: AliasState,
  dst: string,
  srcInfo: AliasSourceInfo,
): AliasState {
  const next = cloneAliasState(state);
  detachReboundVar(next, dst);
  // Start `dst` in a fresh group first (clears prior direct alias on reassignment).
  next.map = bindFreshGroup(next.map, dst, next.nextId);
  next.nextId += 1;
  next.shallowParents.delete(dst);
  next.containedRefs.delete(dst);

  // Collect direct alias partners: explicit `direct` roots PLUS any variables already
  // recorded as `containedRefs` of a dereferenced base (e.g. `const b = [a]; const x = b[0]`
  // -> `x` directly aliases `a`).
  const directPartners = new Set<string>();
  for (const d of srcInfo.direct) {
    if (d !== dst && next.map.has(d)) directPartners.add(d);
  }
  for (const base of srcInfo.derefBases) {
    const cr = state.containedRefs.get(base);
    if (cr) {
      for (const p of cr) {
        if (p !== dst && next.map.has(p)) directPartners.add(p);
      }
    }
  }

  if (directPartners.size > 0) {
    const first = [...directPartners][0]!;
    next.map = bindCopyGroup(next.map, dst, first, next.nextId);
    next.nextId += 1;
    if (directPartners.size > 1) {
      next.map = uniteGroups(next.map, [dst, ...directPartners]);
    }
  }

  // Every dereferenced base `b` (and `b`'s shallow parents) contains the extracted
  // member `dst` (`const sub = b.items` -> mutating `sub` affects live `b` and
  // live shallow-copy parents of `b`, while replacing `b[i] = ...` does not mutate `sub`).
  for (const base of srcInfo.derefBases) {
    const containers = new Set<string>();
    if (base !== dst && next.map.has(base)) containers.add(base);
    const sp = state.shallowParents.get(base);
    if (sp) {
      for (const p of sp) {
        if (p !== dst && next.map.has(p)) containers.add(p);
      }
    }
    for (const c of containers) {
      let set = next.containedRefs.get(c);
      if (!set) { set = new Set(); next.containedRefs.set(c, set); }
      set.add(dst);
    }
  }

  // Record shallow parents (including transitive shallow parents of any direct/shallow source).
  const newShallow = new Set<string>();
  for (const s of srcInfo.shallow) {
    if (s !== dst && next.map.has(s)) newShallow.add(s);
    const parentSp = state.shallowParents.get(s);
    if (parentSp) for (const p of parentSp) if (p !== dst && next.map.has(p)) newShallow.add(p);
  }
  for (const d of directPartners) {
    const parentSp = state.shallowParents.get(d);
    if (parentSp) for (const p of parentSp) if (p !== dst && next.map.has(p)) newShallow.add(p);
  }
  if (newShallow.size > 0) next.shallowParents.set(dst, newShallow);

  // Record contained refs (including transitive contained refs of contained/shallow/direct sources).
  const newContained = new Set<string>();
  for (const c of srcInfo.contained) {
    if (c !== dst && next.map.has(c)) newContained.add(c);
    const subCr = state.containedRefs.get(c);
    if (subCr) for (const p of subCr) if (p !== dst && next.map.has(p)) newContained.add(p);
    const subSp = state.shallowParents.get(c);
    if (subSp) for (const p of subSp) if (p !== dst && next.map.has(p)) newContained.add(p);
  }
  for (const s of srcInfo.shallow) {
    const subCr = state.containedRefs.get(s);
    if (subCr) for (const p of subCr) if (p !== dst && next.map.has(p)) newContained.add(p);
  }
  for (const d of directPartners) {
    const subCr = state.containedRefs.get(d);
    if (subCr) for (const p of subCr) if (p !== dst && next.map.has(p)) newContained.add(p);
  }
  if (newContained.size > 0) next.containedRefs.set(dst, newContained);
  return next;
}

/** Record that container `targetRoot` now stores mutable-ref values from `values`
 *  (e.g. `b.push(a)`, `b[i] = a`, `m.set(k, a)`, `b.items = a`). */
function recordContainedInsert(
  state: AliasState,
  targetRoot: string,
  values: readonly TExpr[],
  typeDecls: TypeDeclInfo[],
): AliasState {
  const toAdd = new Set<string>();
  for (const v of values) {
    if (!isMutableRefTy(v.ty, typeDecls)) continue;
    const info = aliasSourceInfo(v, typeDecls, true);
    for (const r of [...info.direct, ...info.shallow, ...info.contained, ...info.derefBases]) {
      if (r !== targetRoot && state.map.has(r)) toAdd.add(r);
      const subCr = state.containedRefs.get(r);
      if (subCr) for (const p of subCr) if (p !== targetRoot && state.map.has(p)) toAdd.add(p);
    }
  }
  if (toAdd.size === 0) return state;
  const next = cloneAliasState(state);
  const targetGroup = next.map.get(targetRoot);
  for (const [k, g] of next.map.entries()) {
    if (k === targetRoot || (targetGroup !== undefined && g === targetGroup)) {
      let dst = next.containedRefs.get(k);
      if (!dst) {
        dst = new Set();
        next.containedRefs.set(k, dst);
      }
      for (const r of toAdd) if (r !== k) dst.add(r);
    }
  }
  return next;
}

function insertedValuesOfStmt(s: TStmt): { target: string; values: TExpr[] } | null {
  if (s.kind === "expr" && s.expr.kind === "call" && s.expr.fn.kind === "field") {
    const m = s.expr.fn.field;
    const target = accessPathRoot(s.expr.fn.obj);
    if (!target) return null;
    if ((m === "push" || m === "unshift" || m === "add") && s.expr.args.length > 0) {
      return { target, values: s.expr.args };
    }
    if (m === "set" && s.expr.args.length >= 2) {
      return { target, values: [s.expr.args[1]!] };
    }
    return null;
  }
  if (s.kind === "assign") {
    if (s.target.includes(".")) {
      return { target: s.target.split(".")[0]!, values: [s.value] };
    }
    if (s.value.kind === "call" && s.value.fn.kind === "field" && s.value.fn.field === "with" &&
        s.value.fn.obj.kind === "var" && s.value.fn.obj.name === s.target && s.value.args.length >= 2) {
      return { target: s.target, values: [s.value.args[1]!] };
    }
  }
  return null;
}

/** Find a live conflicting alias for `mutated`:
 *  1. Direct alias group conflict.
 *  2. Any live container `c` whose `containedRefs` includes `mut.root` (or its direct group) —
 *     conflicts even on top-level mutations like `const b = [a]; a.push(1); return b[0].length` (#467).
 *  3. For nested mutations (`mut.nested`), also checks `shallowParents` and `containedRefs` of `mut.root`,
 *     plus any live shallow copy `c` of `mut.root`. */
function findConflictForMutation(
  mut: MutationInfo,
  state: AliasState,
  liveAfter: ReadonlySet<string>,
): string {
  const candidates = [...state.map.keys()];
  const direct = findLiveAliasConflict(mut.root, state.map, new Set(liveAfter), candidates);
  if (direct !== "") return direct;

  const mutGroup = state.map.get(mut.root);
  // Any live container `c` holding `mut.root` (or a direct alias of `mut.root`) observes even
  // a top-level mutation of `mut.root` (`const b = [a]; a.push(1); return b[0].length`).
  for (const [c, cContained] of state.containedRefs.entries()) {
    if (c === mut.root) continue;
    const cGroup = state.map.get(c);
    let holdsMut = false;
    for (const p of cContained) {
      if (p === mut.root || (mutGroup !== undefined && state.map.get(p) === mutGroup)) {
        holdsMut = true;
        break;
      }
    }
    if (!holdsMut) continue;
    if (liveAfter.has(c)) return c;
    if (cGroup !== undefined) {
      for (const cand of candidates) {
        if (cand !== mut.root && liveAfter.has(cand) && state.map.get(cand) === cGroup) return cand;
      }
    }
  }

  if (!mut.nested) return "";

  // Check shallow parents and contained refs of `mut.root` (and anyone sharing their direct group).
  for (const map of [state.shallowParents, state.containedRefs]) {
    const ps = map.get(mut.root);
    if (!ps) continue;
    for (const p of ps) {
      if (p !== mut.root && liveAfter.has(p)) return p;
      const pg = state.map.get(p);
      if (pg !== undefined) {
        for (const c of candidates) {
          if (c !== mut.root && liveAfter.has(c) && state.map.get(c) === pg) return c;
        }
      }
    }
  }
  // Symmetric check: another live variable `c` is a shallow copy of `mut.root` (or its group).
  for (const [c, cParents] of state.shallowParents.entries()) {
    if (c === mut.root || !liveAfter.has(c)) continue;
    for (const p of cParents) {
      if (p === mut.root || (mutGroup !== undefined && state.map.get(p) === mutGroup)) {
        return c;
      }
    }
  }
  return "";
}

/** True if mutating `mut.root` reaches a module-level constant in `constNames`. */
function findConstConflict(
  mut: MutationInfo,
  state: AliasState,
  constNames: ReadonlySet<string>,
): string {
  if (constNames.size === 0) return "";
  if (constNames.has(mut.root)) return mut.root;
  const mutGroup = state.map.get(mut.root);
  if (mutGroup !== undefined) {
    for (const c of constNames) {
      if (state.map.get(c) === mutGroup) return c;
    }
  }
  if (mut.nested) {
    for (const map of [state.shallowParents, state.containedRefs]) {
      const ps = map.get(mut.root);
      if (!ps) continue;
      for (const p of ps) {
        if (constNames.has(p)) return p;
        const pg = state.map.get(p);
        if (pg !== undefined) {
          for (const c of constNames) if (state.map.get(c) === pg) return c;
        }
      }
    }
  }
  return "";
}

// ── Forward alias analysis + live-conflict checking ─────────

interface ParamMutationSummary {
  topLevel: boolean;
  nested: boolean;
}

interface CheckContext {
  typeDecls: TypeDeclInfo[];
  fnName: string;
  mutatedParams: ReadonlyMap<string, ReadonlyMap<number, ParamMutationSummary>>;
  constNames: ReadonlySet<string>;
  out: LiveAliasConflict[];
  recordMutatedRoot?: (root: string, nested: boolean, state: AliasState) => void;
}

interface CheckFlow {
  /** Normal fall-through state (`null` when the block terminated via return/throw/break/continue). */
  out: AliasState | null;
  breakStates: AliasState[];
  continueStates: AliasState[];
}

function countVarRefsInExpr(e: TExpr, target: string): number {
  switch (e.kind) {
    case "var": return e.name === target ? 1 : 0;
    case "num": case "bigint": case "str": case "bool": case "havoc": return 0;
    case "binop": return countVarRefsInExpr(e.left, target) + countVarRefsInExpr(e.right, target);
    case "unop": case "checkedUnwrap": case "seqDistinct": return countVarRefsInExpr(e.expr, target);
    case "call":
      return countVarRefsInExpr(e.fn, target) + e.args.reduce((n, a) => n + countVarRefsInExpr(a, target), 0);
    case "index": return countVarRefsInExpr(e.obj, target) + countVarRefsInExpr(e.idx, target);
    case "field": return countVarRefsInExpr(e.obj, target);
    case "record":
      return (e.spread ? countVarRefsInExpr(e.spread, target) : 0)
        + e.fields.reduce((n, f) => n + countVarRefsInExpr(f.value, target), 0);
    case "arrayLiteral":
      return e.elems.reduce((n, el) => n + countVarRefsInExpr(el, target), 0);
    case "conditional":
      return countVarRefsInExpr(e.cond, target) + countVarRefsInExpr(e.then, target) + countVarRefsInExpr(e.else, target);
    case "optChain": {
      let n = countVarRefsInExpr(e.obj, target);
      for (const st of e.chain) {
        if (st.kind === "call") n += st.args.reduce((acc, a) => acc + countVarRefsInExpr(a, target), 0);
        else if (st.kind === "index") n += countVarRefsInExpr(st.idx, target);
      }
      return n;
    }
    case "nullish": return countVarRefsInExpr(e.left, target) + countVarRefsInExpr(e.right, target);
    case "someMatch":
      return countVarRefsInExpr(e.scrutinee, target)
        + (e.binder === target ? 0 : countVarRefsInExpr(e.someBody, target))
        + countVarRefsInExpr(e.noneBody, target);
    case "tagMatch":
      return countVarRefsInExpr(e.scrutinee, target)
        + e.cases.reduce((n, c) => n + countVarRefsInExpr(c.body, target), 0)
        + (e.fallthrough ? countVarRefsInExpr(e.fallthrough, target) : 0);
    default:
      return 0;
  }
}

function checkExprSideEffects(
  e: TExpr,
  enclosingExpr: TExpr,
  state: AliasState,
  liveAfter: ReadonlySet<string>,
  ensuresVars: ReadonlySet<string>,
  ctx: CheckContext,
): void {
  switch (e.kind) {
    case "lambda": {
      let lamState = cloneAliasState(state);
      for (const p of e.params) {
        if (isMutableRefTy(p.ty, ctx.typeDecls)) {
          lamState.map = bindFreshGroup(lamState.map, p.name, lamState.nextId);
          lamState.nextId += 1;
          lamState.shallowParents.delete(p.name);
          lamState.containedRefs.delete(p.name);
        }
      }
      // Captured variables remain observed by the enclosing scope after the callback returns.
      const lamLiveOut = unionSets(liveAfter, ensuresVars);
      for (const p of e.params) lamLiveOut.delete(p.name);
      checkStmts(e.body, lamState, lamLiveOut, lamLiveOut, new Set(), new Set(), ctx);
      return;
    }
    case "binop":
      checkExprSideEffects(e.left, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      checkExprSideEffects(e.right, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "unop":
    case "checkedUnwrap":
    case "seqDistinct":
      checkExprSideEffects(e.expr, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "call": {
      checkExprSideEffects(e.fn, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      for (const a of e.args) checkExprSideEffects(a, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      // Inter-procedural parameter mutation check (#461):
      // If `callee` mutates parameter `k` in place, LemmaScript passes by value
      // so the caller's argument keeps its old value while JavaScript mutates it.
      if (e.fn.kind === "var") {
        const summary = ctx.mutatedParams.get(e.fn.name);
        if (summary) {
          for (const [k, mutKind] of summary.entries()) {
            const arg = e.args[k];
            if (!arg) continue;
            const info = aliasSourceInfo(arg, ctx.typeDecls, true);
            const roots: { name: string; nested: boolean }[] = [];
            for (const v of info.direct) roots.push({ name: v, nested: !mutKind.topLevel && mutKind.nested });
            for (const v of info.contained) roots.push({ name: v, nested: false });
            for (const v of info.derefBases) roots.push({ name: v, nested: true });
            if (mutKind.nested) {
              for (const v of info.shallow) roots.push({ name: v, nested: true });
            }
            const seenRoots = new Set<string>();
            for (const { name: v, nested } of roots) {
              if (seenRoots.has(v)) continue;
              seenRoots.add(v);
              ctx.recordMutatedRoot?.(v, nested, state);
              const constHit = findConstConflict({ root: v, nested }, state, ctx.constNames);
              if (constHit !== "") {
                ctx.out.push({
                  fn: ctx.fnName,
                  mutatedVar: constHit,
                  liveAlias: e.fn.name,
                  detail:
                    `Live-alias mutation in \`${ctx.fnName}\`: passing module constant \`${constHit}\` to ` +
                    `\`${e.fn.name}\`, which mutates that parameter in place. LemmaScript models module ` +
                    `constants and parameters as immutable values, so the mutation would not be visible ` +
                    `to callers (clone explicitly before passing).`,
                });
                continue;
              }
              const observedInSameExpr = countVarRefsInExpr(enclosingExpr, v) > countVarRefsInExpr(arg, v);
              const selfLive = liveAfter.has(v) || observedInSameExpr;
              const aliasConflict = state.map.has(v)
                ? findConflictForMutation({ root: v, nested }, state, liveAfter)
                : "";
              if (selfLive || aliasConflict !== "") {
                const observed = selfLive ? v : aliasConflict;
                ctx.out.push({
                  fn: ctx.fnName,
                  mutatedVar: v,
                  liveAlias: observed,
                  detail:
                    `Live-alias mutation in \`${ctx.fnName}\`: passing \`${v}\` to \`${e.fn.name}\`, which ` +
                    `mutates that parameter in place while \`${observed}\` is still observed afterward. ` +
                    `LemmaScript passes arrays, maps, sets, and records by value, so the callee's mutation ` +
                    `would not update \`${observed}\` (clone explicitly before passing or avoid mutating parameters).`,
                });
              }
            }
          }
        }
      }
      return;
    }
    case "index":
      checkExprSideEffects(e.obj, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      checkExprSideEffects(e.idx, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "field":
      checkExprSideEffects(e.obj, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "record":
      if (e.spread) checkExprSideEffects(e.spread, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      for (const f of e.fields) checkExprSideEffects(f.value, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "arrayLiteral":
      for (const el of e.elems) checkExprSideEffects(el, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "conditional":
      checkExprSideEffects(e.cond, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      checkExprSideEffects(e.then, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      checkExprSideEffects(e.else, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "optChain":
      checkExprSideEffects(e.obj, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      for (const st of e.chain) {
        if (st.kind === "call") for (const a of st.args) checkExprSideEffects(a, enclosingExpr, state, liveAfter, ensuresVars, ctx);
        else if (st.kind === "index") checkExprSideEffects(st.idx, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      }
      return;
    case "nullish":
      checkExprSideEffects(e.left, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      checkExprSideEffects(e.right, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "someMatch":
      checkExprSideEffects(e.scrutinee, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      checkExprSideEffects(e.someBody, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      checkExprSideEffects(e.noneBody, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    case "tagMatch":
      checkExprSideEffects(e.scrutinee, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      for (const c of e.cases) checkExprSideEffects(c.body, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      if (e.fallthrough) checkExprSideEffects(e.fallthrough, enclosingExpr, state, liveAfter, ensuresVars, ctx);
      return;
    default:
      return;
  }
}

function checkStmts(
  stmts: readonly TStmt[],
  state: AliasState,
  liveAfterBlock: ReadonlySet<string>,
  ensuresVars: ReadonlySet<string>,
  breakLive: ReadonlySet<string>,
  continueLive: ReadonlySet<string>,
  ctx: CheckContext,
): CheckFlow {
  const { typeDecls, fnName, out } = ctx;
  const liveAfterList = computeStmtLiveAfter(stmts, liveAfterBlock, ensuresVars, breakLive, continueLive);
  let cur: AliasState | null = cloneAliasState(state);
  const breakStates: AliasState[] = [];
  const continueStates: AliasState[] = [];

  for (let i = 0; i < stmts.length; i++) {
    if (!cur) break; // unreachable after return/throw/break/continue
    const s = stmts[i]!;
    const liveAfter = liveAfterList[i]!;

    // 1. Check any lambdas and mutating callee calls embedded in expressions of this statement.
    if (s.kind === "let" || s.kind === "ghostLet") {
      checkExprSideEffects(s.init, s.init, cur, liveAfter, ensuresVars, ctx);
    } else if (s.kind === "assign" || s.kind === "ghostAssign" || s.kind === "return") {
      checkExprSideEffects(s.value, s.value, cur, liveAfter, ensuresVars, ctx);
    } else if (s.kind === "expr" || s.kind === "assert") {
      checkExprSideEffects(s.expr, s.expr, cur, liveAfter, ensuresVars, ctx);
    } else if (s.kind === "if") {
      checkExprSideEffects(s.cond, s.cond, cur, liveAfter, ensuresVars, ctx);
    } else if (s.kind === "while") {
      checkExprSideEffects(s.cond, s.cond, cur, liveAfter, ensuresVars, ctx);
    } else if (s.kind === "switch") {
      checkExprSideEffects(s.expr, s.expr, cur, liveAfter, ensuresVars, ctx);
    } else if (s.kind === "someMatch" || s.kind === "tagMatch") {
      checkExprSideEffects(s.scrutinee, s.scrutinee, cur, liveAfter, ensuresVars, ctx);
    } else if (s.kind === "forof") {
      checkExprSideEffects(s.iterable, s.iterable, cur, liveAfter, ensuresVars, ctx);
    }

    // 2. Check for live-alias or module-constant conflict if this statement mutates a root in place.
    const mut = mutationInfoOfStmt(s);
    if (mut) {
      ctx.recordMutatedRoot?.(mut.root, mut.nested, cur);
      const constHit = findConstConflict(mut, cur, ctx.constNames);
      if (constHit !== "") {
        out.push({
          fn: fnName,
          mutatedVar: mut.root,
          liveAlias: constHit,
          detail:
            `Live-alias mutation in \`${fnName}\`: mutating module constant \`${constHit}\` in place ` +
            `(via \`${mut.root}\`). LemmaScript models module constants as immutable values, so ` +
            `in-place mutations are not reflected across reads or calls (clone explicitly first).`,
        });
      } else if (cur.map.has(mut.root)) {
        const conflict = findConflictForMutation(mut, cur, liveAfter);
        if (conflict !== "") {
          out.push({
            fn: fnName,
            mutatedVar: mut.root,
            liveAlias: conflict,
            detail:
              `Live-alias mutation in \`${fnName}\`: mutating \`${mut.root}\` in place while alias ` +
              `\`${conflict}\` is still observed afterward. LemmaScript models arrays, maps, sets, ` +
              `and records as immutable values, so mutating \`${mut.root}\` would not update \`${conflict}\` ` +
              `(clone explicitly or mutate through a single live binding).`,
          });
        }
      }
    }

    // 2b. Track mutable-ref values inserted into an existing container (`b.push(a)`, `b[i] = a`, `m.set(k, a)`, `b.items = a`).
    const inserted = insertedValuesOfStmt(s);
    if (inserted && cur.map.has(inserted.target)) {
      cur = recordContainedInsert(cur, inserted.target, inserted.values, typeDecls);
    }

    // 3. Advance alias state according to statement kind.
    switch (s.kind) {
      case "return":
      case "throw":
        cur = null;
        break;
      case "break":
        breakStates.push(cloneAliasState(cur));
        cur = null;
        break;
      case "continue":
        continueStates.push(cloneAliasState(cur));
        cur = null;
        break;
      case "let": {
        if (isMutableRefTy(s.ty, typeDecls)) {
          cur = bindAliasFromExpr(cur, s.name, aliasSourceInfo(s.init, typeDecls));
        }
        break;
      }
      case "assign": {
        if (!mut && !s.target.includes(".")) {
          if (isMutableRefTy(s.value.ty, typeDecls)) {
            cur = bindAliasFromExpr(cur, s.target, aliasSourceInfo(s.value, typeDecls));
          } else if (cur.map.has(s.target)) {
            const next = cloneAliasState(cur);
            detachReboundVar(next, s.target);
            next.map = bindFreshGroup(next.map, s.target, next.nextId);
            next.nextId += 1;
            next.shallowParents.delete(s.target);
            next.containedRefs.delete(s.target);
            cur = next;
          }
        }
        break;
      }
      case "if": {
        const thenFlow = checkStmts(s.then, cur, liveAfter, ensuresVars, breakLive, continueLive, ctx);
        const elseFlow = checkStmts(s.else, cur, liveAfter, ensuresVars, breakLive, continueLive, ctx);
        breakStates.push(...thenFlow.breakStates, ...elseFlow.breakStates);
        continueStates.push(...thenFlow.continueStates, ...elseFlow.continueStates);
        const exits = [thenFlow.out, elseFlow.out].filter((x): x is AliasState => x !== null);
        cur = exits.length > 0 ? joinAliasStates(exits) : null;
        break;
      }
      case "someMatch": {
        const someFlow = checkStmts(s.someBody, cur, liveAfter, ensuresVars, breakLive, continueLive, ctx);
        const noneFlow = checkStmts(s.noneBody, cur, liveAfter, ensuresVars, breakLive, continueLive, ctx);
        breakStates.push(...someFlow.breakStates, ...noneFlow.breakStates);
        continueStates.push(...someFlow.continueStates, ...noneFlow.continueStates);
        const exits = [someFlow.out, noneFlow.out].filter((x): x is AliasState => x !== null);
        cur = exits.length > 0 ? joinAliasStates(exits) : null;
        break;
      }
      case "tagMatch": {
        const exits: AliasState[] = [];
        for (const c of s.cases) {
          const cf = checkStmts(c.body, cur, liveAfter, ensuresVars, breakLive, continueLive, ctx);
          if (cf.out) exits.push(cf.out);
          breakStates.push(...cf.breakStates);
          continueStates.push(...cf.continueStates);
        }
        const ff = checkStmts(s.fallthrough, cur, liveAfter, ensuresVars, breakLive, continueLive, ctx);
        if (ff.out) exits.push(ff.out);
        breakStates.push(...ff.breakStates);
        continueStates.push(...ff.continueStates);
        cur = exits.length > 0 ? joinAliasStates(exits) : null;
        break;
      }
      case "switch": {
        const exits: AliasState[] = [];
        for (const c of s.cases) {
          const cf = checkStmts(c.body, cur, liveAfter, ensuresVars, liveAfter, continueLive, ctx);
          if (cf.out) exits.push(cf.out);
          exits.push(...cf.breakStates); // switch catches `break`
          continueStates.push(...cf.continueStates);
        }
        const df = checkStmts(s.defaultBody, cur, liveAfter, ensuresVars, liveAfter, continueLive, ctx);
        if (df.out) exits.push(df.out);
        exits.push(...df.breakStates);
        continueStates.push(...df.continueStates);
        cur = exits.length > 0 ? joinAliasStates(exits) : null;
        break;
      }
      case "while": {
        const loopLiveAfter = liveBeforeStmt(s, liveAfter, ensuresVars, breakLive, continueLive);
        let loopIn = cur;
        const dummyCtx: CheckContext = { ...ctx, out: [], recordMutatedRoot: undefined };
        for (let iter = 0; iter < 16; iter++) {
          const bf = checkStmts(s.body, loopIn, loopLiveAfter, ensuresVars, liveAfter, loopLiveAfter, dummyCtx);
          const backEdges: AliasState[] = [loopIn, ...bf.continueStates];
          if (bf.out) backEdges.push(bf.out);
          const merged = joinAliasStates(backEdges);
          if (aliasStatesEqual(merged, loopIn)) break;
          loopIn = merged;
        }
        const finalFlow = checkStmts(s.body, loopIn, loopLiveAfter, ensuresVars, liveAfter, loopLiveAfter, ctx);
        cur = joinAliasStates([loopIn, ...finalFlow.breakStates]);
        break;
      }
      case "forof": {
        const loopLiveAfter = liveBeforeStmt(s, liveAfter, ensuresVars, breakLive, continueLive);
        const iterInfo = aliasSourceInfo(s.iterable, typeDecls, true);
        const iterRoot = accessPathRoot(s.iterable);
        const elemInfo: AliasSourceInfo = {
          direct: iterInfo.direct,
          shallow: iterInfo.shallow,
          contained: iterInfo.contained,
          derefBases: [...new Set([...iterInfo.derefBases, ...(iterRoot ? [iterRoot] : [])])],
        };
        const iterContainerTy: Ty | null =
          s.iterable.kind === "call" && s.iterable.fn.kind === "field" &&
          (s.iterable.fn.field === "values" || s.iterable.fn.field === "entries")
            ? s.iterable.fn.obj.ty
            : s.iterable.ty;
        const iterYieldsMutable = iterContainerTy !== null && hasNestedMutableRef(iterContainerTy, typeDecls);
        let loopIn = cloneAliasState(cur);
        for (let idx = 0; idx < s.names.length; idx++) {
          const n = s.names[idx]!;
          const ty = s.nameTypes[idx];
          if ((ty && isMutableRefTy(ty, typeDecls)) || ((!ty || ty.kind === "unknown") && iterYieldsMutable)) {
            loopIn = bindAliasFromExpr(loopIn, n, elemInfo);
          }
        }
        const dummyCtx: CheckContext = { ...ctx, out: [], recordMutatedRoot: undefined };
        for (let iter = 0; iter < 16; iter++) {
          const bf = checkStmts(s.body, loopIn, loopLiveAfter, ensuresVars, liveAfter, loopLiveAfter, dummyCtx);
          const backEdges: AliasState[] = [loopIn, ...bf.continueStates];
          if (bf.out) backEdges.push(bf.out);
          const merged = joinAliasStates(backEdges);
          if (aliasStatesEqual(merged, loopIn)) break;
          loopIn = merged;
        }
        const finalFlow = checkStmts(s.body, loopIn, loopLiveAfter, ensuresVars, liveAfter, loopLiveAfter, ctx);
        cur = joinAliasStates([loopIn, ...finalFlow.breakStates]);
        break;
      }
      default:
        break;
    }
  }
  return { out: cur, breakStates, continueStates };
}

function buildInitialFunctionState(
  fn: TFunction,
  typeDecls: TypeDeclInfo[],
  constNames: ReadonlySet<string>,
  isClassMethod: boolean,
  classThisTy?: Ty,
): AliasState {
  const state: AliasState = { map: new Map(), shallowParents: new Map(), containedRefs: new Map(), nextId: 1 };
  // Register module-level mutable constants so aliases of them (`const b = log`) stay tracked.
  for (const c of constNames) {
    state.map = bindFreshGroup(state.map, c, state.nextId);
    state.nextId += 1;
  }
  const mutableParams: { name: string; ty: Ty }[] = [];
  if (isClassMethod) {
    state.map = bindFreshGroup(state.map, "this", state.nextId);
    state.nextId += 1;
    if (classThisTy) mutableParams.push({ name: "this", ty: classThisTy });
  }
  for (const p of fn.params) {
    if (isMutableRefTy(p.ty, typeDecls)) {
      state.map = bindFreshGroup(state.map, p.name, state.nextId);
      state.nextId += 1;
      mutableParams.push({ name: p.name, ty: p.ty });
    }
  }
  // Sound parameter-aliasing model (#462): two mutable-ref parameters whose runtime
  // types can overlap (`aliased(x, x)` or `f(arr, box)` where `box.items === arr`)
  // may alias at entry. Unite same-object categories into one direct alias group
  // and record cross-container containment in `containedRefs`.
  for (let i = 0; i < mutableParams.length; i++) {
    for (let j = i + 1; j < mutableParams.length; j++) {
      const a = mutableParams[i]!;
      const b = mutableParams[j]!;
      if (canBeSameRefObject(a.ty, b.ty, typeDecls)) {
        state.map = uniteGroups(state.map, [a.name, b.name]);
      }
      if (canContainRefObject(a.ty, b.ty, typeDecls)) {
        let s = state.containedRefs.get(a.name);
        if (!s) { s = new Set(); state.containedRefs.set(a.name, s); }
        s.add(b.name);
      }
      if (canContainRefObject(b.ty, a.ty, typeDecls)) {
        let s = state.containedRefs.get(b.name);
        if (!s) { s = new Set(); state.containedRefs.set(b.name, s); }
        s.add(a.name);
      }
    }
  }
  return state;
}

function checkFunctionAliases(
  fn: TFunction,
  fnLabel: string,
  typeDecls: TypeDeclInfo[],
  mutatedParams: ReadonlyMap<string, ReadonlyMap<number, ParamMutationSummary>>,
  constNames: ReadonlySet<string>,
  out: LiveAliasConflict[],
  isClassMethod = false,
  classThisTy?: Ty,
  recordMutatedRoot?: (root: string, nested: boolean, state: AliasState) => void,
): void {
  const state = buildInitialFunctionState(fn, typeDecls, constNames, isClassMethod, classThisTy);
  const paramNames = new Set(fn.params.map(p => p.name));
  // In Dafny/Lean, parameter mentions in `//@ ensures` refer to the entry
  // (pre-state) parameter value (e.g., `swap.ts`: `\result[i] === arr[j]`),
  // not a post-mutation executable read of `arr`. Keep non-parameter variables
  // (and `this` for class methods, where `this.field` in `ensures` is post-state).
  const ensuresVars = new Set<string>();
  for (const e of fn.ensures) {
    for (const v of freeVarsExpr(e)) {
      if (!paramNames.has(v)) ensuresVars.add(v);
    }
  }
  const ctx: CheckContext = { typeDecls, fnName: fnLabel, mutatedParams, constNames, out, recordMutatedRoot };
  checkStmts(fn.body, state, ensuresVars, ensuresVars, new Set(), new Set(), ctx);
}

/** Fixed-point summary of which parameters each same-file function mutates in place (#461). */
function computeMutatedParams(
  mod: TModule,
  constNames: ReadonlySet<string>,
): Map<string, Map<number, ParamMutationSummary>> {
  const summaries = new Map<string, Map<number, ParamMutationSummary>>();
  for (const fn of mod.functions) summaries.set(fn.name, new Map());

  const maxRounds = Math.max(1, mod.functions.length + 1);
  for (let round = 0; round < maxRounds; round++) {
    let changed = false;
    for (const fn of mod.functions) {
      const fnSummary = summaries.get(fn.name)!;
      const mark = (idx: number, nested: boolean) => {
        let cur = fnSummary.get(idx);
        if (!cur) {
          cur = { topLevel: false, nested: false };
          fnSummary.set(idx, cur);
          changed = true;
        }
        if (nested) {
          if (!cur.nested) { cur.nested = true; changed = true; }
        } else {
          if (!cur.topLevel) { cur.topLevel = true; changed = true; }
        }
      };
      // Build a parameter-disjoint initial state when summarizing which parameter is mutated,
      // so mutating `b` in `f(a, b)` doesn't spuriously claim `f` mutates `a` when callers pass disjoint arrays.
      const state: AliasState = { map: new Map(), shallowParents: new Map(), containedRefs: new Map(), nextId: 1 };
      for (const c of constNames) {
        state.map = bindFreshGroup(state.map, c, state.nextId);
        state.nextId += 1;
      }
      const paramIndices = new Map<string, number>();
      fn.params.forEach((p, idx) => {
        if (isMutableRefTy(p.ty, mod.typeDecls)) {
          state.map = bindFreshGroup(state.map, p.name, state.nextId);
          state.nextId += 1;
          paramIndices.set(p.name, idx);
        }
      });
      const recordMutatedRoot = (root: string, nested: boolean, curState: AliasState) => {
        const rootGroup = curState.map.get(root);
        for (const [pName, idx] of paramIndices.entries()) {
          const pGroup = curState.map.get(pName);
          if (root === pName || (rootGroup !== undefined && rootGroup === pGroup)) {
            mark(idx, nested);
            continue;
          }
          // `root` was obtained from a container holding `pName` (`b = [p]; b[0].push(1)` or `b = [...p]; b[0].push(1)`)
          if (nested) {
            const sp = curState.shallowParents.get(root);
            const cr = curState.containedRefs.get(root);
            if (sp?.has(pName) || cr?.has(pName)) {
              mark(idx, true);
              continue;
            }
          }
          // `pName` contains `root` (`p = ...; root = ...`)
          if (curState.containedRefs.get(pName)?.has(root)) {
            mark(idx, true);
          }
        }
      };
      const ctx: CheckContext = {
        typeDecls: mod.typeDecls,
        fnName: fn.name,
        mutatedParams: summaries,
        constNames,
        out: [],
        recordMutatedRoot,
      };
      checkStmts(fn.body, state, new Set(), new Set(), new Set(), new Set(), ctx);
    }
    if (!changed) break;
  }
  return summaries;
}

/** Check all functions and class methods in `mod` for live-alias mutations. */
export function checkModuleLiveAliases(mod: TModule): LiveAliasConflict[] {
  const constNames = new Set<string>();
  for (const c of mod.constants ?? []) {
    if (isMutableRefTy(c.ty, mod.typeDecls)) constNames.add(c.name);
  }
  const mutatedParams = computeMutatedParams(mod, constNames);
  const out: LiveAliasConflict[] = [];
  for (const fn of mod.functions) {
    checkFunctionAliases(fn, fn.name, mod.typeDecls, mutatedParams, constNames, out, false);
  }
  for (const cls of mod.classes ?? []) {
    const clsDecl: TypeDeclInfo = {
      name: cls.name,
      kind: "record",
      fields: cls.fields.map(f => ({ name: f.name, tsType: "", type: f.ty })),
    };
    const clsTypeDecls = [...mod.typeDecls, clsDecl];
    const thisTy: Ty = { kind: "user", name: cls.name };
    for (const m of cls.methods) {
      checkFunctionAliases(m, `${cls.name}.${m.name}`, clsTypeDecls, mutatedParams, constNames, out, true, thisTy);
    }
  }
  return out;
}

/** Reject a module if any function mutates a mutable-ref binding while an alias is still live. */
export function assertNoLiveAliasMutations(mod: TModule): TModule {
  const conflicts = checkModuleLiveAliases(mod);
  if (conflicts.length > 0) {
    throw new Error(conflicts[0]!.detail);
  }
  return mod;
}
