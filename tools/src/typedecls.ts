/**
 * TypeDecls — declaration lookup over a module's type declarations
 * (DESIGN_LS_IN_LS.md §5.2).
 *
 * One home for the lookup idioms formerly re-spelled at each use site.
 * Three name semantics exist, and call sites deliberately differ:
 *   - exact:  `declOf` — the name as written;
 *   - dotted: `declOfDotted` — exact, else the last dotted segment
 *     (`Agent.Info` matches `//@ declare-type Info`);
 *   - sliced: `declOfTy`/`tyBaseName` — generic arguments stripped
 *     (`Foo<Bar>` looks up `Foo`).
 * Preserve a site's semantics when changing its lookup; do not "upgrade"
 * an exact site to dotted or sliced in passing.
 */

import type { Ty } from "./typedir.js";
import type { TypeDeclInfo, VariantInfo } from "./types.js";

export type TypeDecls = readonly TypeDeclInfo[];

/** `Foo<Bar>` → `Foo`. The single home of the generic-base slice; §5.1
 *  (structured generic args) retires it. */
export function tyBaseName(name: string): string {
  return name.includes("<") ? name.slice(0, name.indexOf("<")) : name;
}

/** Declaration by exact name. */
export function declOf(decls: TypeDecls, name: string): TypeDeclInfo | undefined {
  return decls.find(d => d.name === name);
}

/** Declaration by exact name, restricted to the given kinds. */
export function declOfKind(decls: TypeDecls, name: string,
    ...kinds: TypeDeclInfo["kind"][]): TypeDeclInfo | undefined {
  const d = declOf(decls, name);
  return d && kinds.includes(d.kind) ? d : undefined;
}

/** Declaration by exact name, falling back to the last dotted segment. */
export function declOfDotted(decls: TypeDecls, name: string): TypeDeclInfo | undefined {
  const direct = declOf(decls, name);
  if (direct) return direct;
  const dotIdx = name.lastIndexOf(".");
  if (dotIdx >= 0) return declOf(decls, name.slice(dotIdx + 1));
  return undefined;
}

/** Declaration for a user-typed value: generic-base sliced, exact match.
 *  Undefined for non-user types. */
export function declOfTy(decls: TypeDecls, ty: Ty): TypeDeclInfo | undefined {
  return ty.kind === "user" ? declOf(decls, tyBaseName(ty.name)) : undefined;
}

/** The discriminated-union declaration of a user-typed value, if any. */
export function unionDeclOfTy(decls: TypeDecls, ty: Ty): TypeDeclInfo | undefined {
  const d = declOfTy(decls, ty);
  return d?.kind === "discriminated-union" ? d : undefined;
}

/** The discriminant field name of a user-typed value that is a
 *  discriminated union. */
export function discriminantOf(decls: TypeDecls, ty: Ty): string | undefined {
  return unionDeclOfTy(decls, ty)?.discriminant;
}

/** The only union variant not covered by the given labels, if exactly one remains. */
export function remainingVariant(decl: TypeDeclInfo | undefined, matched: readonly string[]): VariantInfo | undefined {
  if (decl?.kind !== "discriminated-union" || !decl.variants) return undefined;
  const remaining = decl.variants.filter(v => !matched.includes(v.name));
  return remaining.length === 1 ? remaining[0] : undefined;
}

/** True iff `decl` is a closed union (`discriminated-union` or `string-union`)
 *  whose variants/values are all present in `matched`. */
export function coversAllVariants(decl: TypeDeclInfo | undefined, matched: Iterable<string>): boolean {
  const declared = decl?.kind === "discriminated-union"
    ? decl.variants?.map(v => v.name)
    : decl?.kind === "string-union" ? decl.values : undefined;
  if (!declared) return false;
  const covered = matched instanceof Set ? matched : new Set(matched);
  return declared.every(c => covered.has(c));
}

/** Whether values of `ty` are guaranteed truthy in JS (collections, tuples,
 *  functions, records, discriminated unions, classes, or non-empty
 *  string-literal unions). Undeclared or opaque user types return `false`
 *  because they may alias falsy-capable runtime values such as `T | number`;
 *  truthiness lowering must fail closed rather than constant-folding them to
 *  `true`. */
export function isAlwaysTruthyTy(
  ty: Ty,
  decls: TypeDecls,
  classNames?: ReadonlySet<string>,
  seen: Set<string> = new Set(),
): boolean {
  if (ty.kind === "array" || ty.kind === "map" || ty.kind === "set" || ty.kind === "tuple" || ty.kind === "fn") {
    return true;
  }
  if (ty.kind !== "user") return false;
  const base = tyBaseName(ty.name);
  if (classNames?.has(base)) return true;
  const decl = declOf(decls, base);
  if (!decl) return false;
  if (decl.kind === "record") return true;
  if (decl.kind === "discriminated-union") {
    if (decl.discriminant === "__isArray__") {
      if (seen.has(base)) return false;
      seen.add(base);
      const nonArray = decl.variants?.find(v => v.name === "NonArrayBranch")?.fields[0]?.type;
      return nonArray ? isAlwaysTruthyTy(nonArray, decls, classNames, seen) : false;
    }
    return true;
  }
  if (decl.kind === "string-union") return !(decl.values ?? []).includes("");
  if (decl.kind === "alias") {
    if (seen.has(base)) return false;
    seen.add(base);
    return decl.aliasOfTy ? isAlwaysTruthyTy(decl.aliasOfTy, decls, classNames, seen) : false;
  }
  return false;
}
