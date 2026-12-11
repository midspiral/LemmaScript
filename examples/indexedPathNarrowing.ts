/**
 * Spec-context narrowing on pure indexed access paths (#483).
 *
 * Indexed optional paths stay off `someMatch` so leading bounds guards
 * (`rs.length > 0`, `0 <= i && i < rs.length`) are never reordered past the
 * subscript; narrowed reads lower via checked reads (`.value` in Dafny,
 * `.get (by grind)` with dependent guards in Lean).
 */

export type R = { version: string | undefined };

export function firstVersion(rs: readonly R[]): string[] {
  //@ ensures rs.length > 0 && rs[0].version !== undefined ==> \result === [rs[0].version]
  //@ ensures rs.length === 0 || rs[0].version === undefined ==> \result.length === 0
  if (rs.length > 0) {
    const v = rs[0].version;
    if (v !== undefined) return [v];
  }
  return [];
}

export function versions(rs: readonly R[]): string[] {
  //@ decreases rs.length
  //@ ensures rs.length === 0 ==> \result.length === 0
  //@ ensures rs.length > 0 && rs[0].version !== undefined ==> \result === [rs[0].version].concat(versions(rs.slice(1)))
  //@ ensures rs.length > 0 && rs[0].version === undefined ==> \result === versions(rs.slice(1))
  if (rs.length === 0) return [];
  const rest = versions(rs.slice(1));
  const v = rs[0].version;
  if (v !== undefined) return [v].concat(rest);
  return rest;
}

export function allVersionsNonEmpty(rs: readonly R[]): boolean {
  //@ type i nat
  //@ ensures \result ==> forall(i, 0 <= i && i < rs.length && rs[i].version !== undefined ==> rs[i].version.length > 0)
  let ok = true;
  for (let i = 0; i < rs.length; i++) {
    //@ invariant i <= rs.length
    //@ invariant ok ==> forall(j, 0 <= j && j < i && rs[j].version !== undefined ==> rs[j].version.length > 0)
    //@ decreases rs.length - i
    const v = rs[i].version;
    if (v !== undefined && v.length === 0) {
      ok = false;
    }
  }
  return ok;
}

export function lookupVersion(m: Record<string, R>, k: string): string[] {
  //@ ensures k in m && m[k].version !== undefined ==> \result === [m[k].version]
  //@ ensures !(k in m) ==> \result.length === 0
  //@ ensures k in m && m[k].version === undefined ==> \result.length === 0
  if (k in m) {
    const v = m[k].version;
    if (v !== undefined) return [v];
  }
  return [];
}

export function requireMapVersion(m: Record<string, R>, k: string): string[] {
  //@ requires k in m && m[k].version !== undefined
  //@ ensures m[k].version !== undefined ==> \result === [m[k].version]
  const v = m[k].version;
  if (v !== undefined) return [v];
  return [];
}
