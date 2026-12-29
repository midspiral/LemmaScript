/**
 * Compound narrowing in specs and pure definitions (#560).
 *
 * Tests Option presence checks, discriminated-union fields, and mixed ternary
 * guards combined with comparisons under `&&`/`||`/`!` in both `ensures` and
 * pure function bodies (Lean `Decidable` condition lowering + Dafny).
 */

type Mode = { kind: "a"; enabled: boolean } | { kind: "b" };

//@ pure
//@ ensures \result <==> (a !== undefined && b !== undefined && a === b)
export function bothEqual(a: string | undefined, b: string | undefined): boolean {
  if (a === undefined || b === undefined) return false;
  return a === b;
}

export function hasMatch(arr: number[], x: number | undefined): boolean {
  //@ ensures exists(k: nat, k < arr.length && x !== undefined && x === arr[k]) ==> \result
  if (x === undefined) return false;
  let found = false;
  for (const v of arr) {
    //@ invariant found === false ==> forall(k: nat, k < _v_idx ==> arr[k] !== x)
    //@ done_with found === true || !(_v_idx < arr.length)
    if (v === x) {
      found = true;
      break;
    }
  }
  return found;
}

//@ pure
//@ ensures \result === ((m.kind === "a" && m.enabled && k > 0) ? 1 : 0)
export function unionBoolField(m: Mode, k: number): number {
  return (m.kind === "a" && m.enabled && k > 0) ? 1 : 0;
}

//@ pure
//@ ensures \result <==> ((flag ? a !== undefined : n > 0) && b !== undefined && b.length > 1)
export function allowed(flag: boolean, a: string | undefined, b: string | undefined, n: number): boolean {
  return (flag ? a !== undefined : n > 0) && b !== undefined && b.length > 1;
}

//@ pure
//@ ensures \result === ((k >= 0 && k < arr.length && x !== undefined) ? x : 0)
export function pickMixed(k: number, arr: number[], x: number | undefined): number {
  return (k >= 0 && k < arr.length && x !== undefined) ? x : 0;
}
