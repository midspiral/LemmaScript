/**
 * Cross-file `//@ type nat` parameter/return overrides and annotated aliases (#469).
 *
 * Both direct `//@ type n nat` annotations and `//@ type nat` type aliases stay
 * `nat` (Dafny) / `Nat` (Lean) on the imported extern signatures rather than
 * widening to `int` / `Int`.
 */

import { natId, countId } from "./support/natHelpers.js";

export function useNatHelpers(k: number): number {
  //@ type k nat
  //@ ensures \result === k + k && \result >= 0
  return natId(k) + countId(k);
}
