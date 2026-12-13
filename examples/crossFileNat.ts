/**
 * Cross-file nat type overrides and annotated aliases (#469).
 *
 * Both direct parameter/return nat overrides and nat-annotated type aliases stay
 * `nat` (Dafny) / `Nat` (Lean) on the imported extern signatures rather than
 * widening to `int` / `Int`.
 */

import { natId, countId } from "./support/natHelpers.js";

export function useNatHelpers(k: number): number {
  //@ type k nat
  //@ ensures \result === k + k && \result >= 0
  return natId(k) + countId(k);
}
