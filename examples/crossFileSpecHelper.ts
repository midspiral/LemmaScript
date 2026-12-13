/**
 * Cross-file lifted contracts referencing closed pure leaf helpers and
 * explicitly imported opaque predicates (#307).
 *
 * Unimported closed leaf helpers (`isPos`, `double`) are lifted transparently
 * from `./support/specHelpers`, while explicitly imported predicates
 * (`wellFormed`) stay opaque so callers can compose cross-file contracts.
 */

import { appendSeq, bump, initialSeq, twice, wellFormed } from "./support/specHelpers.js";

export function bumpTwice(n: number): number {
  //@ requires n >= 0
  //@ ensures \result > 0
  return bump(bump(n));
}

export function checkTwice(): number {
  //@ ensures \result === 4
  return twice(2);
}

export function stepSeq(x: number): number[] {
  //@ requires x >= 0
  //@ ensures wellFormed(\result)
  //@ ensures \result.length === 1
  const empty = initialSeq();
  return appendSeq(empty, x);
}
