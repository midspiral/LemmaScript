/**
 * Cross-file lifted contracts referencing closed pure leaf helpers and
 * explicitly imported non-leaf opaque predicates (#307).
 *
 * Closed pure leaf helpers (`isPos`, `double`) are lifted transparently from
 * `./support/specHelpers` even when also imported, while explicitly imported
 * non-leaf predicates (`wellFormed`) stay opaque so callers can compose
 * cross-file contracts.
 */

import { appendSeq, bump, initialSeq, isPos, twice, wellFormed } from "./support/specHelpers.js";

export function bumpTwice(n: number): number {
  //@ requires n >= 0
  //@ ensures \result > 0
  return bump(bump(n));
}

export function bumpTwicePos(n: number): boolean {
  //@ requires n >= 0
  //@ ensures \result
  return isPos(bump(bump(n)));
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
