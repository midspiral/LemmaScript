/**
 * Cross-file lifted contracts referencing closed pure leaf helpers (#307).
 *
 * `isPos` and `double` are lifted transparently from `./support/specHelpers`
 * so callers can reason through `bump` and `twice` without manual inlining.
 */

import { bump, isPos, twice } from "./support/specHelpers.js";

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
