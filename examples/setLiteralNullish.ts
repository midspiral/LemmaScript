//@ backend dafny

/**
 * `Set` literal element coercion (#498):
 * - Mixing `null`, `undefined`, and an optional value coerces elements into
 *   `Nullish<T>`, keeping `Nullish.Null` and `Nullish.Undefined` distinct.
 * - Single-sentinel `Set<string | undefined>` stays on `Option<string>`.
 * - Non-literal `null`-returning calls preserve evaluation and preconditions
 *   via a `let` binding before yielding `Nullish.Null`.
 * - Computed value-equality element types like `keyof Row` resolve to their
 *   string-literal union and emit plain string sets.
 */

type Row = { a: number; b: number };

export function mixedNullishSize(x: string | undefined): number {
  //@ verify
  //@ ensures x === undefined ==> \result === 2
  //@ ensures x !== undefined ==> \result === 3
  return new Set([x, null, undefined]).size;
}

export function singleSentinelSize(x: string | undefined): number {
  //@ verify
  //@ ensures x === undefined ==> \result === 2
  //@ ensures x === "a" ==> \result === 2
  //@ ensures x !== undefined && x !== "a" ==> \result === 3
  return new Set([x, "a", undefined]).size;
}

export function needsPositive(x: number, n: null): null {
  //@ verify
  //@ requires x > 0
  return n;
}

export function checkedNullCallSize(x: number, s: string | undefined, n: null): number {
  //@ verify
  //@ requires x > 0
  //@ ensures s === undefined ==> \result === 2
  //@ ensures s !== undefined ==> \result === 3
  return new Set([s, needsPositive(x, n), undefined]).size;
}

export function keyofRowSize(): number {
  //@ verify
  //@ ensures \result === 1
  return new Set<keyof Row>(["a", "a"]).size;
}
