/**
 * Top-level functions colliding with Lean Prelude names (#561).
 *
 * Each generated Lean module lives inside `namespace LS.<mod>`, so user
 * declarations named `id`, `min`, `max`, `pure`, `get`, etc. do not collide
 * with Lean Prelude definitions or Velvet internals.
 */

//@ pure
//@ ensures \result === x
export function id(x: string): string {
  return x;
}

//@ pure
//@ ensures \result <= a && \result <= b
//@ ensures \result === a || \result === b
export function min(a: number, b: number): number {
  return a <= b ? a : b;
}

//@ pure
//@ ensures \result >= a && \result >= b
//@ ensures \result === a || \result === b
export function max(a: number, b: number): number {
  return a >= b ? a : b;
}

//@ pure
//@ ensures \result === x
export function pure(x: number): number {
  return x;
}

//@ pure
//@ ensures \result === x
export function get(x: number): number {
  return x;
}

//@ pure
export function clampPure(x: number, lo: number, hi: number): number {
  //@ requires lo <= hi
  //@ ensures \result >= lo && \result <= hi
  const low = max(x, lo);
  return min(low, hi);
}

export function clampImpure(x: number, lo: number, hi: number): number {
  //@ requires lo <= hi
  //@ ensures \result >= lo && \result <= hi
  let out = x;
  out = max(out, lo);
  out = min(out, hi);
  return out;
}

export function noop(flag: boolean): void {
  if (flag) {
  }
}
