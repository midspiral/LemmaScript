/** Runtime helpers for the cross-file lifted spec helper example (#307). */

export function isPos(n: number): boolean {
  return n > 0;
}

export function double(x: number): number {
  return x + x;
}

export function bump(n: number): number {
  //@ requires n >= 0
  //@ ensures isPos(\result)
  return n + 1;
}

export function twice(x: number): number {
  //@ ensures \result === double(x)
  return x * 2;
}

function elemOk(n: number): boolean {
  return n >= 0;
}

/** Non-leaf predicate preserved as opaque when imported by the caller. */
export function wellFormed(xs: number[]): boolean {
  //@ decreases xs.length
  if (xs.length === 0) return true;
  return elemOk(xs[0]) && wellFormed(xs.slice(1));
}

export function initialSeq(): number[] {
  //@ ensures wellFormed(\result)
  //@ ensures \result.length === 0
  return [];
}

export function appendSeq(xs: number[], x: number): number[] {
  //@ requires wellFormed(xs)
  //@ requires x >= 0
  //@ ensures wellFormed(\result)
  //@ ensures \result.length === xs.length + 1
  return [...xs, x];
}
