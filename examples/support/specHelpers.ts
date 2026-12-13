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
