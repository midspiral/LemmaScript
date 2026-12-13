/** Runtime helpers for the cross-file `//@ type nat` example (#469). */

//@ type nat
export type Count = number;

export function natId(n: number): number {
  //@ type n nat
  //@ type \result nat
  //@ ensures \result === n && \result >= 0
  return n;
}

//@ ensures \result === n && \result >= 0
export function countId(n: Count): Count {
  return n;
}
