//@ backend dafny

/**
 * `//@ pure` functions with loops emit as Dafny `function by method`
 * delegating to a `<name>_fun_spec` stub, plus a companion `<name>_ensures`
 * lemma carrying their `//@ requires` and `//@ ensures` clauses.
 *
 * - `countPositive`: iterative `//@ pure` counter with `0 <= \result <= xs.length`.
 * - `sumPositiveFrom`: iterative `//@ pure` accumulator with both `//@ requires`
 *   and `//@ ensures` carried onto its companion lemma.
 * - `nonPositiveCount`: stays pure because `countPositive` is `//@ pure`, and
 *   discharges its own ensures lemma by calling `countPositive_ensures`.
 */

export function countPositive(xs: number[]): number {
  //@ verify
  //@ pure
  //@ ensures \result >= 0
  //@ ensures \result <= xs.length
  let n = 0;
  for (const x of xs) {
    if (x > 0) n = n + 1;
  }
  return n;
}

export function sumPositiveFrom(xs: number[], base: number): number {
  //@ verify
  //@ pure
  //@ requires base >= 0
  //@ ensures \result >= base
  let total = base;
  for (const x of xs) {
    if (x > 0) total = total + x;
  }
  return total;
}

export function nonPositiveCount(xs: number[]): number {
  //@ verify
  //@ ensures \result >= 0
  //@ ensures \result <= xs.length
  //@ ensures \result + countPositive(xs) === xs.length
  return xs.length - countPositive(xs);
}
