/**
 * Pure function calls and shadowed aliased callbacks in `while` conditions (#465).
 *
 * Covers the three positive acceptance cases:
 *  1. Simple pure guard `while (small(k))` -> `while Pure.small k`, preserving
 *     the loop's exit fact `¬Pure.small k`.
 *  2. Compound `&&` guard `while (k < n && small(k))` -> `while k < n && Pure.small k`,
 *     preserving the exit fact `k = n ∨ ¬Pure.small k`.
 *  3. Shadowed callback typed through a function alias `small: Predicate` ->
 *     `while k < 3 && small k` (calls the parameter, not `Pure.small`).
 */

export type Predicate = (k: number) => boolean;

export function small(k: number): boolean {
  return k < 3;
}

export function countSmall(): number {
  //@ ensures \result === 3
  let k = 0;
  while (small(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

export function countBounded(n: number): number {
  //@ requires n >= 0
  //@ ensures \result >= 0 && \result <= n && (\result === n || !small(\result))
  let k = 0;
  while (k < n && small(k)) {
    //@ invariant 0 <= k && k <= n
    //@ decreases n - k
    k = k + 1;
  }
  return k;
}

export function countWithCallback(small: Predicate): number {
  //@ ensures \result >= 0 && \result <= 3 && (\result === 3 || !small(\result))
  let k = 0;
  while (k < 3 && small(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
