/**
 * Function calls inside `while` loop conditions (#465):
 *   1. Pure without `requires` — inlined as `Pure.<fn>` in Lean (no `break` / `done_with`).
 *   2. Pure with `requires` — lifted via `method` in `while true` + `break` in Lean so
 *      preconditions are checked on every iteration (preserving `&&` short-circuiting).
 *   3. Non-pure method — lifted in `while true` + `break` in both Lean and Dafny.
 */

//@ pure
export function small(k: number): boolean {
  return k < 3;
}

export function countPure(): number {
  //@ ensures \result === 3
  let k = 0;
  while (small(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

//@ pure
export function isA(ch: string): boolean {
  return ch === "a";
}

export function scanPureA(s: string): number {
  //@ ensures 0 <= \result && \result <= s.length
  let e = 0;
  while (e < s.length && isA(s.slice(e, e + 1))) {
    //@ invariant 0 <= e && e <= s.length
    //@ decreases s.length - e
    e = e + 1;
  }
  return e;
}

//@ pure
export function isSmallNonNeg(k: number): boolean {
  //@ requires k >= 0
  //@ ensures \result === (k < 3)
  return k < 3;
}

export function countPureRequires(): number {
  //@ ensures \result === 3
  let k = 0;
  while (isSmallNonNeg(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}

//@ pure
export function isCharA(ch: string): boolean {
  //@ requires ch.length === 1
  //@ ensures \result === (ch === "a")
  return ch === "a";
}

export function scanCheckedA(s: string): number {
  //@ ensures 0 <= \result && \result <= s.length
  let e = 0;
  while (e < s.length && isCharA(s.slice(e, e + 1))) {
    //@ invariant 0 <= e && e <= s.length
    //@ decreases s.length - e
    //@ done_with true
    e = e + 1;
  }
  return e;
}

// Local mutation makes stepNeeded a method in both Lean and Dafny.
export function stepNeeded(k: number): boolean {
  //@ requires k >= 0
  //@ ensures \result === (k < 3)
  let remaining = 3 - k;
  if (remaining < 0) {
    remaining = 0;
  }
  return remaining > 0;
}

export function countImpure(): number {
  //@ ensures \result === 3
  let k = 0;
  while (stepNeeded(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}
