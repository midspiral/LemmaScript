/**
 * Function calls inside `while` loop conditions (#465):
 *   1. Pure without `requires` — inlined as `Pure.<fn>` on Lean (no `break` / `done_with`).
 *   2. Pure with `requires` — lifted via `method` in `while true` + `break` on Lean so
 *      preconditions are checked on every iteration (preserving `&&` short-circuiting).
 *   3. Non-pure method — lifted via `method` in `while true` + `break`.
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

export type Predicate = (k: number) => boolean;

// Shadowing parameter typed via a function alias must call the parameter, not `Pure.small`.
export function countShadowedCallback(small: Predicate): number {
  //@ ensures 0 <= \result && \result <= 3
  //@ ensures !small(0) ==> \result === 0
  let k = 0;
  while (k < 3 && small(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ invariant !small(0) ==> k === 0
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

// Short-circuiting `||` and `??` with precondition-bearing fallback calls.
export function fallbackEmpty(s: string): string {
  //@ requires s.length === 0
  //@ ensures \result === "x"
  let out = s;
  out = "x";
  return out;
}

export function guardedStringFallback(s: string): boolean {
  //@ ensures \result === (s === "" || s === "x")
  return (s || fallbackEmpty(s)) === "x";
}

export function fallbackNullish(x: string | null | undefined): string {
  //@ requires x === null || x === undefined
  //@ ensures \result === "x"
  let out = "x";
  out = "x";
  return out;
}

export function guardedNullishFallback(x: string | null | undefined): boolean {
  //@ ensures \result === (x === null || x === undefined || x === "x")
  return (x ?? fallbackNullish(x)) === "x";
}

// Helper containing `//@ assert` falls back to a method in Dafny (not a function).
export function keepWithAssert(k: number): boolean {
  //@ requires k >= 0
  //@ ensures \result === (k < 3)
  //@ assert k >= 0
  return k < 3;
}

export function countAssertHelper(): number {
  //@ ensures \result === 3
  let k = 0;
  while (keepWithAssert(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}

// Non-pure method under `.length` in a `while` guard must lift in both backends.
export function lettersMethod(k: number): string {
  //@ requires k >= 0
  //@ ensures (\result.length > 0) === (k < 3)
  let s = "";
  if (k < 3) {
    s = "a";
  }
  return s;
}

export function countMethodLength(): number {
  //@ ensures \result === 3
  let k = 0;
  while (lettersMethod(k).length > 0) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    //@ done_with k === 3
    k = k + 1;
  }
  return k;
}

// Narrowed `Array.isArray` ternary in a `while` guard must only lift inside the array branch.
export function loopArrayOrString(x: number[] | string, start: number): number {
  //@ requires Array.isArray(x) ==> 0 <= start && start <= 3
  //@ ensures !Array.isArray(x) ==> \result === start
  let n = start;
  while (Array.isArray(x) ? stepNeeded(n) : false) {
    //@ invariant Array.isArray(x) ==> 0 <= n && n <= 3
    //@ invariant !Array.isArray(x) ==> n === start
    //@ decreases 3 - n
    //@ done_with true
    n = n + 1;
  }
  return n;
}
