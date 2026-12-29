/**
 * String scanning with positioned `indexOf` and `charCodeAt` (#480).
 * Both the Dafny and Lean backends support jumping to the next candidate
 * position without slicing the string at every step, and reading scalar codes.
 */

export function nextAt(s: string, c: string, from: number): number {
  //@ requires c.length > 0
  //@ ensures \result === -1 || (0 <= \result && \result + c.length <= s.length && s.slice(\result, \result + c.length) === c)
  return s.indexOf(c, from);
}

export function countOccurrences(s: string, c: string): number {
  //@ requires c.length > 0
  //@ ensures \result >= 0 && \result <= s.length
  const n: number = s.length;
  let pos = 0;
  let count = 0;
  while (pos < n) {
    //@ invariant 0 <= pos && pos <= n
    //@ invariant 0 <= count && count <= pos
    //@ done_with 0 <= count && count <= n
    //@ decreases (n - pos).toNat
    const found = s.indexOf(c, pos);
    if (found < 0) {
      break;
    }
    count = count + 1;
    pos = found + 1;
  }
  return count;
}

export function codeAt(s: string, i: number): number {
  //@ requires 0 <= i && i < s.length
  //@ ensures 0 <= \result && \result <= 1114111
  return s.charCodeAt(i);
}

export function firstMatchCode(s: string, c: string, from: number): number {
  //@ requires c.length > 0
  //@ ensures \result === -1 || \result === c.charCodeAt(0)
  const found = s.indexOf(c, from);
  if (found < 0) {
    return -1;
  }
  return s.charCodeAt(found);
}
