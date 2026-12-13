/**
 * String scanning with positioned `indexOf` and `charCodeAt` (#480).
 * Both the Dafny and Lean backends support jumping to the next candidate
 * position without slicing the string at every step.
 */

export function nextAt(s: string, c: string, from: number): number {
  //@ requires c.length > 0
  //@ ensures \result === -1 || (0 <= \result && \result < s.length && s.charCodeAt(\result) === c.charCodeAt(0))
  return s.indexOf(c, from);
}

export function codeAt(s: string, i: number): number {
  //@ requires 0 <= i && i < s.length
  //@ ensures \result >= 0
  return s.charCodeAt(i);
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
