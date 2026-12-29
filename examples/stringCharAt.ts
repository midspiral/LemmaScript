//@ backend dafny

// `string.charAt(i)` lowers to total JS semantics (`[s[i]]` in bounds, `""` out of bounds).

export function firstChar(s: string): string {
  //@ verify
  //@ ensures \result === s.charAt(0)
  //@ ensures s.length === 0 ==> \result === ""
  //@ ensures s.length > 0 ==> \result === s[0]
  return s.charAt(0);
}

export function lastNthChar(str: string, n: number): string {
  //@ verify
  //@ requires 0 <= n && n < str.length
  //@ ensures \result === str[str.length - 1 - n]
  return str.charAt(str.length - 1 - n);
}

export function charAtOutOfBounds(s: string, i: number): string {
  //@ verify
  //@ requires i < 0 || i >= s.length
  //@ ensures \result === ""
  return s.charAt(i);
}

export function commonSuffixLen(a: string, b: string): number {
  //@ verify
  //@ ensures 0 <= \result && \result <= Math.min(a.length, b.length)
  //@ ensures a.slice(a.length - \result) === b.slice(b.length - \result)
  //@ ensures \result === a.length || \result === b.length || a[a.length - 1 - \result] !== b[b.length - 1 - \result]
  let numEqual = 0;
  const maxEqual = Math.min(a.length, b.length);
  while (
    numEqual < maxEqual &&
    a.charAt(a.length - 1 - numEqual) === b.charAt(b.length - 1 - numEqual)
  ) {
    //@ invariant 0 <= numEqual && numEqual <= maxEqual
    //@ invariant a.slice(a.length - numEqual) === b.slice(b.length - numEqual)
    //@ decreases maxEqual - numEqual
    numEqual += 1;
  }
  return numEqual;
}
