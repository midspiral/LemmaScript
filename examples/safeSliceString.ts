//@ backend dafny
//@ option safe-slice true

// `safe-slice` applies JS-clamping semantics to `string.slice(lo)` and
// `string.slice(lo, hi)` (including negative and out-of-bounds indices),
// matching `array.slice(...)`.

export function tailAfterPrefix(s: string): string {
  //@ verify
  //@ ensures s.length <= 2 ==> \result === ""
  //@ ensures s.length > 2 ==> \result.length === s.length - 2
  return s.slice(2);
}

export function stripTrailingSlash(s: string): string {
  //@ verify
  //@ ensures s.endsWith("/") ==> \result.length === s.length - 1
  //@ ensures !s.endsWith("/") ==> \result === s
  return s.endsWith("/") ? s.slice(0, -1) : s;
}

export function clampedWindow(s: string, lo: number, hi: number): string {
  //@ verify
  //@ ensures \result.length <= s.length
  return s.slice(lo, hi);
}
