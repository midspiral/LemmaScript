//@ backend dafny
//@ option safe-slice true

// `safe-slice` applies JS-clamping semantics to `string.slice()` / `string.slice(lo)`
// / `string.slice(lo, hi)` (including negative and out-of-bounds indices),
// matching `array.slice(...)`.

export function copyString(s: string): string {
  //@ ensures \result === s
  return s.slice();
}

export function tailAfterPrefix(s: string): string {
  //@ ensures s.length <= 2 ==> \result === ""
  //@ ensures s.length > 2 ==> \result.length === s.length - 2 && s.endsWith(\result)
  return s.slice(2);
}

export function stripTrailingSlash(s: string): string {
  //@ ensures s.endsWith("/") ==> \result + "/" === s
  //@ ensures !s.endsWith("/") ==> \result === s
  return s.endsWith("/") ? s.slice(0, -1) : s;
}

export function sliceNegativeStart(): string {
  //@ ensures \result === "bc"
  return "abc".slice(-2);
}

export function sliceNegativeBounds(): string {
  //@ ensures \result === "bc"
  return "abcd".slice(-3, -1);
}

export function slicePastEnd(): string {
  //@ ensures \result === ""
  return "ab".slice(5);
}

export function sliceInvertedBounds(): string {
  //@ ensures \result === ""
  return "abcd".slice(3, 1);
}
