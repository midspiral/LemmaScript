/**
 * Spreading `new Set(xs)` into an array deduplicates elements while preserving
 * JavaScript insertion order (first occurrence wins) on both backends:
 * Dafny `SeqDistinct(xs)` and Lean `xs.toList.eraseDups.toArray`.
 */

export function distinct(xs: number[]): number[] {
  //@ ensures \result.length <= xs.length
  return [...new Set(xs)];
}

export function distinctSample(): number[] {
  //@ ensures \result.length === 2 && \result[0] === 2 && \result[1] === 1
  return distinct([2, 1, 2]);
}
