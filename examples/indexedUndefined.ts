// `xs[i] === undefined` asks whether `i` is out of bounds when no element can be
// `undefined`, so the guard proves the bounds of the reads after it.

export function valueAt(xs: number[], i: number, fallback: number): number {
  //@ verify
  //@ ensures 0 <= i && i < xs.length ==> \result === xs[i]
  //@ ensures i < 0 || i >= xs.length ==> \result === fallback
  if (xs[i] === undefined) return fallback;
  return xs[i];
}

export function isEmpty(s: string): boolean {
  //@ verify
  //@ ensures \result === (s.length === 0)
  return s[0] == null;
}

// `null` elements stay distinct from an out-of-bounds read.
export function hasSlot(slots: (number | null)[], i: number): boolean {
  //@ verify
  //@ ensures \result === (0 <= i && i < slots.length)
  return slots[i] !== undefined;
}
