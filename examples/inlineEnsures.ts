//@ backend dafny

/**
 * Opt-in checked inline `ensures` on locally defined pure functions (`//@ inline-ensures`).
 *
 * By default (`pure-ensures: "lemma"`), a pure function's `//@ ensures` emits a
 * companion `<fn>_ensures` lemma. Callers whose body or signature depends on the
 * postcondition cannot invoke a lemma before their body is reached.
 *
 * Marking `hasRectShape` with `//@ inline-ensures` emits its checked postcondition
 * directly on `function hasRectShape` (omitting `hasRectShape_ensures`), so Dafny
 * verifies the recursive predicate inline, `readCell` proves `mat[r][c]` in bounds,
 * and `downstreamSig` in `inlineEnsures.dfy` is well-formed and verifies.
 */

//@ verify
//@ inline-ensures
//@ decreases mat.length - r
//@ ensures 0 <= r && 0 <= cols ==> \result === forall(i: int, r <= i && i < mat.length ==> mat[i].length === cols)
export function hasRectShape(mat: number[][], cols: number, r: number): boolean {
  if (r < 0 || r >= mat.length) return true;
  if (mat[r].length !== cols) return false;
  return hasRectShape(mat, cols, r + 1);
}

//@ verify
//@ requires 0 <= r && r < mat.length && 0 <= c && c < cols && hasRectShape(mat, cols, 0)
export function readCell(mat: number[][], cols: number, r: number, c: number): number {
  return mat[r][c];
}
