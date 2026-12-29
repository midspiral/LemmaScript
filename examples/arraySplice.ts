//@ backend dafny

type Order = "pre" | "normal" | "post";

interface Item {
  id: number;
  order: Order;
}

/**
 * Partition items into pre / normal / post zones in a single pass using
 * zero-delete `.splice(idx, 0, item)` insertions (three-cursor pattern).
 */
//@ ensures \result.length === items.length
//@ ensures forall(i, forall(j, 0 <= i && i < j && j < \result.length ==> !(\result[i].order === "post" && \result[j].order !== "post") && !(\result[i].order === "normal" && \result[j].order === "pre")))
export function sortByOrder(items: Item[]): Item[] {
  let pre = 0;
  let normal = 0;
  let post = 0;
  const sorted: Item[] = [];
  for (const item of items) {
    //@ invariant 0 <= pre && pre <= normal && normal <= post
    //@ invariant post === sorted.length && post === _item_idx
    //@ invariant forall(i, 0 <= i && i < pre ==> sorted[i].order === "pre")
    //@ invariant forall(i, pre <= i && i < normal ==> sorted[i].order === "normal")
    //@ invariant forall(i, normal <= i && i < post ==> sorted[i].order === "post")
    if (item.order === "pre") {
      sorted.splice(pre, 0, item);
      pre++;
      normal++;
      post++;
    } else if (item.order === "post") {
      sorted.splice(post, 0, item);
      post++;
    } else {
      sorted.splice(normal, 0, item);
      normal++;
      post++;
    }
  }
  return sorted;
}

/**
 * Remove a single element at `idx` and return both the removed slice and the
 * updated array.
 */
//@ requires 0 <= idx && idx < xs.length
//@ ensures \result.length === 2
//@ ensures \result[0].length === 1 && \result[0][0] === xs[idx]
//@ ensures \result[1].length === xs.length - 1
//@ ensures forall(i, 0 <= i && i < idx ==> \result[1][i] === xs[i])
//@ ensures forall(i, idx <= i && i < \result[1].length ==> \result[1][i] === xs[i + 1])
export function removeAt(xs: number[], idx: number): [number[], number[]] {
  const copy = xs.slice();
  const removed = copy.splice(idx, 1);
  return [removed, copy];
}

/**
 * Replace one element in place using `.splice(idx, 1, val)`.
 */
//@ requires 0 <= idx && idx < xs.length
//@ ensures \result.length === xs.length
//@ ensures \result[idx] === val
//@ ensures forall(i, 0 <= i && i < xs.length && i !== idx ==> \result[i] === xs[i])
export function replaceAt(xs: number[], idx: number, val: number): number[] {
  const copy = xs.slice();
  copy.splice(idx, 1, val);
  return copy;
}

/**
 * Truncate from `start` to end using 1-argument `.splice(start)`.
 */
//@ requires 0 <= start && start <= xs.length
//@ ensures \result.length === start
//@ ensures forall(i, 0 <= i && i < start ==> \result[i] === xs[i])
export function truncateAt(xs: number[], start: number): number[] {
  const copy = xs.slice();
  copy.splice(start);
  return copy;
}

/**
 * Return the removed slice directly via `return copy.splice(...)`.
 */
//@ requires 0 <= idx && idx < xs.length
//@ ensures \result.length === 1 && \result[0] === xs[idx]
export function extractAt(xs: number[], idx: number): number[] {
  const copy = xs.slice();
  return copy.splice(idx, 1);
}
