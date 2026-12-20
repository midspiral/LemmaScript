//@ backend dafny

type Enforce = "pre" | "post" | "normal";

interface Plugin {
  name: string;
  enforce: Enforce;
}

/**
 * Partition an array of optional plugins into [pre, normal, post] buckets using
 * a statement-bodied `.forEach()` callback with early `return;` and outer-array
 * mutations.
 */
//@ ensures \result.length === 3
//@ ensures forall(i, 0 <= i && i < \result[0].length ==> \result[0][i].enforce === "pre")
//@ ensures forall(i, 0 <= i && i < \result[1].length ==> \result[1][i].enforce === "normal")
//@ ensures forall(i, 0 <= i && i < \result[2].length ==> \result[2][i].enforce === "post")
//@ ensures \result[0].length + \result[1].length + \result[2].length <= plugins.length
export function partitionPlugins(
  plugins: (Plugin | undefined)[],
): [Plugin[], Plugin[], Plugin[]] {
  const pre: Plugin[] = [];
  const normal: Plugin[] = [];
  const post: Plugin[] = [];
  plugins.forEach((p) => {
    //@ invariant forall(i, 0 <= i && i < pre.length ==> pre[i].enforce === "pre")
    //@ invariant forall(i, 0 <= i && i < normal.length ==> normal[i].enforce === "normal")
    //@ invariant forall(i, 0 <= i && i < post.length ==> post[i].enforce === "post")
    //@ invariant pre.length + normal.length + post.length <= _p_idx
    if (!p) return;
    if (p.enforce === "pre") {
      pre.push(p);
    } else if (p.enforce === "post") {
      post.push(p);
    } else {
      normal.push(p);
    }
  });
  return [pre, normal, post];
}

/**
 * Collect indices of non-negative entries using 2-argument `.forEach((x, idx) => ...)`.
 */
//@ ensures forall(j, 0 <= j && j < \result.length ==> 0 <= \result[j] && \result[j] < xs.length && xs[\result[j]] >= 0)
//@ ensures \result.length <= xs.length
export function nonNegativeIndices(xs: number[]): number[] {
  const out: number[] = [];
  xs.forEach((x, idx) => {
    //@ invariant forall(j, 0 <= j && j < out.length ==> 0 <= out[j] && out[j] < _x_idx && xs[out[j]] >= 0)
    //@ invariant out.length <= _x_idx
    if (x >= 0) {
      out.push(idx);
    }
  });
  return out;
}

/**
 * Copy all elements via an expression-bodied `.forEach(x => out.push(x))`.
 */
//@ ensures \result.length === xs.length
//@ ensures forall(i, 0 <= i && i < xs.length ==> \result[i] === xs[i])
export function copyWithForEach(xs: number[]): number[] {
  const out: number[] = [];
  //@ invariant out.length === _x_idx
  //@ invariant forall(i, 0 <= i && i < _x_idx ==> out[i] === xs[i])
  xs.forEach((x) => out.push(x));
  return out;
}
