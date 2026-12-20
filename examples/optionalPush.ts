/**
 * Mutating a narrowed optional (`arr.push(v)`, nested `b.items.push(v)`) copies
 * the match binder into a mutable local before writing back through `Option.Some`,
 * so match pattern binders are never assigned directly.
 */

export interface Box {
  items?: number[];
}

export function readOnlyOpt(arr?: number[]): number {
  //@ ensures arr !== undefined ==> \result === arr.length
  //@ ensures arr === undefined ==> \result === 0
  let n = 0;
  if (arr !== undefined) {
    n = arr.length;
  }
  return n;
}

export function pushOpt(arr?: number[]): number {
  //@ ensures arr !== undefined ==> \result === arr.length + 1
  //@ ensures arr === undefined ==> \result === 0
  if (arr !== undefined) {
    arr.push(9);
  }
  return arr !== undefined ? arr.length : 0;
}

export function pushNestedOpt(b?: Box): number {
  //@ ensures b !== undefined && b.items !== undefined ==> \result === b.items.length + 1
  //@ ensures b === undefined || b.items === undefined ==> \result === 0
  if (b !== undefined) {
    if (b.items !== undefined) {
      b.items.push(9);
    }
  }
  return b !== undefined && b.items !== undefined ? b.items.length : 0;
}
