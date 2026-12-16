// Else-branch narrowing of bare vars from optional-chain guards
// in both ternary and `if` statements.
export interface Box {
  tag: number;
}

//@ ensures b !== undefined && b.tag === 1 ==> \result === 1
//@ ensures b === undefined || b.tag !== 1 ==> \result === 0
export function ternaryOptChainElse(b?: Box): number {
  return b?.tag !== 1 ? 0 : b.tag;
}

//@ ensures b !== undefined && b.tag === 1 ==> \result === 1
//@ ensures b === undefined || b.tag !== 1 ==> \result === 0
export function ifOptChainElse(b?: Box): number {
  if (b?.tag !== 1) {
    return 0;
  } else {
    return b.tag;
  }
}
