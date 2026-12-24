//@ backend dafny

// `string.at(i)` and `array.at(i)` support positive and negative indices,
// returning `Option<T>` (`undefined` when out of bounds).

export function withTrailingSlash(path: string): string {
  //@ verify
  //@ ensures \result.endsWith("/")
  //@ ensures path.endsWith("/") ==> \result === path
  //@ ensures !path.endsWith("/") ==> \result === path + "/"
  if (path.at(-1) !== "/") {
    return `${path}/`;
  }
  return path;
}

export function lastElement(xs: number[]): number | undefined {
  //@ verify
  //@ ensures xs.length === 0 ==> \result === undefined
  //@ ensures xs.length > 0 ==> \result === xs[xs.length - 1]
  return xs.at(-1);
}

export function outOfBoundsAt(xs: number[], i: number): number | undefined {
  //@ verify
  //@ requires i >= xs.length || i < -xs.length
  //@ ensures \result === undefined
  return xs.at(i);
}
