// `for...in` over an array enumerates index strings ("0", "1", ...), not elements.

export function joinKeys(arr: string[]): string {
  //@ verify
  //@ requires arr.length === 2
  //@ ensures \result === "01"
  let out = "";
  for (const k in arr) {
    //@ invariant _k_idx === 0 ==> out === ""
    //@ invariant _k_idx === 1 ==> out === "0"
    //@ invariant _k_idx === 2 ==> out === "01"
    out = out + k;
  }
  return out;
}

export function countKeys(arr: readonly number[]): number {
  //@ verify
  //@ ensures \result === arr.length
  let n = 0;
  for (const k in arr) {
    //@ invariant n === _k_idx
    n = n + 1;
  }
  return n;
}

export function hasKeys(r: Record<string, number>): boolean {
  //@ verify
  //@ ensures \result ==> exists(k: string, k in r)
  for (const k in r) {
    //@ assert k in r
    return true;
  }
  return false;
}

export function markedLength(r: Record<string, number>): number {
  //@ verify
  //@ ensures \result >= 0
  let n = 0;
  for (let k in r) {
    //@ invariant n >= 0
    k = k + "!";
    n = n + k.length;
  }
  return n;
}
