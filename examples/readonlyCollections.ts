/**
 * ReadonlySet<T> and ReadonlyMap<K, V> lower directly to Dafny's native
 * `set<T>` and `map<K, V>` without emitting datatypes for the default-library
 * interfaces, including under `javascript-utf16` + `dafny-library: local`.
 * Also exercises cloning via `new Set(readonlySet)` / `new Map(readonlyMap)`,
 * uninitialized `let` bindings, record/class fields, and `for..of` iteration.
 */

//@ backend dafny
//@ option string-semantics javascript-utf16
//@ option dafny-library local

export interface Item {
  id: number;
  label: string;
}

export interface Holder {
  tags: ReadonlySet<string>;
  scores: ReadonlyMap<string, number>;
}

export function hasName(names: ReadonlySet<string>, n: string): boolean {
  //@ verify
  //@ ensures \result === names.has(n)
  return names.has(n);
}

export function lookup(m: ReadonlyMap<string, number>, k: string): number | undefined {
  //@ verify
  return m.get(k);
}

export function hasItem(items: ReadonlySet<Item>, x: Item): boolean {
  //@ verify
  //@ ensures \result === items.has(x)
  return items.has(x);
}

export function checkHolder(h: Holder, k: string): boolean {
  //@ verify
  return h.tags.has(k) && h.scores.has(k);
}

export function cloneSet(names: ReadonlySet<string>, n: string): boolean {
  //@ verify
  //@ ensures \result === names.has(n)
  const copy = new Set(names);
  return copy.has(n);
}

export function cloneMap(m: ReadonlyMap<string, number>, k: string): boolean {
  //@ verify
  //@ ensures \result === m.has(k)
  const copy = new Map(m);
  return copy.has(k);
}

export function chooseMap(
  flag: boolean,
  a: ReadonlyMap<string, number>,
  b: ReadonlyMap<string, number>,
): number | undefined {
  //@ verify
  let chosen: ReadonlyMap<string, number>;
  if (flag) {
    chosen = a;
  } else {
    chosen = b;
  }
  return chosen.get("k");
}

export function chooseRecord(
  flag: boolean,
  a: Record<string, number>,
  b: Record<string, number>,
): number | undefined {
  //@ verify
  let chosen: Record<string, number>;
  if (flag) {
    chosen = a;
  } else {
    chosen = b;
  }
  return chosen["k"];
}

export function returnReadonly(names: ReadonlySet<string>): ReadonlySet<string> {
  //@ verify
  return names;
}

export function countSet(names: ReadonlySet<string>): number {
  //@ verify
  let n = 0;
  for (const _x of names) {
    n += 1;
  }
  return n;
}

export class Store {
  tags: ReadonlySet<string>;
  scores: ReadonlyMap<string, number>;
  constructor(tags: ReadonlySet<string>, scores: ReadonlyMap<string, number>) {
    this.tags = tags;
    this.scores = scores;
  }
  hasTag(t: string): boolean {
    //@ verify
    return this.tags.has(t);
  }
}
