interface KeyFields { a: number; b: number; b_: number }

export function readFirst(keys: ("a" | "b")[] | number, fields: KeyFields): number {
  //@ ensures \result === fields.a || \result === fields.b || \result === 0
  if (Array.isArray(keys) && keys.length > 0) return fields[keys[0]];
  return 0;
}

export function readSecond(keys: ("a" | "b_")[] | number, fields: KeyFields): number {
  //@ ensures \result === fields.a || \result === fields.b_ || \result === 0
  if (Array.isArray(keys) && keys.length > 0) return fields[keys[0]];
  return 0;
}

export function secondKeys(): ("a" | "b_")[] | number {
  return ["b_"];
}

export function countSecond(keys: ("a" | "b_")[] | number): number {
  return Array.isArray(keys) ? keys.length : keys;
}

export function useKeys(): number {
  //@ ensures \result === 2
  return countSecond(secondKeys()) + countSecond(["b_"]) + countSecond(0);
}
