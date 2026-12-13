import { echo, identity, Item } from "./support/overloadHelpers.js";

export function useOverloads(n: number): number {
  //@ ensures \result === n + 3
  return echo(n) + echo("abc").length;
}

export function preserveId<T extends Item>(item: T): number {
  //@ ensures \result === item.id
  return identity(item).id;
}
