import { echo } from "./support/overloadHelpers.js";

export function useOverloads(n: number): number {
  //@ ensures \result === n + 3
  return echo(n) + echo("abc").length;
}
