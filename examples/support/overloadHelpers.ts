/** Implementation contracts apply to both overloads, regardless of parameter names. */
export function echo(n: number): number;
export function echo(s: string): string;
export function echo(value: number | string): number | string {
  //@ ensures \result === value
  return value;
}
