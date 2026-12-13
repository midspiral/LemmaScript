/** Implementation contracts apply to both overloads, regardless of parameter names. */
export function echo(n: number): number;
export function echo(s: string): string;
export function echo(value: number | string): number | string {
  //@ ensures \result === value
  return value;
}

export interface Item { id: number }

export function identity<T>(value: T): T;
export function identity(value: boolean): boolean;
export function identity<T>(value: T): T {
  //@ ensures \result === value
  return value;
}
