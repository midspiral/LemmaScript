// Contracts describe incoming arguments. Defaults execute on entry, in order.
export function basic(x: number | undefined = 10): number {
  //@ ensures x === undefined ==> \result === 10
  //@ ensures x !== undefined ==> \result === x
  return x ?? 0;
}

export function callDefaults(): number {
  //@ ensures \result === 20
  return basic() + basic(undefined) + basic(0);
}

export function dependent(x: number = 10, y: number = x + 1): number {
  //@ ensures x === undefined && y === undefined ==> \result === 11
  //@ ensures y !== undefined ==> \result === y
  return y;
}

export function nullable(x: number | null = 10): number | null {
  //@ ensures x === null ==> \result === null
  //@ ensures x === undefined ==> \result === 10
  return x;
}

interface Options { value: number }
export function objectDefault(o: Options = { value: 10 }): number {
  //@ ensures o === undefined ==> \result === 10
  return o.value;
}

export function checked(enabled: boolean): number {
  //@ requires enabled
  //@ ensures \result === 10
  if (!enabled) throw new Error("default called");
  let value = 10;
  return value;
}

// The precondition permits a present y even when checked's precondition is false.
export function lazy(x: number | undefined, y: number = checked(x === undefined)): number {
  //@ requires y !== undefined || x === undefined
  //@ ensures y === undefined ==> \result === 10
  //@ ensures y !== undefined ==> \result === y
  return y;
}

// Mutating the initialized binding must leave contracts about the input intact.
export function reassigned(x: number = 10): number {
  //@ ensures x === undefined ==> \result === 11
  //@ ensures x !== undefined ==> \result === x + 1
  x += 1;
  return x;
}

export function annotated(x: number = 10): number {
  //@ type x nat
  //@ type \result nat
  //@ ensures x === undefined ==> \result === 10
  //@ ensures x !== undefined ==> \result === x
  return x;
}

// A default need not remove undefined from the initialized binding's type.
export function stillOptional(x: number | undefined = undefined): number | undefined {
  //@ ensures x === undefined ==> \result === undefined
  return x;
}

export function beforeRequired(x: number = 10, y: number): number {
  //@ ensures x === undefined ==> \result === 10 + y
  return x + y;
}

export function hygiene(x: number = 10, x_2: number = x): number {
  //@ requires x === undefined && x_2 === undefined
  //@ ensures \result === 10
  //@ assert x === 10 && x_2 === 10
  return x_2;
}
