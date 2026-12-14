interface Options {
  limit?: number;
  next?: number;
}

interface NullableOptions {
  limit?: number | null;
}

// Missing values use the default; present values, including zero, are preserved.
export function readLimit(options: Options): number {
  //@ ensures options.limit === undefined ==> \result === 10
  //@ ensures options.limit !== undefined ==> \result === options.limit
  const { limit = 10 } = options;
  return limit;
}

// A renamed binding still preserves null, even when undefined is also possible.
export function nullableLimit(options: NullableOptions): number | null {
  //@ ensures options.limit === undefined ==> \result === 10
  //@ ensures options.limit === null ==> \result === null
  //@ ensures options.limit != null ==> \result === options.limit
  const { limit: result = 10 } = options;
  return result;
}

// Later defaults can use earlier initialized bindings.
export function dependentDefault(options: Options): number {
  //@ ensures options.next !== undefined ==> \result === options.next
  //@ ensures options.next === undefined && options.limit !== undefined ==> \result === options.limit + 1
  //@ ensures options.next === undefined && options.limit === undefined ==> \result === 11
  const { limit = 10, next = limit + 1 } = options;
  return next;
}

export function checkedDefault(enabled: boolean): number {
  //@ requires enabled
  //@ ensures \result === 10
  if (!enabled) throw new Error("unselected default");
  let value = 0;
  value += 10;
  return value;
}

// The default's precondition holds only in the branch where it is evaluated.
export function lazyDefault(options: NullableOptions): number | null {
  //@ ensures options.limit === undefined ==> \result === 10
  //@ ensures options.limit === null ==> \result === null
  //@ ensures options.limit != null ==> \result === options.limit
  const { limit = checkedDefault(options.limit === undefined) } = options;
  return limit;
}

// Plain optional fields use Option matches rather than Nullish conditionals.
export function lazyOptionalDefault(options: Options): number {
  //@ ensures options.limit === undefined ==> \result === 10
  //@ ensures options.limit !== undefined ==> \result === options.limit
  const { limit = checkedDefault(options.limit === undefined) } = options;
  return limit;
}

// A call in the present arm must retain access to the unwrapped value.
export function checkedPresent(value: number | undefined): number | undefined {
  //@ requires value === undefined || value >= 0
  //@ ensures value === undefined ==> \result === undefined
  //@ ensures value !== undefined ==> \result === 10
  return value === undefined ? undefined : checkedDefault(value >= 0);
}

// Coalescing uses the same optional-match lowering, including call classification.
export function coalesceDefault(options: Options): number {
  //@ ensures options.limit === undefined ==> \result === 10
  //@ ensures options.limit !== undefined ==> \result === options.limit
  return options.limit ?? checkedDefault(options.limit === undefined);
}
