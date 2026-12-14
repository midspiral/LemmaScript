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

// Computed bindings apply the same lazy default before constructing rest.
export function mapDefault(map: Record<string, number>, key: string): number {
  //@ ensures map[key] === undefined ==> \result === 10
  //@ ensures map[key] !== undefined ==> \result === map[key]
  const { [key]: value = checkedDefault(map[key] === undefined), ...rest } = map;
  //@ assert !(key in rest)
  return value;
}

// Both reads use the original map, even when the selected keys are equal.
export function mapDependentDefault(map: Record<string, number>, first: string, second: string): number {
  //@ ensures map[second] !== undefined ==> \result === map[second]
  //@ ensures map[second] === undefined && map[first] !== undefined ==> \result === map[first] + 1
  //@ ensures map[second] === undefined && map[first] === undefined ==> \result === 11
  const { [first]: a = 10, [second]: b = a + 1, ...rest } = map;
  //@ assert !(first in rest) && !(second in rest)
  return b;
}

// A computed record property does not change how neighboring fields are read.
export function mixedRecordDefaults(options: Options): number {
  //@ ensures \result === (options.limit === undefined ? 10 : options.limit) + (options.next === undefined ? 20 : options.next)
  const { ["limit"]: value = 10, next = 20 } = options;
  return value + next;
}

export function numericMapDefaults(map: Record<number, number>, key: number): number {
  //@ ensures \result === (map[0] === undefined ? 10 : map[0]) + (map[key] === undefined ? 1 : map[key])
  const { 0: first = 10, [key]: value = 1, ...rest } = map;
  //@ assert !(0 in rest) && !(key in rest)
  return first + value;
}

export function stringMapNumericDefault(map: Record<string, number>): number {
  //@ ensures \result === (map["0"] === undefined ? 10 : map["0"])
  const { 0: value = 10 } = map;
  return value;
}

export function selectedValue(map: Record<string, number>, key: string): number | undefined {
  //@ ensures \result === map[key]
  const { [key]: value, ...rest } = map;
  return value;
}

export function specSelectedValue(map: Record<string, number>, key: string): Record<string, number> {
  //@ ensures !(key in \result)
  const { [key]: value, ...rest } = map;
  //@ assert value === map[key]
  return rest;
}
