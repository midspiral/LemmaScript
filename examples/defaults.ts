// Default parameter values and destructuring defaults (#436).
//
// In JavaScript, default initializers trigger only on `undefined` (or
// out-of-bounds for arrays), never on `null`. Parameter defaults lower to
// leading immutable bindings so pure functions remain pure, chained defaults
// see earlier defaulted values, and specs still refer to the input parameter.

interface Cfg {
  limit?: number;
}

interface NullCfg {
  limit?: number | null;
}

interface PairCfg {
  a?: number;
  b?: number;
}

//@ verify
function withDefault(x: number | undefined = 10): number {
  return x ?? 0;
}

//@ verify
//@ ensures \result === 10
export function defaultParamUndefined(): number {
  return withDefault(undefined);
}

//@ verify
//@ ensures \result === 10
export function defaultParamOmitted(): number {
  return withDefault();
}

//@ verify
//@ ensures \result === 7
export function defaultParamProvided(): number {
  return withDefault(7);
}

//@ verify
function scale(x: number = 10, factor = 2): number {
  return x * factor;
}

//@ verify
//@ ensures \result === 20
export function scaleDefaults(): number {
  return scale();
}

//@ verify
//@ ensures \result === 30
export function scalePartial(): number {
  return scale(undefined, 3);
}

//@ verify
function chainedDefault(a: number = 1, b: number = a + 10): number {
  return a + b;
}

//@ verify
//@ ensures \result === 12
export function chainedDefaultOmitted(): number {
  return chainedDefault();
}

//@ verify
//@ ensures \result === 20
export function chainedDefaultFirstProvided(): number {
  return chainedDefault(5);
}

//@ verify
function keepNullParam(x: number | null | undefined = 10): number | null {
  return x;
}

//@ verify
//@ ensures \result === null
export function nullParamPreserved(): number | null {
  return keepNullParam(null);
}

//@ verify
//@ ensures \result === 10
export function undefParamReplaced(): number | null {
  return keepNullParam(undefined);
}

//@ verify
//@ ensures x === undefined ==> \result === 11
//@ ensures x !== undefined ==> \result === x + 1
export function mutatedDefaultParam(x: number = 10): number {
  x = x + 1;
  return x;
}

//@ verify
//@ ensures limit === undefined ==> \result === 10
//@ ensures limit !== undefined ==> \result === limit
export function destructuredParam({ limit = 10 }: Cfg): number {
  return limit;
}

//@ verify
//@ ensures c.limit === undefined ==> \result === 10
//@ ensures c.limit !== undefined ==> \result === c.limit
export function readLimit(c: Cfg): number {
  const { limit = 10 } = c;
  return limit;
}

//@ verify
//@ ensures c.limit === undefined ==> \result === 10
//@ ensures c.limit === null ==> \result === null
export function readNullishLimit(c: NullCfg): number | null {
  const { limit = 10 } = c;
  return limit;
}

//@ verify
//@ requires c.a === undefined && c.b === undefined
//@ ensures \result === 4
export function readChainedProps(c: PairCfg): number {
  const { a = 1, b = a + 2 } = c;
  return a + b;
}

//@ verify
//@ ensures xs.length === 0 ==> \result === 42
//@ ensures xs.length > 0 ==> \result === xs[0]
export function readFirstDefault(xs: number[]): number {
  const [first = 42] = xs;
  return first;
}

//@ verify
//@ ensures xs.length === 0 ==> \result === 42
//@ ensures xs.length > 0 && xs[0] === undefined ==> \result === 42
export function readOptElemDefault(xs: (number | undefined)[]): number {
  const [first = 42] = xs;
  return first;
}

//@ verify
//@ ensures xs.length === 0 ==> \result === 42
//@ ensures xs.length > 0 && xs[0] === null ==> \result === null
export function readNullableElemDefault(xs: (number | null)[]): number | null {
  const [first = 42] = xs;
  return first;
}

//@ verify
//@ ensures xs.length === 0 ==> \result === 42
//@ ensures xs.length > 0 && xs[0] === undefined ==> \result === 42
//@ ensures xs.length > 0 && xs[0] === null ==> \result === null
export function readNullishElemDefault(xs: (number | null | undefined)[]): number | null {
  const [first = 42] = xs;
  return first;
}

//@ verify
//@ requires pair[0] === undefined && pair[1] === null
//@ ensures \result === 10
export function readTupleDefault(pair: [number | undefined, number | null | undefined]): number {
  const [a = 10, b = 20] = pair;
  return b === null ? a : a + b;
}
