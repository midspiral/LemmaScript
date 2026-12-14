class Counter {
  n = 0;
  get next(): number { return ++this.n; }
  set reset(value: number) { this.n = value; }
}

//@ ensures \result === c.n
export function readCounter(c: Counter): number {
  return c.n;
}

//@ ensures \result === value
export function updateCounter(c: Counter, value: number): number {
  c.n = value;
  return c.n;
}

interface Reading {
  n: number;
  get next(): number;
}

//@ ensures \result.n === n
export function makeReading(n: number): Reading {
  return { n, get next() { return this.n + 1; } };
}

//@ ensures \result === n
export function readConstructed(n: number): number {
  const reading = makeReading(n);
  return reading.n;
}
