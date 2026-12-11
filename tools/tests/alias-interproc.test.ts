import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { checkModuleLiveAliases } from "../src/alias-check-pass.ts";

function checkAliases(tsText: string) {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile("/alias_interproc.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  return checkModuleLiveAliases(resolveModule(extractModule(sf)));
}

test("#467: rejects mutating an array stored inside another array or record", () => {
  const arrInArr = checkAliases(`
//@ ensures \\result === 0
export function nested(): number {
  const a: number[] = [];
  const b: number[][] = [a];
  a.push(1);
  return b[0].length;
}
`);
  assert.equal(arrInArr.length, 1);
  assert.equal(arrInArr[0]!.mutatedVar, "a");
  assert.equal(arrInArr[0]!.liveAlias, "b");

  const arrInRec = checkAliases(`
interface Box { items: number[] }
//@ ensures \\result === 0
export function boxed(): number {
  const a: number[] = [];
  const b: Box = { items: a };
  a.push(1);
  return b.items.length;
}
`);
  assert.equal(arrInRec.length, 1);
  assert.equal(arrInRec[0]!.mutatedVar, "a");
  assert.equal(arrInRec[0]!.liveAlias, "b");

  const pushedInArr = checkAliases(`
export function pushed(): number {
  const a: number[] = [];
  const b: number[][] = [];
  b.push(a);
  a.push(1);
  return b[0].length;
}
`);
  assert.equal(pushedInArr.length, 1);
  assert.equal(pushedInArr[0]!.mutatedVar, "a");
  assert.equal(pushedInArr[0]!.liveAlias, "b");

  // Outer mutation of `b` does not affect `a`, and dead-source `nestedPush` stays allowed.
  assert.equal(checkAliases(`
export function outerPush(): number {
  const a: number[] = [];
  const b: number[][] = [a];
  b.push([2]);
  return a.length + b.length;
}
`).length, 0);

  assert.equal(checkAliases(`
interface Bag { items: number[] }
export function pushItem(items: number[], v: number): number[] {
  const b: Bag = { items };
  b.items.push(v);
  return b.items;
}
`).length, 0);
});

test("#462: rejects mutating one mutable-ref parameter while another overlapping parameter is still read", () => {
  const pushConflict = checkAliases(`
//@ ensures \\result === 0
export function aliased(a: number[], b: number[]): number {
  const n = a.length;
  b.push(1);
  return a.length - n;
}
`);
  assert.equal(pushConflict.length, 1);
  assert.equal(pushConflict[0]!.mutatedVar, "b");
  assert.equal(pushConflict[0]!.liveAlias, "a");

  const elemConflict = checkAliases(`
//@ requires a.length > 0 && b.length > 0
//@ ensures \\result === 0
export function elem(a: number[], b: number[]): number {
  const before = a[0];
  b[0] = a[0] + 1;
  return a[0] - before;
}
`);
  assert.equal(elemConflict.length, 1);
  assert.equal(elemConflict[0]!.mutatedVar, "b");
  assert.equal(elemConflict[0]!.liveAlias, "a");

  // Cross-container overlap: `Box.items` could alias `a`.
  const crossContainer = checkAliases(`
interface Box { items: number[] }
export function cross(a: number[], b: Box): number {
  a.push(1);
  return b.items.length;
}
`);
  assert.equal(crossContainer.length, 1);

  // Positive controls: read-only two-array params, dead first param, and disjoint runtime types.
  assert.equal(checkAliases(`
export function readOnly(a: number[], b: number[]): number {
  return a.length + b.length;
}
export function deadFirst(a: number[], b: number[]): number {
  const n = a.length;
  b.push(n);
  return b.length;
}
export function disjointTypes(a: number[], m: Map<string, number>): number {
  a.push(1);
  return a.length + m.size;
}
`).length, 0);
});

test("#461: rejects mutating an argument in a callee while the caller still observes it or it is a module const", () => {
  const viaCall = checkAliases(`
function push1(a: number[]): void {
  a.push(1);
}

//@ ensures \\result === 0
export function viaCall(): number {
  const arr: number[] = [];
  push1(arr);
  return arr.length;
}
`);
  assert.equal(viaCall.length, 1);
  assert.equal(viaCall[0]!.mutatedVar, "arr");

  const transitive = checkAliases(`
function push1(a: number[]): void {
  a.push(1);
}
function wrap(a: number[]): void {
  push1(a);
}
export function caller(): number {
  const arr: number[] = [];
  wrap(arr);
  return arr.length;
}
`);
  assert.equal(transitive.length, 1);
  assert.equal(transitive[0]!.mutatedVar, "arr");

  const moduleConst = checkAliases(`
const log: number[] = [];

function push1(a: number[], n: number): void {
  a.push(n);
}

//@ ensures \\result === 0
export function record(n: number): number {
  push1(log, n);
  return log.length;
}
`);
  assert.equal(moduleConst.length, 1);
  assert.equal(moduleConst[0]!.mutatedVar, "log");

  const directConst = checkAliases(`
const log: number[] = [];
export function bad(): number {
  log.push(1);
  return log.length;
}
`);
  assert.equal(directConst.length, 1);
  assert.equal(directConst[0]!.mutatedVar, "log");

  // Alias returning out of a call (#461 follow-up comment).
  const viaRecord = checkAliases(`
export interface R {
  a: number[];
}

//@ ensures \\result.a.length === a.length
export function makeR(a: number[]): R {
  return { a };
}

//@ ensures \\result === 0
export function viaRecord(): number {
  const a: number[] = [];
  const r = makeR(a);
  a.push(1);
  return r.a.length;
}
`);
  assert.equal(viaRecord.length, 1);
  assert.equal(viaRecord[0]!.mutatedVar, "a");
  assert.equal(viaRecord[0]!.liveAlias, "r");

  // Direct identity alias returning out of a call.
  const viaId = checkAliases(`
export function id(a: number[]): number[] {
  return a;
}
export function caller(): number {
  const a: number[] = [];
  const b = id(a);
  b.push(1);
  return a.length;
}
`);
  assert.equal(viaId.length, 1);

  // Positive controls: cloned argument, dead-source call, and read-only returned container.
  assert.equal(checkAliases(`
interface R { a: number[] }
function push1(a: number[]): number[] {
  a.push(1);
  return a;
}
function makeR(a: number[]): R {
  return { a };
}
export function clonedArg(): number {
  const arr: number[] = [];
  const out = push1([...arr]);
  return arr.length + out.length;
}
export function deadMoveArg(): number[] {
  const arr: number[] = [];
  return push1(arr);
}
export function readOnlyReturned(): number {
  const a: number[] = [];
  const r = makeR(a);
  return r.a.length + a.length;
}
`).length, 0);
});

test("loop rebinding and fresh .map() outer-slot writes do not produce false alias conflicts", () => {
  // Loop-local fresh container stored into an outer accumulator across iterations (todo-domain pattern).
  assert.equal(checkAliases(`
interface Task { tags: Set<string> }
export function dropTag(tasks: Map<string, Task>, tag: string): Map<string, Task> {
  const result = new Map<string, Task>();
  for (const [tid, task] of tasks) {
    const newTags = new Set(task.tags);
    newTags.delete(tag);
    result.set(tid, { ...task, tags: newTags });
  }
  return result;
}
`).length, 0);

  // Fresh `.map()` outer-array element replacement does not falsely unite the new array with the input (nullableArray pattern).
  assert.equal(checkAliases(`
export function filterRows(rows: number[][]): number[][] {
  const copy: number[][] = rows.map(r => [...r]);
  let i = 0;
  while (i < rows.length) {
    const cur = copy[i];
    copy[i] = cur.filter(x => x > 0);
    i = i + 1;
  }
  return copy;
}
`).length, 0);

  // Reassigning a container variable detaches it from old containers, while surviving aliases stay tracked.
  assert.equal(checkAliases(`
export function reboundVar(): number {
  let a: number[] = [1];
  const b: number[][] = [a];
  a = [2];
  a.push(3);
  return b[0].length + a.length;
}
`).length, 0);

  assert.equal(checkAliases(`
export function survivingAliasAfterRebind(): number {
  let a: number[] = [1];
  const c = a;
  const b: number[][] = [a];
  a = [2];
  c.push(3);
  return b[0].length;
}
`).length, 1);
});
