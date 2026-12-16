import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { DEFAULT_OPTIONS, parseFileOptions, resolveOptions, type ExplicitOptions } from "../src/config.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { assertNoLiveAliasMutations } from "../src/alias-check-pass.ts";
import { narrowModule } from "../src/narrow.ts";
import { autoHavocModule } from "../src/autohavoc.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

const cli = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));
const loader = createRequire(import.meta.url).resolve("tsx");

function createSource(source: string, checkTypes = true) {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  const file = project.createSourceFile("/spreadCallArgs.ts", source);
  if (checkTypes) {
    const diagnostics = project.getPreEmitDiagnostics();
    assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  }
  return file;
}

function compileDafny(source: string, explicitConfig: ExplicitOptions = {}, checkTypes = true): string {
  const file = createSource(source, checkTypes);
  const fileOpts = parseFileOptions(source, "/spreadCallArgs.ts");
  const options = resolveOptions({ ...explicitConfig, ...fileOpts }, "/spreadCallArgs.ts");
  const resolved = assertNoLiveAliasMutations(resolveModule(extractModule(file, options)));
  const typed = autoHavocModule(narrowModule(resolved));
  const { typesFile, defFile } = transformModuleDafny(typed);
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(mod, "spreadCallArgs.ts", options);
}

function compileLean(source: string, explicitConfig: ExplicitOptions = {}): { types: string | null; def: string } {
  const file = createSource(source);
  const fileOpts = parseFileOptions(source, "/spreadCallArgs.ts");
  const options = resolveOptions({ ...explicitConfig, ...fileOpts }, "/spreadCallArgs.ts");
  const resolved = assertNoLiveAliasMutations(resolveModule(extractModule(file, options)));
  const typed = autoHavocModule(narrowModule(resolved));
  const { typesFile, defFile } = transformModuleLean(typed);
  resetLeanModule();
  const types = typesFile ? emitLeanFile(peepholeModule(typesFile, "lean")) : null;
  const def = emitLeanFile(peepholeModule(defFile, "lean"));
  return { types, def };
}

function verifyDafny(dfy: string): { status: number | null; output: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-spread-call-args-"));
  try {
    const file = join(dir, "test.dfy");
    writeFileSync(file, dfy, "utf8");
    const r = spawnSync("dafny", ["verify", "--unicode-char:true", "--allow-warnings=false", file], { encoding: "utf8" });
    return { status: r.status, output: (r.stdout ?? "") + (r.stderr ?? "") };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function runLsc(args: string[], cwd: string): { status: number | null; stdout: string; stderr: string } {
  const r = spawnSync(process.execPath, ["--import", loader, cli, ...args], { cwd, encoding: "utf8" });
  return { status: r.status, stdout: r.stdout ?? "", stderr: r.stderr ?? "" };
}

test("issue #481: lsc extract succeeds on spread call arguments and preserves contracts", () => {
  const dir = mkdtempSync(join(tmpdir(), "lsc-481-extract-"));
  try {
    const file = join(dir, "repro.ts");
    writeFileSync(file, String.raw`
function resolve(values: readonly string[]): string[] {
  return [...values];
}

export function appendAll(target: number[], additions: readonly number[]): void {
  target.push(...additions);
}

export function appendResolved(target: string[], values: readonly string[]): void {
  target.push(...resolve(values));
}

export function good(x: number): number {
  //@ contract Returns at least x.
  //@ ensures \result >= x
  return x + 1;
}
`, "utf8");

    const r = runLsc(["extract", file], dir);
    assert.equal(r.status, 0, r.stderr);
    const raw = JSON.parse(r.stdout);
    const fnNames = raw.functions.map((f: { name: string }) => f.name);
    assert.ok(fnNames.includes("appendAll"));
    assert.ok(fnNames.includes("appendResolved"));
    assert.ok(fnNames.includes("good"));
    const good = raw.functions.find((f: { name: string }) => f.name === "good");
    assert.deepEqual(good.contract, ["Returns at least x."]);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("array.push and array.unshift with array spreads, mixed args, call results, and empty spreads verify in Dafny and emit Lean", () => {
  const source = String.raw`
function resolveValues(values: readonly string[]): string[] {
  return [...values];
}

//@ ensures \result.length === values.length
function impureResolve(values: readonly string[]): string[] {
  let out: string[] = [];
  for (const v of values) {
    //@ invariant out.length === _v_idx
    out.push(v);
  }
  return out;
}

//@ ensures \result.length === base.length + additions.length
//@ ensures forall(i: int, 0 <= i && i < base.length ==> \result[i] === base[i])
//@ ensures forall(i: int, 0 <= i && i < additions.length ==> \result[base.length + i] === additions[i])
export function appendAll(base: number[], additions: readonly number[]): number[] {
  let target = [...base];
  target.push(...additions);
  return target;
}

//@ ensures \result.length === base.length + values.length
export function appendResolved(base: string[], values: readonly string[]): string[] {
  let target = [...base];
  target.push(...resolveValues(values));
  return target;
}

//@ ensures \result.length === base.length + values.length
export function appendImpureResolved(base: string[], values: readonly string[]): string[] {
  let target = [...base];
  target.push(...impureResolve(values));
  return target;
}

//@ ensures \result.length === base.length + mid.length + 2
//@ ensures \result[base.length] === head
//@ ensures \result[\result.length - 1] === tail
export function pushMixed(base: number[], head: number, mid: readonly number[], tail: number): number[] {
  let target = [...base];
  target.push(head, ...mid, tail);
  return target;
}

//@ ensures \result.length === base.length + prefix.length + 2
//@ ensures \result[0] === head
//@ ensures \result[prefix.length + 1] === tail
export function unshiftMixed(base: number[], head: number, prefix: readonly number[], tail: number): number[] {
  let target = [...base];
  target.unshift(head, ...prefix, tail);
  return target;
}

//@ ensures \result.length === base.length
export function pushEmptySpread(base: number[]): number[] {
  let target = [...base];
  target.push(...[]);
  return target;
}
`;
  const dfy = compileDafny(source);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);

  // Also check exact void parameter-mutation shape from #481 verifies cleanly.
  const voidDfy = compileDafny(String.raw`
function resolve(values: readonly string[]): string[] {
  return [...values];
}

export function appendAllVoid(target: number[], additions: readonly number[]): void {
  target.push(...additions);
}

export function appendResolvedVoid(target: string[], values: readonly string[]): void {
  target.push(...resolve(values));
}
`);
  const voidRes = verifyDafny(voidDfy);
  assert.equal(voidRes.status, 0, voidRes.output);

  const lean = compileLean(source);
  assert.match(lean.def, /target := target \+\+ additions/);
  assert.match(lean.def, /target := #\[head\] \+\+ «prefix» \+\+ #\[tail\] \+\+ target/);
});

test("array.push with spread supports Set deduplication, field paths, and map.get optional chaining", () => {
  const source = String.raw`
interface Box {
  items: number[];
}

//@ ensures \result.length >= base.length
export function pushUnique(base: number[], xs: readonly number[]): number[] {
  let out = [...base];
  out.push(...new Set(xs));
  return out;
}

//@ ensures \result.items.length === b.items.length + more.length
export function pushField(b: Box, more: readonly number[]): Box {
  let cur: Box = { items: [...b.items] };
  cur.items.push(...more);
  return cur;
}

//@ requires m.has(k)
//@ ensures \result.has(k) && \result.get(k).length === m.get(k).length + more.length
export function pushMapOpt(m: Map<string, number[]>, k: string, more: readonly number[]): Map<string, number[]> {
  let cur = new Map(m);
  cur.get(k)?.push(...more);
  return cur;
}
`;
  const dfy = compileDafny(source);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("array.concat with spread handles non-array spreads and tuple spreads, and rejects nested-array spreads", () => {
  const okSource = String.raw`
//@ ensures \result.length === a.length + more.length + 2
//@ ensures \result[a.length] === x
//@ ensures \result[\result.length - 1] === y
export function concatSpread(a: number[], x: number, more: readonly number[], y: number): number[] {
  return a.concat(x, ...more, y);
}

//@ ensures \result.length === a.length + pair[1].length + 1
//@ ensures \result[a.length] === pair[0]
export function concatTupleSpread(a: number[], pair: [number, number[]]): number[] {
  return a.concat(...pair);
}

//@ ensures \result.length === a.length + 1
function getArr(a: number[]): number[] {
  let out = [...a];
  out.push(0);
  return out;
}

//@ ensures \result[0] === x && \result[1].length === 1
function getPair(x: number): [number, number[]] {
  let tail: number[] = [];
  tail.push(x + 1);
  return [x, tail];
}

//@ ensures \result.length === a.length + 3
export function concatReceiverOrder(a: number[], x: number): number[] {
  return getArr(a).concat(...getPair(x));
}
`;
  const dfy = compileDafny(okSource);
  const orderStart = dfy.indexOf("method concatReceiverOrder");
  assert.ok(orderStart >= 0, dfy);
  const orderFn = dfy.slice(orderStart, dfy.indexOf("\n}\n", orderStart) + 3);
  assert.ok(orderFn.indexOf("getArr(a)") < orderFn.indexOf("getPair(x)"), orderFn);
  assert.equal((orderFn.match(/getPair\(x\)/g) ?? []).length, 1, orderFn);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);

  assert.throws(
    () => compileDafny(String.raw`
export function concatNested(a: number[], nested: number[][]): number[] {
  return a.concat(...nested);
}
`),
    /array\.concat\(\.\.\.\) is not supported when element type 'seq<int>' may be an array/,
  );
});

test("tuple and literal spreads in ordinary calls preserve left-to-right order and evaluate each spread once", () => {
  const source = String.raw`
function add3(a: number, b: number, c: number): number {
  return a + b + c;
}

function makePair(x: number): [number, number] {
  return [x, x + 1];
}

function formatPair(prefix: string, n: number, tag: string): string {
  return prefix + tag;
}

function makeHetero(x: number): [number, string] {
  return [x, "ok"];
}

//@ ensures \result.length === 2 && \result[0] === x && \result[1] === x + 1
function impurePair(x: number): [number, number] {
  let a = x;
  let b = x + 1;
  return [a, b];
}

//@ ensures \result === x + 10
function bump(x: number): number {
  let y = x + 10;
  return y;
}

//@ requires p.length === 2
//@ ensures \result === p[0] + p[1] + 5
export function callWithTupleVar(p: [number, number]): number {
  return add3(...p, 5);
}

//@ ensures \result === p[1]
export function callWithHeteroTuple(p: [number, string]): string {
  return formatPair("", ...p);
}

//@ ensures \result === "a:ok"
export function callWithHeteroTupleCall(x: number): string {
  return formatPair("a:", ...makeHetero(x));
}

//@ ensures \result === 2 * x + 11
export function callWithPureTupleCall(x: number): number {
  return add3(10, ...makePair(x));
}

//@ ensures \result === (x + 10) + x + (x + 1)
export function callWithMixedOrder(x: number): number {
  return add3(bump(x), ...impurePair(x));
}

//@ ensures \result === a + b + c
export function callWithLiteralSpread(a: number, b: number, c: number): number {
  return add3(a, ...[b, c]);
}

//@ ensures \result.length === base.length + 4
//@ ensures \result[base.length] === x + 10
//@ ensures \result[base.length + 1] === x
//@ ensures \result[base.length + 2] === x + 1
//@ ensures \result[base.length + 3] === 99
export function pushWithMixedTupleSpread(base: number[], x: number): number[] {
  let target = [...base];
  target.push(bump(x), ...impurePair(x), 99);
  return target;
}
`;
  const dfy = compileDafny(source);
  // Single evaluation: impurePair(x) is invoked once in callWithMixedOrder (bound to a temp).
  const mixedStart = dfy.indexOf("method callWithMixedOrder");
  assert.ok(mixedStart >= 0, dfy);
  const mixedEnd = dfy.indexOf("\n}\n", mixedStart);
  const mixedFn = dfy.slice(mixedStart, mixedEnd + 3);
  assert.equal((mixedFn.match(/impurePair\(x\)/g) ?? []).length, 1, mixedFn);
  // Left-to-right order: bump(x) appears before impurePair(x).
  assert.ok(mixedFn.indexOf("bump(x)") < mixedFn.indexOf("impurePair(x)"), mixedFn);

  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);

  const lean = compileLean(source);
  assert.match(lean.types ?? "", /def callWithPureTupleCall/);
  assert.match(lean.def, /method callWithMixedOrder/);
});

test("unsupported spread call shapes fail closed with targeted diagnostics, and alias check catches live-alias spread push", () => {
  // 1. Variable-length array spread into an ordinary fixed-arity function:
  //    lsc extract succeeds, resolve fails with a targeted diagnostic.
  const badOrdinary = String.raw`
function sum2(a: number, b: number): number {
  return a + b;
}
export function bad(xs: number[]): number {
  return sum2(...(xs as any));
}
`;
  const raw = extractModule(createSource(badOrdinary, false), DEFAULT_OPTIONS);
  assert.equal(raw.functions.length, 2);
  assert.throws(
    () => compileDafny(badOrdinary, {}, false),
    /Spread argument in call to 'sum2' requires a tuple type/,
  );

  // 2. Spreading a Set variable into array.push is rejected cleanly.
  assert.throws(
    () => compileDafny(String.raw`
export function pushSet(target: number[], s: Set<number>): number[] {
  let out = [...target];
  out.push(...s);
  return out;
}
`),
    /Spreading a Set value into an array is not supported/,
  );

  // 3. Spreading T[] into (T | undefined)[] without wrapping fails closed.
  assert.throws(
    () => compileDafny(String.raw`
export function pushOptMismatch(target: (number | undefined)[], more: number[]): (number | undefined)[] {
  let out = [...target];
  out.push(...more);
  return out;
}
`),
    /Cannot spread 'int\[\]' into array\.push\(\.\.\.\)/,
  );

  // 4. Live-alias mutation detection still fires for target.push(...additions).
  assert.throws(
    () => compileDafny(String.raw`
export function aliasPush(base: number[], more: readonly number[]): number {
  let a = [...base];
  const alias = a;
  a.push(...more);
  return alias.length;
}
`),
    /Live-alias mutation/,
  );
});
