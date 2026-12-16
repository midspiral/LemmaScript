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

test("array.push with array spreads, call results, mixed args, and empty spreads verifies in Dafny and emits Lean", () => {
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

  // Check exact void parameter-mutation shape from #481 verifies cleanly.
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
  assert.match(lean.def, /target := target \+\+ #\[head\] \+\+ mid \+\+ #\[tail\]/);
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

test("other spread call shapes extract cleanly and fail closed with targeted diagnostics in resolve", () => {
  // 1. Mutating collection call with spread (`m.set(...entry())`): must NOT drop write-back.
  const mapSetSpread = String.raw`
function entry(): [string, number] {
  return ["x", 1];
}
export function setViaSpread(): boolean {
  const m = new Map<string, number>();
  m.set(...entry());
  return m.has("x");
}
`;
  assert.equal(extractModule(createSource(mapSetSpread), DEFAULT_OPTIONS).functions.length, 2);
  assert.throws(
    () => compileDafny(mapSetSpread),
    /Spread arguments in call to 'm\.set' are not supported/,
  );

  // 2. Mutable tuple spread into ordinary call (`third(...p, 9)` after `p.push(7)`):
  //    must NOT trust declared tuple arity.
  const mutableTupleSpread = String.raw`
function third(a: number, b: number, c: number): number {
  return c;
}
export function callWithMutatedTuple(): number {
  let p: [number, number] = [1, 2];
  p.push(7);
  return third(...p, 9);
}
`;
  assert.equal(extractModule(createSource(mutableTupleSpread), DEFAULT_OPTIONS).functions.length, 2);
  assert.throws(
    () => compileDafny(mutableTupleSpread),
    /Spread arguments in call to 'third' are not supported/,
  );

  // 3. Array.concat with spread over tuple elements (`a.concat(...b)`):
  //    tuples are arrays at runtime so JS concat flattens them.
  const concatTupleArraySpread = String.raw`
export function concatTuples(b: [number, string][]): unknown[] {
  const a: unknown[] = [];
  return a.concat(...b);
}
`;
  assert.equal(extractModule(createSource(concatTupleArraySpread), DEFAULT_OPTIONS).functions.length, 1);
  assert.throws(
    () => compileDafny(concatTupleArraySpread),
    /Spread arguments in call to 'a\.concat' are not supported/,
  );

  // 4. Spreading a Set variable into array.push is rejected cleanly.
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

  // 5. Spreading T[] into (T | undefined)[] without wrapping fails closed.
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

  // 6. Live-alias mutation detection still fires for target.push(...additions).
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
