import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync, spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { Project } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitQuint, emitQuintFile, QuintEmitError, type QuintEmitOptions } from "../src/quint-emit.ts";
import { renameSpecVariables } from "../src/specparser.ts";
import { DEFAULT_OPTIONS } from "../src/config.ts";

function compileTyped(tsSource: string, fileName = "sample.ts") {
  const project = new Project({ useInMemoryFileSystem: true });
  const sf = project.createSourceFile(fileName, tsSource);
  const raw = extractModule(sf, DEFAULT_OPTIONS, () => {});
  return narrowModule(resolveModule(raw));
}

function compileToQuint(tsSource: string, fileName = "sample.ts", options?: QuintEmitOptions): string {
  return emitQuintFile(compileTyped(tsSource, fileName), fileName, options);
}

function quintTypecheck(qnt: string, fileName = "sample.contracts.qnt", t?: { skip: (msg: string) => void }): void {
  try {
    execFileSync("quint", ["--version"], { stdio: "ignore" });
  } catch {
    t?.skip("quint CLI not installed");
    return;
  }
  const dir = mkdtempSync(path.join(tmpdir(), "ls-quint-test-"));
  try {
    const outPath = path.join(dir, fileName);
    writeFileSync(outPath, qnt);
    execFileSync("quint", ["typecheck", outPath], { stdio: "pipe" });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const SAMPLE_TS = `
//@ backend dafny

export type Seat =
  | { tag: "free" }
  | { tag: "held"; holdId: number }
  | { tag: "confirmed"; holdId: number }

export interface WaitEntry {
  user: string
  partySize: number
}

export function countFree(seats: Seat[]): number {
  //@ verify
  //@ decreases seats.length
  //@ ensures 0 <= \\result && \\result <= seats.length
  if (seats.length === 0) return 0
  return (seats[0].tag === "free" ? 1 : 0) + countFree(seats.slice(1))
}

export function isFreeBlock(seats: Seat[], start: number, k: number): boolean {
  //@ verify
  //@ ensures \\result === (0 <= start && 0 < k && start + k <= seats.length && forall(j, start <= j && j < start + k ==> seats[j].tag === "free"))
  if (start < 0 || k <= 0 || start + k > seats.length) return false
  return true
}

export function findContiguous(seats: Seat[], k: number): number {
  //@ verify
  //@ ensures k <= 0 ==> \\result === -1
  //@ ensures \\result === -1 || (0 <= \\result && \\result + k <= seats.length)
  //@ ensures \\result >= 0 ==> isFreeBlock(seats, \\result, k)
  //@ ensures \\result >= 0 ==> forall(s, 0 <= s && s < \\result ==> !isFreeBlock(seats, s, k))
  //@ ensures k > 0 && \\result === -1 ==> forall(s, 0 <= s && s + k <= seats.length ==> !isFreeBlock(seats, s, k))
  return -1
}

export function makeFreeSeats(n: number): Seat[] {
  //@ verify
  //@ requires n >= 0
  //@ decreases n
  //@ ensures \\result.length === n
  if (n === 0) return []
  return [{ tag: "free" }, ...makeFreeSeats(n - 1)]
}

export function holdBlock(seats: Seat[], start: number, k: number, holdId: number): Seat[] {
  //@ verify
  //@ requires 0 <= start && 0 <= k && start + k <= seats.length
  //@ requires forall(j, start <= j && j < start + k ==> seats[j].tag === "free")
  //@ decreases seats.length
  //@ ensures \\result.length === seats.length
  //@ ensures forall(i, (0 <= i && i < start) || (start + k <= i && i < seats.length) ==> \\result[i] === seats[i])
  if (seats.length === 0) return []
  if (start === 0) {
    if (k === 0) return seats
    return [{ tag: "held", holdId }, ...holdBlock(seats.slice(1), 0, k - 1, holdId)]
  }
  return [seats[0], ...holdBlock(seats.slice(1), start - 1, k, holdId)]
}

export function confirmSeats(seats: Seat[], holdId: number): Seat[] {
  //@ verify
  //@ decreases seats.length
  //@ ensures \\result.length === seats.length
  if (seats.length === 0) return []
  const s = seats[0]
  const rest = confirmSeats(seats.slice(1), holdId)
  if (s.tag === "held" && s.holdId === holdId) {
    return [{ tag: "confirmed", holdId }, ...rest]
  }
  return [s, ...rest]
}

export function pickNextWaitlisted(seats: Seat[], waitlist: WaitEntry[]): number {
  //@ verify
  //@ ensures \\result === -1 || (0 <= \\result && \\result < waitlist.length)
  //@ ensures \\result >= 0 ==> waitlist[\\result].partySize > 0
  return -1
}
`;

test("emits discriminated unions, tag/field helpers, and records", () => {
  const qnt = compileToQuint(SAMPLE_TS, "allocator.ts");
  assert.match(qnt, /module allocator_contracts \{/);
  assert.match(qnt, /type Seat =\s+\| Free\s+\| Held\(\{ holdId: int \}\)\s+\| Confirmed\(\{ holdId: int \}\)/);
  assert.match(qnt, /pure def Seat_is_free\(x: Seat\): bool =/);
  assert.match(qnt, /pure def Seat_holdId\(x: Seat\): int =/);
  assert.match(qnt, /type WaitEntry = \{\s+user: str,\s+partySize: int,\s+\}/);
});

test("lowers definitional specs, structural folds, and bounded contract oracles", () => {
  const qnt = compileToQuint(SAMPLE_TS, "allocator.ts");
  assert.match(qnt, /pure def countFree\(seats: List\[Seat\]\): int =\s+seats\.foldl\(0,/);
  assert.match(qnt, /pure def isFreeBlock\(seats: List\[Seat\], start: int, k: int\): bool =/);
  assert.match(qnt, /pure def findContiguous_valid\(seats: List\[Seat\], k: int\): Set\[int\] =/);
  assert.match(qnt, /pure def makeFreeSeats\(n: int\): List\[Seat\] =\s+range\(0, n\)\.foldl/);
  assert.match(qnt, /pure def holdBlock_requires\(seats: List\[Seat\], start: int, k: int, holdId: int\): bool =/);
  assert.match(qnt, /pure def holdBlock\(seats: List\[Seat\], start: int, k: int, holdId: int\): List\[Seat\] =\s+range\(0, seats\.length\(\)\)\.foldl/);
  assert.match(qnt, /\.union\(/); // disjunctive frame quantifier
  assert.match(qnt, /pure def confirmSeats\(seats: List\[Seat\], holdId: int\): List\[Seat\] =\s+seats\.foldl/);
  assert.match(qnt, /pure def pickNextWaitlisted_valid\(seats: List\[Seat\], waitlist: List\[WaitEntry\]\): Set\[int\] =/);
});

test("emitted Quint module passes quint typecheck when quint CLI is available", (t) => {
  const qnt = compileToQuint(SAMPLE_TS, "allocator.ts");
  quintTypecheck(qnt, "allocator.contracts.qnt", t);
});

test("strict mode fails closed with QuintEmitError on unsupported clauses", () => {
  const src = `
export function badQuant(n: number): boolean {
  //@ ensures forall(x, x >= 0 ==> x + 1 > x)
  return true
}
`;
  assert.throws(
    () => compileToQuint(src, "bad.ts"),
    (err: unknown) => {
      assert.ok(err instanceof QuintEmitError);
      assert.equal(err.diagnostics.length, 1);
      assert.equal(err.diagnostics[0].fn, "badQuant");
      assert.equal(err.diagnostics[0].section, "ensures");
      assert.match(err.message, /unbounded quantifier/i);
      return true;
    },
  );

  // Explicit opt-out allows best-effort preview while still returning diagnostics
  const res = emitQuint(compileTyped(src, "bad.ts"), "bad.ts", { strict: false });
  assert.equal(res.diagnostics.length, 1);
  assert.match(res.code, /Note: badQuant_ensures omitted/);
});

test("strict mode rejects unsupported types (real, optional) instead of silently emitting int", () => {
  const realSrc = `
export function half(x: number): number {
  //@ ensures \\result === x / 2.0
  return x / 2.0
}
`;
  assert.throws(() => compileToQuint(realSrc, "real.ts"), QuintEmitError);

  const optSrc = `
export function maybe(x: number | undefined): number {
  //@ ensures \\result === 0
  return 0
}
`;
  assert.throws(() => compileToQuint(optSrc, "opt.ts"), QuintEmitError);
});

test("strict mode catches emitted contracts that call unlowered local helpers", () => {
  const src = `
export function helper(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0
  return xs[0] + helper(xs.slice(2))
}

export function usesHelper(xs: number[]): number {
  //@ ensures \\result === helper(xs)
  return helper(xs)
}
`;
  assert.throws(
    () => compileToQuint(src, "missing-helper.ts"),
    (err: unknown) => {
      assert.ok(err instanceof QuintEmitError);
      assert.ok(err.diagnostics.some(d => d.message.includes("helper")));
      return true;
    },
  );
});

test("include option exports only requested functions and their local dependencies", () => {
  const src = `
export function okHelper(x: number): number {
  //@ ensures \\result === x + 1
  return x + 1
}

export function exportedFn(x: number): number {
  //@ ensures \\result === okHelper(x)
  return okHelper(x)
}

export function unexportedBad(x: number): boolean {
  //@ ensures forall(y, y >= 0 ==> y >= 0)
  return true
}
`;
  const qnt = compileToQuint(src, "partial.ts", { include: ["exportedFn"] });
  assert.match(qnt, /pure def okHelper\(/);
  assert.match(qnt, /pure def exportedFn_ensures\(/);
  assert.doesNotMatch(qnt, /unexportedBad/);
});

test("recursion-to-fold matchers fail closed on non-structural recursions", () => {
  const src = `
export function badSumSlice(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0
  return xs[0] + badSumSlice(xs.slice(2))
}

export function badSumUsesLen(xs: number[]): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0
  return xs.length + badSumUsesLen(xs.slice(1))
}

export function badSumMutatesExtra(xs: number[], k: number): number {
  //@ decreases xs.length
  if (xs.length === 0) return 0
  return xs[0] + k + badSumMutatesExtra(xs.slice(1), k + 1)
}

export function badRepeatStep(n: number): number[] {
  //@ requires n >= 0
  //@ decreases n
  if (n === 0) return []
  return [1, ...badRepeatStep(n - 2)]
}

export function badMapUsesRest(xs: number[]): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return []
  const h = xs[0]
  const rest = badMapUsesRest(xs.slice(1))
  if (rest.length === 0) return [h + 1, ...rest]
  return [h, ...rest]
}

export function badSliceWrongStep(xs: number[], start: number, k: number): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return []
  if (start === 0) {
    if (k === 0) return xs
    return [9, ...badSliceWrongStep(xs.slice(1), 0, k - 2)]
  }
  return [xs[0], ...badSliceWrongStep(xs.slice(1), start - 1, k)]
}

export function badSliceUsesStart(xs: number[], start: number, k: number): number[] {
  //@ decreases xs.length
  if (xs.length === 0) return []
  if (start === 0) {
    if (k === 0) return xs
    return [start + k, ...badSliceUsesStart(xs.slice(1), 0, k - 1)]
  }
  return [xs[0], ...badSliceUsesStart(xs.slice(1), start - 1, k)]
}
`;
  const res = emitQuint(compileTyped(src, "unsound.ts"), "unsound.ts");
  assert.deepEqual(res.emitted.helpers, []);
});

test("extractIntDomain preserves secondary lower/upper bounds and eqVal guards", (t) => {
  const src = `
export function multiBounds(xs: number[], lo2: number, hi2: number): boolean {
  //@ ensures \\result === forall(i, 0 <= i && lo2 <= i && i < xs.length && i <= hi2 ==> xs[i] >= 0)
  return true
}

export function eqWithBound(xs: number[]): boolean {
  //@ ensures \\result === forall(i, i === 0 && i < xs.length ==> xs[i] >= 0)
  return true
}

export function disjWithExtra(xs: number[]): boolean {
  //@ ensures \\result === forall(i, (0 <= i && i < xs.length && xs[i] > 0) || (i === 0 && xs.length > 0) ==> xs[i] >= 0)
  return true
}

export function splitEnsuresBounds(n: number): number {
  //@ requires n >= 0
  //@ ensures 0 <= \\result
  //@ ensures \\result <= n
  return 0
}
`;
  const qnt = compileToQuint(src, "bounds.ts");
  // Secondary lower and upper bounds must survive in the implication guard
  assert.match(qnt, /0\.to\(\(xs\.length\(\) - 1\)\)\.forall\(i => \(\(\(\(lo2 <= i\)\) and \(\(i <= hi2\)\)\) implies/);
  // Extra bound alongside equality must survive
  assert.match(qnt, /Set\(0\)\.forall\(i => \(\(\(\(i < xs\.length\(\)\)\)\) implies/);
  // Disjunction with extra predicate preserves the full disjunctive guard
  assert.match(qnt, /0\.to\(\(xs\.length\(\) - 1\)\)\.union\(Set\(0\)\)\.forall\(i => \(\(\(/);
  // Separate ensures lines synthesize a bounded oracle
  assert.match(qnt, /pure def splitEnsuresBounds_valid\(n: int\): Set\[int\] =\s+0\.to\(n\)\.filter/);
  quintTypecheck(qnt, "bounds.contracts.qnt", t);
});

test("supports record spreads, shorthand properties, iff (<==>), and set membership (in) in annotations", (t) => {
  const src = `
export interface Cell {
  id: string;
  deleted: boolean;
  text: string;
  clock: number;
  actor: bigint;
}

export function changeText(c: Cell, text: string, clock: number, actor: bigint): Cell {
  //@ ensures \\result === (c.deleted ? c : { ...c, text, clock, actor })
  return c.deleted ? c : { ...c, text, clock, actor };
}

export function deleteCell(c: Cell): Cell {
  //@ ensures \\result === { ...c, deleted: true }
  return { ...c, deleted: true };
}

export function cloneCell(c: Cell): Cell {
  //@ ensures \\result === { ...c }
  return { ...c };
}

export function hasBoth(s: Set<number>, a: number, b: number): boolean {
  //@ ensures \\result <==> (a in s && b in s)
  return s.has(a) && s.has(b);
}
`;
  const typed = compileTyped(src, "cell.ts");
  const qnt = emitQuintFile(typed, "cell.ts");
  assert.match(qnt, /\{ \.\.\.c, text: text, clock: clock, actor: actor \}/);
  assert.match(qnt, /\{ \.\.\.c, deleted: true \}/);
  assert.match(qnt, /pure def cloneCell\(c: Cell\): Cell =\s+c/);
  assert.match(qnt, /\(res iff \(a\.in\(s\) and b\.in\(s\)\)\)/);
  quintTypecheck(qnt, "cell.contracts.qnt", t);

  // Also verify the same annotation spreads lower cleanly to Dafny!
  const { typesFile, defFile } = transformModuleDafny(typed);
  const dafny = emitDafnyFile(
    { ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] },
    "cell.ts",
  );
  assert.match(dafny, /c\.\(text := text, clock := clock, actor := actor\)/);
  assert.match(dafny, /c\.\(deleted := true\)/);
});

test("renameSpecVariables preserves field keys when renaming shorthand properties", () => {
  const renamed = renameSpecVariables(
    "\\result === { ...c, text, clock: clock }",
    name => (name === "c" ? "c_2" : name === "text" ? "text_2" : name === "clock" ? "clock_2" : name),
  );
  assert.equal(renamed, "\\result === { ...c_2, text: text_2, clock: clock_2 }");
});

test("CLI --backend=quint fails strictly and removes stale .contracts.qnt on error", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "ls-quint-cli-"));
  const lscPath = path.resolve("tools/src/lsc.ts");
  const tsxBin = path.resolve("node_modules/.bin/tsx");
  try {
    const srcPath = path.join(dir, "broken.ts");
    const stalePath = path.join(dir, "broken.contracts.qnt");
    writeFileSync(stalePath, "// stale output that must not survive failed emission\n");
    writeFileSync(
      srcPath,
      `export function bad(n: number): boolean {\n  //@ ensures forall(x, x >= 0 ==> x >= 0)\n  return true\n}\n`,
    );

    const failRun = spawnSync(tsxBin, [lscPath, "gen", "--backend=quint", srcPath], { encoding: "utf8" });
    assert.notEqual(failRun.status, 0);
    assert.match(failRun.stderr, /Quint contract emission failed/);
    assert.equal(existsSync(stalePath), false, "stale .contracts.qnt must be removed on failure");

    // Explicit --allow-omitted allows generation
    const allowRun = spawnSync(tsxBin, [lscPath, "gen", "--backend=quint", "--allow-omitted", srcPath], {
      encoding: "utf8",
    });
    assert.equal(allowRun.status, 0, allowRun.stderr);
    assert.equal(existsSync(stalePath), true);
    assert.match(readFileSync(stalePath, "utf8"), /Note: bad_ensures omitted/);

    // --allow-omitted is rejected for non-quint backends
    const badFlag = spawnSync(tsxBin, [lscPath, "gen", "--backend=dafny", "--allow-omitted", srcPath], {
      encoding: "utf8",
    });
    assert.notEqual(badFlag.status, 0);
    assert.match(badFlag.stderr, /--allow-omitted is only valid with --backend=quint/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
