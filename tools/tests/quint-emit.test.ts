import { test } from "node:test";
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { Project } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { emitQuintFile } from "../src/quint-emit.ts";
import { DEFAULT_OPTIONS } from "../src/config.ts";

function compileToQuint(tsSource: string, fileName = "sample.ts"): string {
  const project = new Project({ useInMemoryFileSystem: true });
  const sf = project.createSourceFile(fileName, tsSource);
  const raw = extractModule(sf, DEFAULT_OPTIONS, () => {});
  const typed = narrowModule(resolveModule(raw));
  return emitQuintFile(typed, fileName);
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
  try {
    execFileSync("quint", ["--version"], { stdio: "ignore" });
  } catch {
    t.skip("quint CLI not installed");
    return;
  }
  const qnt = compileToQuint(SAMPLE_TS, "allocator.ts");
  const dir = mkdtempSync(path.join(tmpdir(), "ls-quint-test-"));
  try {
    const outPath = path.join(dir, "allocator.contracts.qnt");
    writeFileSync(outPath, qnt);
    execFileSync("quint", ["typecheck", outPath], { stdio: "pipe" });
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
