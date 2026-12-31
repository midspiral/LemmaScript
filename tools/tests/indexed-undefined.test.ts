import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const loader = import.meta.resolve("tsx");
const lsc = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));

/** Functions in `source` that Dafny rejects, in the body or the `ensures`. */
function rejected(source: string): string[] {
  const dir = mkdtempSync(join(tmpdir(), "lsc-indexed-undefined-"));
  try {
    const file = join(dir, "check.ts");
    writeFileSync(file, source);
    const gen = spawnSync(process.execPath, ["--import", loader, lsc, "gen", "--backend=dafny", file], { encoding: "utf8" });
    assert.equal(gen.status, 0, gen.stdout + gen.stderr);
    const res = spawnSync("dafny", ["verify", "--log-format", "text", join(dir, "check.dfy")], { encoding: "utf8", timeout: 60_000 });
    assert.ifError(res.error);
    const output = res.stdout + res.stderr;
    return [...output.matchAll(/^Results for (\w+?)(?:_ensures)? \((?:correctness|well-formedness)\)\n\s*Overall outcome: Errors/gm)].map(m => m[1]!).sort();
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("comparing an out-of-bounds read with undefined does not fold to a constant", () => {
  assert.deepEqual(rejected(`
//@ requires xs.length === 0
//@ ensures \\result === false
export function arrayRead(xs: number[]): boolean { return xs[0] === undefined; }

//@ requires s === ""
//@ ensures \\result === true
export function stringRead(s: string): boolean { return s[0] != null; }

//@ requires xs.length === 0
//@ ensures \\result === false
export function nullableElement(xs: (number | null)[]): boolean { return undefined === xs[0]; }

//@ requires xs.length > 0
export function rest(xs: number[]): number[] { return xs.slice(1); }

//@ requires i < 0
//@ ensures \\result === true
export function operandPrecondition(xs: number[], i: number): boolean { return rest(xs)[i] === undefined; }

//@ ensures xs[0] !== undefined
export function inSpec(xs: number[]): number { return xs.length; }
`), ["arrayRead", "inSpec", "nullableElement", "operandPrecondition", "stringRead"]);
});
