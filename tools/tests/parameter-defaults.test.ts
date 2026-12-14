import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const cli = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));

for (const [name, code, error] of [
  ["#436: an explicit undefined argument runs its default", String.raw`
function withDefault(x: number | undefined = 10): number { return x ?? 0; }
//@ ensures \result === 0
export function defaultParamBug(): number { return withDefault(undefined); }
`, /postcondition could not be proved/],
  ["an unused default still has to satisfy its callee's precondition", String.raw`
function checked(enabled: boolean): number {
  //@ requires enabled
  if (!enabled) throw new Error("default called");
  let value = 10;
  return value;
}
//@ requires x === undefined
export function unused(x: number = checked(false)): number { return 0; }
`, /precondition.*could not be proved/],
  ["#436: a mutation in an unused default is not silently erased", String.raw`
//@ requires a.length === 1
//@ ensures \result === 1
export function size(a: number[], n: number = a.push(9)): number { return a.length; }
`, /postcondition.*could not be proved|type.*(?:mismatch|not agree)/i],
] as const) test(name, () => {
  const dir = mkdtempSync(join(tmpdir(), "lsc-parameter-default-"));
  try {
    const source = join(dir, "bad.ts");
    writeFileSync(source, code);
    const result = spawnSync(process.execPath, [cli, "check", "--backend=dafny", source], {
      encoding: "utf8", timeout: 60_000,
      env: { ...process.env, LSC_RUN_LOG: "false" },
    });
    const output = result.stdout + result.stderr;
    assert.notEqual(result.status, 0, output);
    assert.match(output, error, output);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
