import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

const cli = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));

test("#436: a dropped object default cannot prove that the result is undefined", () => {
  const dir = mkdtempSync(join(tmpdir(), "lsc-object-default-"));
  try {
    const source = join(dir, "bad.ts");
    writeFileSync(source, String.raw`
interface Options { limit?: number }
//@ requires options.limit === undefined
//@ ensures \result === undefined
export function readLimit(options: Options): number | undefined {
  const { limit = 10 } = options;
  return limit;
}
`);
    const result = spawnSync(process.execPath, [cli, "check", "--backend=dafny", source], {
      encoding: "utf8", timeout: 60_000,
      env: { ...process.env, LSC_RUN_LOG: "false" },
    });
    const output = result.stdout + result.stderr;
    assert.notEqual(result.status, 0, output);
    assert.match(output, /postcondition could not be proved/, output);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
