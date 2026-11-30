import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

function compileDafny(tsText: string): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/bitwise.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  const { typesFile, defFile } = transformModuleDafny(mod);
  return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
}

function verifyDafny(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-bitwise-"));
  try {
    const p = join(dir, "bitwise.dfy");
    writeFileSync(p, compileDafny(tsText));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("Dafny number bitwise ops model 32-bit ToInt32 wraparound and shift-count masking (#425)", () => {
  const trueSrc = `//@ verify
//@ ensures \\result === -2147483648
export function shl31(): number { return 1 << 31; }
//@ verify
//@ ensures \\result === 1
export function shl32(): number { return 1 << 32; }
//@ verify
//@ ensures \\result === 8
export function shr32(): number { return 8 >> 32; }
//@ verify
//@ ensures \\result === -3
export function shrNeg(): number { return -5 >> 1; }
//@ verify
//@ ensures \\result === -2147483648
export function orZeroWrap(): number { return 2147483648 | 0; }
//@ verify
//@ ensures \\result === 1
export function andNegMask(): number { return -1 & 1; }`;
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseSrc = `//@ verify
//@ ensures \\result === 2147483648
export function shl31False(): number { return 1 << 31; }`;
  const bad = verifyDafny(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);
});

test("Dafny bigint bitwise ops remain unbounded (#425)", () => {
  const src = `//@ verify
//@ requires x >= 0n
//@ ensures \\result >= x
export function shiftWide(x: bigint): bigint {
  return x << 70n;
}`;
  const dafny = compileDafny(src);
  assert.doesNotMatch(dafny, /JSBitShl|ToInt32/, dafny);
  const ok = verifyDafny(src);
  assert.equal(ok.status, 0, ok.output);
});
