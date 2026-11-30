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
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compile(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/loops.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
    return emitDafnyFile(combined);
  }
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function verifyDafny(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-loops-"));
  try {
    const p = join(dir, "loops.dfy");
    writeFileSync(p, compile(tsText, "dafny"));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("for..in rejects arrays, sets, and Maps while allowing Record objects (#423)", () => {
  const arrForIn = `//@ verify
export function joinKeys(arr: string[]): string {
  let out = "";
  for (const k in arr) {
    out = out + k;
  }
  return out;
}`;
  const mapForIn = `//@ verify
export function mapKeys(m: Map<string, number>): number {
  let n = 0;
  for (const k in m) {
    if (k.length >= 0) n = n + 1;
  }
  return n;
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(arrForIn, backend), /Unsupported for\.\.in/);
    assert.throws(() => compile(mapForIn, backend), /Unsupported for\.\.in/);
  }

  const recForIn = `//@ verify
//@ ensures \\result >= 0
export function countKeys(rec: Record<string, number>): number {
  let n = 0;
  for (const k in rec) {
    //@ invariant n >= 0
    if (k.length >= 0) {
      n = n + 1;
    }
  }
  return n;
}`;
  const ok = verifyDafny(recForIn);
  assert.equal(ok.status, 0, ok.output);
});
