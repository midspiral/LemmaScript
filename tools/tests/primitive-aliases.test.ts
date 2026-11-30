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
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compile(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/prim_alias.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  }
  return [typesFile ? emitLeanFile(typesFile) : "", emitLeanFile(defFile)].filter(Boolean).join("\n\n");
}

function verifyDafny(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-prim-alias-"));
  try {
    const p = join(dir, "prim_alias.dfy");
    writeFileSync(p, compile(tsText, "dafny"));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("boolean and string type aliases lower truthiness, negation, and string ordering properly (#434)", () => {
  const trueSrc = `type Flag = boolean;
type Label = string;
//@ verify
//@ ensures flag ? \\result === 1 : \\result === 2
export function checkFlag(flag: Flag): number {
  if (flag) { return 1; }
  return 2;
}
//@ verify
//@ ensures s.length > 0 ? \\result === 1 : \\result === 2
export function checkLabel(s: Label): number {
  if (s) { return 1; }
  return 2;
}
//@ verify
//@ ensures \\result === (s === "")
export function notLabel(s: Label): boolean {
  return !s;
}
//@ verify
//@ ensures (s !== undefined && s.length > 0) ? \\result === 1 : \\result === 2
export function checkOptLabel(s: Label | undefined): number {
  if (s) { return 1; }
  return 2;
}
//@ verify
//@ requires a === "a" && b === "b"
//@ ensures \\result === true
export function cmpLabel(a: Label, b: Label): boolean {
  return a < b;
}`;
  const dafny = compile(trueSrc, "dafny");
  assert.match(dafny, /JSStringLt\(a, b\)/, dafny);
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseFlag = `type Flag = boolean;
//@ verify
//@ ensures \\result === 1
export function checkFlagFalse(flag: Flag): number {
  if (flag) { return 1; }
  return 2;
}`;
  const badFlag = verifyDafny(falseFlag);
  assert.notEqual(badFlag.status, 0, badFlag.output);
  assert.match(badFlag.output, /Error: a postcondition could not be proved/, badFlag.output);

  const falseLabel = `type Label = string;
//@ verify
//@ ensures \\result === 1
export function checkLabelFalse(s: Label): number {
  if (s) { return 1; }
  return 2;
}`;
  const badLabel = verifyDafny(falseLabel);
  assert.notEqual(badLabel.status, 0, badLabel.output);
  assert.match(badLabel.output, /Error: a postcondition could not be proved/, badLabel.output);

  const lean = compile(trueSrc, "lean");
  assert.match(lean, /if s\.length > 0 then/, lean);
  assert.match(lean, /s = ""/, lean);
});
