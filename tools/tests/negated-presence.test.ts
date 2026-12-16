import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

const repoRoot = fileURLToPath(new URL("../../", import.meta.url));
const compiledCli = path.join(repoRoot, "tools/dist/lsc.js");

test("issue #338: loose nullish checks and negated strict/loose sentinel checks narrow Option<T> and Nullish<T>", () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "lsc-fix-338-"));
  try {
    const f = path.join(workDir, "negated_presence.ts");
    writeFileSync(f, [
      "//@ backend dafny",
      "export interface Box { v?: number; n: number | null; u?: number | null }",
      "",
      "export function negEqUndef(x?: number): number {",
      "  //@ verify",
      "  //@ ensures x !== undefined ==> \\result === x + 1",
      "  if (!(x === undefined)) return x + 1;",
      "  return 0;",
      "}",
      "",
      "export function negNeqUndefEarly(x?: number): number {",
      "  //@ verify",
      "  //@ ensures x !== undefined ==> \\result === x + 2",
      "  if (!(x !== undefined)) return 0;",
      "  return x + 2;",
      "}",
      "",
      "export function negEqNull(x: number | null): number {",
      "  //@ verify",
      "  //@ ensures x !== null ==> \\result === x + 3",
      "  if (!(x === null)) return x + 3;",
      "  return 0;",
      "}",
      "",
      "export function negLooseNull(x?: number): number {",
      "  //@ verify",
      "  //@ ensures x !== undefined ==> \\result === x + 4",
      "  if (!(x == null)) return x + 4;",
      "  return 0;",
      "}",
      "",
      "export function negLooseNullish(x: number | null | undefined): number {",
      "  //@ verify",
      "  //@ ensures x != null ==> \\result === x + 5",
      "  if (!(x == null)) return x + 5;",
      "  return 0;",
      "}",
      "",
      "export function negStrictNullishTwoStep(x: number | null | undefined): number {",
      "  //@ verify",
      "  //@ ensures x != null ==> \\result === x + 6",
      "  if (!(x === null) && !(x === undefined)) return x + 6;",
      "  return 0;",
      "}",
      "",
      "export function negFieldPath(b: Box): number {",
      "  //@ verify",
      "  if (!(b.v === undefined)) return b.v + 1;",
      "  if (!(b.n === null)) return b.n + 2;",
      "  if (!(b.u == null)) return b.u + 3;",
      "  return 0;",
      "}",
      "",
      "export function looseChecksAll(x?: number, y?: number): number {",
      "  //@ verify",
      "  if (x == null) return 0;",
      "  if (y != undefined) return x + y;",
      "  return x;",
      "}",
    ].join("\n"));

    const res = spawnSync(process.execPath, [compiledCli, "check", "--backend=dafny", f], {
      cwd: repoRoot,
      encoding: "utf8",
      env: { ...process.env, LSC_RUN_LOG: "false" },
      timeout: 120_000,
    });
    assert.equal(res.status, 0, `negated_presence.ts failed:\n${res.stdout}\n${res.stderr}`);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("else-branch narrows bare var from optional-chain guards in both if and ternary", () => {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [] },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(
    "optchain_else.ts",
    [
      "export interface Box { tag: number; flag: boolean }",
      "export function ternaryOptChainElse(b?: Box): number {",
      "  //@ verify",
      "  return b?.tag !== 1 ? 0 : b.tag;",
      "}",
      "export function ifOptChainElse(b?: Box): number {",
      "  //@ verify",
      "  if (b?.tag !== 1) {",
      "    return 0;",
      "  } else {",
      "    return b.tag;",
      "  }",
      "}",
    ].join("\n"),
    { overwrite: true },
  );
  const resolved = resolveModule(extractModule(sf));
  // Both functions must narrow `b` to `Box` (not `Option<Box>`) inside the else branch.
  const ternFn = resolved.functions.find(f => f.name === "ternaryOptChainElse")!;
  const ternRet = ternFn.body[0];
  assert.equal(ternRet.kind, "return");
  assert.equal(ternRet.value?.kind, "conditional");
  assert.equal(ternRet.value.else.kind, "field");
  assert.deepEqual(ternRet.value.else.obj.ty, { kind: "user", name: "Box" });

  const ifFn = resolved.functions.find(f => f.name === "ifOptChainElse")!;
  const ifStmt = ifFn.body[0];
  assert.equal(ifStmt.kind, "if");
  assert.equal(ifStmt.else[0]?.kind, "return");
  assert.equal(ifStmt.else[0].value?.kind, "field");
  assert.deepEqual(ifStmt.else[0].value.obj.ty, { kind: "user", name: "Box" });

  // Must also lower cleanly through narrow + transform + Dafny emission.
  const narrowed = narrowModule(resolved);
  const { typesFile, defFile } = transformModuleDafny(narrowed);
  const merged = { ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] };
  const dfy = emitDafnyFile(merged, "optchain_else.ts");
  assert.match(dfy, /b\.value\.tag/);
});
