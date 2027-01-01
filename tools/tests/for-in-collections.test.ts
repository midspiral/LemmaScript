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
import { peepholeModule } from "../src/peephole.ts";

function generate(text: string, backend: "dafny" | "lean") {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [] },
  });
  const file = project.createSourceFile("/for_in.ts", text);
  const diags = project.getPreEmitDiagnostics();
  assert.equal(diags.length, 0, project.formatDiagnosticsWithColorAndContext(diags));
  const mod = narrowModule(resolveModule(extractModule(file)));
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  const output = peepholeModule({ ...defFile, decls: [...typesFile?.decls ?? [], ...defFile.decls] }, backend);
  resetLeanModule();
  return backend === "dafny" ? emitDafnyFile(output) : emitLeanFile(output);
}

function verify(text: string) {
  const dfy = generate(text, "dafny");
  const dir = mkdtempSync(join(tmpdir(), "lsc-for-in-"));
  try {
    const file = join(dir, "for_in.dfy");
    writeFileSync(file, dfy);
    const stdlib = dfy.includes("Std.") ? ["--standard-libraries"] : [];
    const result = spawnSync("dafny", ["verify", ...stdlib, "--verification-time-limit=15", file], {
      encoding: "utf8", timeout: 120_000,
    });
    assert.ifError(result.error);
    return { status: result.status, output: result.stdout + result.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("for...in over an array binds index strings, not elements (#423)", () => {
  const firstKey = (expected: string) => `
//@ requires arr.length === 1 && arr[0] === "foo"
//@ ensures \\result === "${expected}"
export function firstKey(arr: string[]): string {
  for (const k in arr) { return k; }
  return "${expected}";
}`;
  const actual = verify(firstKey("0"));
  assert.equal(actual.status, 0, actual.output);
  const element = verify(firstKey("foo"));
  assert.notEqual(element.status, 0, element.output);
  assert.match(element.output, /postcondition could not be proved/);
});

test("the hidden array element does not capture user names", () => {
  const { status, output } = verify(`
//@ requires arr.length === 1 && arr[0] === 7 && _ === 5 && _k_elem === 5
//@ ensures \\result === 10
export function f(arr: number[], _: number, _k_elem: number): number {
  for (const k in arr) { return _ + _k_elem; }
  return 10;
}`);
  assert.equal(status, 0, output);
});

test("an array declared only by a //@ type override binds index strings too", () => {
  const firstKey = (expected: string) => `
interface Cfg { items: string[] }
//@ requires arr.length === 1 && arr[0] === "foo"
//@ ensures \\result === "${expected}"
export function direct(arr: any): string {
  //@ type arr string[]
  for (const k in arr) { return k; }
  return "${expected}";
}
//@ requires c.items.length === 1 && c.items[0] === "foo"
//@ ensures \\result === "${expected}"
export function field(c: any): string {
  //@ type c Cfg
  for (const k in c.items) { return k; }
  return "${expected}";
}`;
  const actual = verify(firstKey("0"));
  assert.equal(actual.status, 0, actual.output);
  const element = verify(firstKey("foo"));
  assert.equal(element.output.match(/postcondition could not be proved/g)?.length, 2, element.output);
});

test("for...in over a Set or Map is rejected, since JavaScript enumerates no entries", () => {
  for (const [type, override] of [
    ["Set<string>"], ["ReadonlyMap<string, number>"], ["Map<string, number> | Record<string, number>"], ["any", "Set<string>"],
  ]) {
    for (const backend of ["dafny", "lean"] as const) {
      assert.throws(() => generate(`
export function f(xs: ${type}): number {
  ${override ? `//@ type xs ${override}` : ""}
  let n = 0;
  for (const k in xs) { n = n + 1; }
  return n;
}`, backend), /Unsupported for\.\.\.in over a Set/, type);
    }
  }
});
