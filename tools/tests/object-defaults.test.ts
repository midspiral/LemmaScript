import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import type { Stmt } from "../src/ir.ts";

const cli = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));

function source(text: string) {
  const project = new Project({ compilerOptions: { strict: true, types: [], skipLibCheck: true } });
  return project.createSourceFile("object-defaults.ts", text);
}

function calls(stmts: Stmt[], depth = 0): [string, number][] {
  return stmts.flatMap(s => {
    if (s.kind === "let-bind" && s.value.kind === "app") return [[s.value.fn, depth] as [string, number]];
    if (s.kind === "match") return s.arms.flatMap(a => calls(a.body, depth + 1));
    if (s.kind === "if") return [...calls(s.then, depth + 1), ...calls(s.else, depth + 1)];
    return [];
  });
}

for (const [backend, transform] of [["Dafny", transformModuleDafny], ["Lean", transformModuleLean]] as const) {
  test(`${backend}: Option matches evaluate the scrutinee once and keep nested defaults conditional`, () => {
    const raw = extractModule(source(`
function checked(x: number): number { let y = x; y += 1; return y; }
function read(x: number | undefined): number | undefined { let y = x; y = x; return y; }
export function ordered(x: number | undefined): number { return read(x) ?? checked(0); }
export function nested(x: number | undefined, y: number | undefined): number {
  return x ?? (y ?? checked(0));
}
export function selected(map: Record<number, number>, key: number): number {
  const { [checked(key)]: value = checked(0), ...rest } = map;
  return value;
}
`));
    const { defFile } = transform(narrowModule(resolveModule(raw)));
    for (const [name, expected] of [
      ["ordered", [["read", 0], ["checked", 1]]], ["nested", [["checked", 2]]],
      ["selected", [["checked", 0], ["checked", 1]]],
    ] as const) {
      const method = defFile.decls.find(d => d.kind === "method" && d.name === name);
      assert.ok(method?.kind === "method", name);
      assert.deepEqual(calls(method.body), expected, name);
    }
  });
}

for (const [name, code, error] of [
  ["#436: a dropped object default cannot prove that the result is undefined", String.raw`
interface Options { limit?: number }
//@ requires options.limit === undefined
//@ ensures \result === undefined
export function readLimit(options: Options): number | undefined {
  const { limit = 10 } = options;
  return limit;
}
`, /postcondition could not be proved/],
  ["an unused computed binding still evaluates its default", String.raw`
export function checked(enabled: boolean): number {
  //@ requires enabled
  if (!enabled) throw new Error("unselected default");
  let result = 0;
  result += 10;
  return result;
}
export function drop(map: Record<string, number>, key: string): Record<string, number> {
  //@ requires !(key in map)
  const { [key]: unused = checked(false), ...rest } = map;
  return rest;
}
`, /precondition.*could not be proved/],
] as const) test(name, () => {
  const dir = mkdtempSync(join(tmpdir(), "lsc-object-default-"));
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
