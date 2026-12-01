import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { parseExpr, renameSpecVariables } from "../src/specparser.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { DEFAULT_OPTIONS } from "../src/config.ts";

function compileModule(src: string, fileName = "repro.ts", checkTs = false) {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, src, { overwrite: true });
  if (checkTs) {
    const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
    assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  }
  return narrowModule(resolveModule(extractModule(sf, DEFAULT_OPTIONS, () => {})));
}

function compileDafny(src: string, fileName = "repro.ts", checkTs = false): string {
  const typed = compileModule(src, fileName, checkTs);
  const { typesFile, defFile } = transformModuleDafny(typed);
  const optTypes = typesFile ? peepholeModule(typesFile, "dafny") : null;
  const optDef = peepholeModule(defFile, "dafny");
  return emitDafnyFile(
    { ...optDef, decls: [...(optTypes?.decls ?? []), ...optDef.decls] },
    fileName,
  );
}

function compileLean(src: string, fileName = "repro.ts", checkTs = false): string {
  const typed = compileModule(src, fileName, checkTs);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(typed);
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return emitLeanFile(
    { ...optDef, decls: [...(optTypes?.decls ?? []), ...optDef.decls] },
    fileName,
  );
}

function verifyDafny(dfyText: string): { status: number | null; output: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-spec-spread-"));
  try {
    const file = join(dir, "repro.dfy");
    writeFileSync(file, dfyText);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit:15", file], {
      encoding: "utf8",
      timeout: 60_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: `${res.stdout ?? ""}\n${res.stderr ?? ""}` };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("parseExpr supports record spreads, shorthand properties, recordMerge, and trailing commas", () => {
  assert.deepEqual(parseExpr("{ ...c, text, clock: n, }"), {
    kind: "record",
    spread: { kind: "var", name: "c" },
    fields: [
      { name: "text", value: { kind: "var", name: "text" } },
      { name: "clock", value: { kind: "var", name: "n" } },
    ],
  });

  // Preserve the spread operand until resolution knows its type.
  assert.deepEqual(parseExpr("{ ...c }"), {
    kind: "record",
    spread: { kind: "var", name: "c" },
    fields: [],
  });

  assert.deepEqual(parseExpr("{ ...a, ...b }"), {
    kind: "recordMerge",
    base: { kind: "var", name: "a" },
    override: { kind: "var", name: "b" },
  });

  assert.deepEqual(parseExpr("{ text, done: false }"), {
    kind: "record",
    spread: null,
    fields: [
      { name: "text", value: { kind: "var", name: "text" } },
      { name: "done", value: { kind: "bool", value: false } },
    ],
  });

  // Preserve the update boundary when spreading a literal so outer fields win.
  assert.deepEqual(parseExpr('{ ...{ kind: "a", x: 0 }, kind: "b" }'), {
    kind: "record",
    spread: {
      kind: "record",
      spread: null,
      fields: [
        { name: "kind", value: { kind: "str", value: "a" } },
        { name: "x", value: { kind: "num", value: 0 } },
      ],
    },
    fields: [{ name: "kind", value: { kind: "str", value: "b" } }],
  });

  // Later duplicate key in the same literal overrides the earlier one.
  assert.deepEqual(parseExpr('{ kind: "a", x: 0, kind: "b" }'), {
    kind: "record",
    spread: null,
    fields: [
      { name: "x", value: { kind: "num", value: 0 } },
      { name: "kind", value: { kind: "str", value: "b" } },
    ],
  });
});

test("renameSpecVariables preserves field keys when renaming shorthand properties", () => {
  const renamed = renameSpecVariables(
    "\\result === { ...c, text, clock: clock }",
    name => (name === "c" ? "c_2" : name === "text" ? "text_2" : name === "clock" ? "clock_2" : name),
  );
  assert.equal(renamed, "\\result === { ...c_2, text: text_2, clock: clock_2 }");

  // Bound quantifier variables stay untouched in shorthand position too.
  const quantified = renameSpecVariables(
    "forall(x, { ...c, x, y } === c)",
    name => `${name}_2`,
  );
  assert.equal(quantified, "forall(x, { ...c_2, x, y: y_2 } === c_2)");
});

test("annotation record spreads lower cleanly to Dafny and Lean", () => {
  const src = `
export interface Cell {
  id: string;
  deleted: boolean;
  text: string;
  clock: number;
}

export function changeText(c: Cell, text: string, clock: number): Cell {
  //@ ensures \\result === (c.deleted ? c : { ...c, text, clock })
  return c.deleted ? c : { ...c, text, clock };
}

export function deleteCell(c: Cell): Cell {
  //@ ensures \\result === { ...c, deleted: true }
  return { ...c, deleted: true };
}

export function cloneCell(c: Cell): Cell {
  //@ ensures \\result === { ...c }
  return { ...c };
}
`;
  const dafny = compileDafny(src, "cell.ts", true);
  assert.match(dafny, /ensures \(changeText\(c, text, clock\) == \(if c\.deleted then c else c\.\(text := text, clock := clock\)\)\)/);
  assert.match(dafny, /ensures \(deleteCell\(c\) == c\.\(deleted := true\)\)/);
  assert.match(dafny, /ensures \(cloneCell\(c\) == c\)/);

  const lean = compileLean(src, "cell.ts", true);
  assert.match(lean, /\{ c with text := text, clock := clock \}/);
  assert.match(lean, /\{ c with deleted := true \}/);
  assert.doesNotMatch(lean, /\{ c with\s*\}/);
});

test("outer field wins over spread literal in both annotations and expressions", () => {
  const wrongVariantSpecTs = `
export type U = { kind: "a"; x: number } | { kind: "b"; x: number };

//@ ensures \\result === { ...{ kind: "a", x: 0 }, kind: "b" }
export function make(): U {
  return { kind: "a", x: 0 };
}
`;
  const wrongDafny = compileDafny(wrongVariantSpecTs, "wrong_variant.ts", true);
  assert.match(wrongDafny, /ensures \(make\(\) == b\(/);
  const wrongRes = verifyDafny(wrongDafny);
  assert.notEqual(wrongRes.status, 0, `make() returning a(0) must fail verification!\n${wrongDafny}\n${wrongRes.output}`);
  assert.match(wrongRes.output, /postcondition could not be proved|might not hold/);

  const wrongLean = compileLean(wrongVariantSpecTs, "wrong_variant.ts", true);
  assert.match(wrongLean, /U\.b /);

  const rightVariantSpecTs = `
export type U = { kind: "a"; x: number } | { kind: "b"; x: number };

//@ ensures \\result === { ...{ kind: "a", x: 0 }, kind: "b" }
export function make(): U {
  return { kind: "b", x: 0 };
}

//@ ensures \\result.kind === "b" && \\result.x === 0
export function makeFromExpr(): U {
  return { ...{ kind: "a", x: 0 }, kind: "b" };
}
`;
  const rightDafny = compileDafny(rightVariantSpecTs, "right_variant.ts", true);
  const rightRes = verifyDafny(rightDafny);
  assert.equal(rightRes.status, 0, `expected verification to pass:\n${rightDafny}\n${rightRes.output}`);

  const wrongExprSpecTs = `
export type U = { kind: "a"; x: number } | { kind: "b"; x: number };

//@ ensures \\result.kind === "a"
export function makeFromExpr(): U {
  return { ...{ kind: "a", x: 0 }, kind: "b" };
}
`;
  const wrongExprDafny = compileDafny(wrongExprSpecTs, "wrong_expr_variant.ts", true);
  const wrongExprRes = verifyDafny(wrongExprDafny);
  assert.notEqual(wrongExprRes.status, 0, `expression spread overriding kind must fail kind === "a"!\n${wrongExprDafny}\n${wrongExprRes.output}`);
  assert.match(wrongExprRes.output, /postcondition could not be proved|might not hold/);
});

test("spreading optional, nullish, or non-object operands is rejected in annotations and expressions", () => {
  const optSpecTs = `
export interface Cell { id: string; text: string }
//@ ensures \\result === { ...c }
export function keep(c: Cell | undefined): Cell | undefined {
  return c;
}
`;
  assert.throws(
    () => compileDafny(optSpecTs, "opt_spec.ts", true),
    /cannot spread optional .* without supplying required field\(s\): id, text/,
  );

  const nullSpecTs = `
export interface Cell { id: string; text: string }
//@ ensures \\result === { ...c }
export function keep(c: Cell | null): Cell | null {
  return c;
}
`;
  assert.throws(
    () => compileDafny(nullSpecTs, "null_spec.ts", true),
    /cannot spread optional .* without supplying required field\(s\): id, text/,
  );

  // Required nullable key (`x: number | null`, no `?`): `{ ...undefined }.x` is
  // `undefined` at runtime, NOT `null`, so absent branch must not fabricate Cell(None).
  const reqNullKeyTs = `
export interface Cell { x: number | null }
export function missing(c: Cell | undefined): boolean {
  //@ ensures c === undefined ==> \\result
  return ({ ...c }).x === null;
}
`;
  assert.throws(
    () => compileDafny(reqNullKeyTs, "req_null_key.ts", true),
    /cannot spread optional .* without supplying required field\(s\): x/,
  );

  // Same for a discriminated union variant with a required nullable key.
  const reqNullVariantTs = `
export type U = { kind: "a"; x: number | null } | { kind: "b"; x: number | null };
export function missingVariant(u: U | undefined): boolean {
  //@ ensures u === undefined ==> ({ ...u, kind: "b" }).x === null
  return u === undefined;
}
`;
  assert.throws(
    () => compileDafny(reqNullVariantTs, "req_null_variant.ts", true),
    /cannot spread optional/,
  );

  // Optional nullable key (`x?: number | null`): absent branch yields Nullish.Undefined,
  // so `({ ...c }).x === null` is false when `c === undefined` and `=== undefined` is true.
  const optNullKeyTs = `
export interface OptNullCell { x?: number | null }
//@ ensures c === undefined ==> !\\result
export function isNullWhenPresent(c: OptNullCell | undefined): boolean {
  return ({ ...c }).x === null;
}
`;
  const optNullDafny = compileDafny(optNullKeyTs, "opt_null_key.ts", true);
  const optNullRes = verifyDafny(optNullDafny);
  assert.equal(optNullRes.status, 0, `expected optional nullable key spread to verify:\n${optNullDafny}\n${optNullRes.output}`);

  // Valid TS: spreading an optional all-optional record lowers to a match with
  // an empty OptCell on None — never erased to `c` — so Dafny rejects `=== c`
  // and verifies the true contract.
  const optExprFalseTs = `
export interface OptCell { id?: string; text?: string }
//@ ensures \\result === c
export function keepOpt(c: OptCell | undefined): OptCell | undefined {
  return { ...c };
}
`;
  const optExprFalseDafny = compileDafny(optExprFalseTs, "opt_expr_false.ts", true);
  const optExprFalseRes = verifyDafny(optExprFalseDafny);
  assert.notEqual(optExprFalseRes.status, 0, `keepOpt returning { ...c } must fail \\result === c!\n${optExprFalseDafny}\n${optExprFalseRes.output}`);
  assert.match(optExprFalseRes.output, /postcondition could not be proved|might not hold/);

  const optExprTrueTs = `
export interface OptCell { id?: string; text?: string }
//@ ensures c === undefined ==> \\result.id === undefined && \\result.text === undefined
//@ ensures c !== undefined ==> \\result === c
export function cloneOpt(c: OptCell | undefined): OptCell {
  return { ...c };
}

export interface Cell { id: string; text: string; extra?: number }
//@ ensures \\result.id === "1" && \\result.text === "hi"
//@ ensures c === undefined ==> \\result.extra === undefined
//@ ensures c !== undefined ==> \\result.extra === c.extra
export function fillRequired(c: Cell | undefined): Cell {
  return { ...c, id: "1", text: "hi" };
}
`;
  const optExprTrueDafny = compileDafny(optExprTrueTs, "opt_expr_true.ts", true);
  const optExprTrueRes = verifyDafny(optExprTrueDafny);
  assert.equal(optExprTrueRes.status, 0, `expected optional record spreads to verify:\n${optExprTrueDafny}\n${optExprTrueRes.output}`);
  const optExprTrueLean = compileLean(optExprTrueTs, "opt_expr_true.ts", true);
  assert.match(optExprTrueLean, /id := none, text := none/);

  const primSpecTs = `
//@ ensures \\result === { ...n }
export function bad(n: number): number {
  return n;
}
`;
  assert.throws(
    () => compileDafny(primSpecTs, "prim_spec.ts", true),
    /cannot spread non-object operand of type/,
  );

  // Narrowed optional operand is known to be a Cell and lowers soundly.
  const narrowedSpecTs = `
export interface Cell { id: string; text: string }
//@ ensures c !== undefined ==> \\result === { ...c }
export function keepNarrowed(c: Cell | undefined): Cell | undefined {
  return c;
}
`;
  const narrowedDafny = compileDafny(narrowedSpecTs, "narrowed_spec.ts", true);
  const narrowedRes = verifyDafny(narrowedDafny);
  assert.equal(narrowedRes.status, 0, `expected narrowed spread to verify:\n${narrowedDafny}\n${narrowedRes.output}`);
});

test("map spread with computed key inside a record-returning function keeps map type", () => {
  const src = `
export interface ClientState {
  baseVersions: Record<string, number>;
}

export interface MultiClientState {
  client: ClientState;
}

//@ ensures \\result.client.baseVersions[projectId] === version
export function recordVersion(
  state: MultiClientState,
  projectId: string,
  version: number,
): MultiClientState {
  const nextVersions = { ...state.client.baseVersions, [projectId]: version };
  return { ...state, client: { ...state.client, baseVersions: nextVersions } };
}
`;
  const dafny = compileDafny(src, "map_spread.ts", true);
  assert.match(dafny, /baseVersions\[projectId := version\]/);
  const res = verifyDafny(dafny);
  assert.equal(res.status, 0, `expected map spread with computed key to verify:\n${dafny}\n${res.output}`);
});

test("named-field and optional spreads on a Record lower soundly to map updates", () => {
  const src = `
export function setCountNamed(m: Record<string, number>): Record<string, number> {
  //@ ensures \\result === { ...m, count: 1 }
  return { ...m, count: 1 };
}

export function setCountComputed(m: Record<string, number>): Record<string, number> {
  //@ ensures \\result === { ...m, count: 1 }
  return { ...m, ["count"]: 1 };
}

export function setMultiple(m: Record<string, number>, k: string, count: number): Record<string, number> {
  //@ ensures \\result["count"] === (k === "count" ? 2 : count)
  //@ ensures \\result["extra"] === 3
  return { ...m, count, [k]: 2, extra: 3 };
}

export function setOptMap(m: Record<string, number> | undefined): Record<string, number> {
  //@ ensures \\result["count"] === 1
  //@ ensures m === undefined ==> \\result === { ...undefined, count: 1 }
  return { ...m, count: 1 };
}
`;
  const dafny = compileDafny(src, "map_named_spread.ts", true);
  assert.match(dafny, /ensures \(setCountNamed\(m\) == m\["count" := 1\]\)/);
  assert.match(dafny, /ensures \(setCountComputed\(m\) == m\["count" := 1\]\)/);
  assert.match(dafny, /m\["count" := count\]\[k := 2\]\["extra" := 3\]/);
  const res = verifyDafny(dafny);
  assert.equal(res.status, 0, `expected named-field and optional map spreads to verify:\n${dafny}\n${res.output}`);

  const lean = compileLean(src, "map_named_spread.ts", true);
  assert.match(lean, /m\.insert "count" 1/);
  assert.match(lean, /\(\(m\.insert "count" count\)\.insert k 2\)\.insert "extra" 3/);
  assert.match(lean, /\(match m with \| \.some _sp\d+ => _sp\d+ \| \.none => ∅\)\.insert "count" 1/);

  // Optional map spread lowers to a non-optional map, so `m === { ...m }` is
  // false when `m` is `undefined`.
  const optMapFalseTs = `
export function optMapEqualsSpread(m: Record<string, number> | undefined): boolean {
  //@ ensures \\result === (m === { ...m })
  return true;
}
`;
  const optMapFalseDafny = compileDafny(optMapFalseTs, "opt_map_false.ts", true);
  const optMapFalseRes = verifyDafny(optMapFalseDafny);
  assert.notEqual(optMapFalseRes.status, 0, `m === { ...m } must fail when m can be undefined!\n${optMapFalseDafny}\n${optMapFalseRes.output}`);
  assert.match(optMapFalseRes.output, /postcondition could not be proved|might not hold/);
});
