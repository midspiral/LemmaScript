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
    /object spread with an optional or nullish operand is not supported/,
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
    /object spread with an optional or nullish operand is not supported/,
  );

  // Valid TS: spreading an optional all-optional record produces `{}` on undefined,
  // not `undefined`, so extract+resolve must not erase `{ ...c }` to `c`.
  const optExprTs = `
export interface OptCell { id?: string; text?: string }
//@ ensures \\result === c
export function keepOpt(c: OptCell | undefined): OptCell | undefined {
  return { ...c };
}
`;
  assert.throws(
    () => compileDafny(optExprTs, "opt_expr.ts", true),
    /object spread with an optional or nullish operand is not supported/,
  );

  const primSpecTs = `
//@ ensures \\result === { ...n }
export function bad(n: number): number {
  return n;
}
`;
  assert.throws(
    () => compileDafny(primSpecTs, "prim_spec.ts", true),
    /object spread operand must be a known record, union, or map type/,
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

test("named-field spread on a string-keyed Record lowers like a computed-key map update", () => {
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
`;
  const dafny = compileDafny(src, "map_named_spread.ts", true);
  assert.match(dafny, /ensures \(setCountNamed\(m\) == m\["count" := 1\]\)/);
  assert.match(dafny, /ensures \(setCountComputed\(m\) == m\["count" := 1\]\)/);
  assert.match(dafny, /m\["count" := count\]\[k := 2\]\["extra" := 3\]/);
  const res = verifyDafny(dafny);
  assert.equal(res.status, 0, `expected named-field map spread to verify:\n${dafny}\n${res.output}`);

  const lean = compileLean(src, "map_named_spread.ts", true);
  assert.match(lean, /m\.insert "count" 1/);
  assert.match(lean, /\(\(m\.insert "count" count\)\.insert k 2\)\.insert "extra" 3/);

  // Non-string-keyed map with named fields is still rejected.
  const numMapTs = `
export function badNumMap(m: Record<number, string>): Record<number, string> {
  //@ ensures \\result === { ...m, count: "x" }
  return m;
}
`;
  assert.throws(
    () => compileDafny(numMapTs, "num_map.ts", true),
    /object spread with named fields requires a string-keyed map/,
  );

  // Optional map spread is still rejected.
  const optMapTs = `
export function badOptMap(m: Record<string, number> | undefined): Record<string, number> | undefined {
  //@ ensures \\result === { ...m, count: 1 }
  return m;
}
`;
  assert.throws(
    () => compileDafny(optMapTs, "opt_map.ts", true),
    /object spread with an optional or nullish operand is not supported/,
  );
});
