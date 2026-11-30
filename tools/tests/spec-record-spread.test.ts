import { test } from "node:test";
import assert from "node:assert/strict";
import { Project } from "ts-morph";
import { parseExpr, renameSpecVariables } from "../src/specparser.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { DEFAULT_OPTIONS } from "../src/config.ts";

test("parseExpr supports record spreads, shorthand properties, recordMerge, and trailing commas", () => {
  assert.deepEqual(parseExpr("{ ...c, text, clock: n, }"), {
    kind: "record",
    spread: { kind: "var", name: "c" },
    fields: [
      { name: "text", value: { kind: "var", name: "text" } },
      { name: "clock", value: { kind: "var", name: "n" } },
    ],
  });

  assert.deepEqual(parseExpr("{ ...c }"), {
    kind: "var",
    name: "c",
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
`;
  const project = new Project({ useInMemoryFileSystem: true });
  const sf = project.createSourceFile("cell.ts", src);
  const typed = narrowModule(resolveModule(extractModule(sf, DEFAULT_OPTIONS, () => {})));

  const { typesFile, defFile } = transformModuleDafny(typed);
  const dafny = emitDafnyFile(
    { ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] },
    "cell.ts",
  );
  assert.match(dafny, /ensures \(changeText\(c, text, clock\) == \(if c\.deleted then c else c\.\(text := text, clock := clock\)\)\)/);
  assert.match(dafny, /ensures \(deleteCell\(c\) == c\.\(deleted := true\)\)/);

  resetLeanModule();
  const leanRes = transformModuleLean(typed);
  const lean = emitLeanFile(
    { ...leanRes.defFile, decls: [...(leanRes.typesFile?.decls ?? []), ...leanRes.defFile.decls] },
    "cell.ts",
  );
  assert.match(lean, /\{ c with text := text, clock := clock \}/);
  assert.match(lean, /\{ c with deleted := true \}/);
});
