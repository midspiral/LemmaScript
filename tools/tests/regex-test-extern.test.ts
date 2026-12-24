import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract";
import { resolveModule } from "../src/resolve";
import { narrowModule } from "../src/narrow";
import { transformModule, transformModuleDafny } from "../src/transform";
import { emitDafnyFile } from "../src/dafny-emit";
import { emitLeanFile } from "../src/lean-emit";

function compile(code: string, backend: "dafny" | "lean" = "dafny"): string {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  const file = project.createSourceFile("regex_test.ts", code);
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "test input must be valid TypeScript");
  const raw = extractModule(file, { backend });
  const typed = narrowModule(resolveModule(raw));
  if (backend === "dafny") {
    const { typesFile, defFile } = transformModuleDafny(typed);
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "regex_test.ts");
  }
  const { typesFile, defFile } = transformModule(typed);
  return `${typesFile ? emitLeanFile(typesFile, "regex_test.ts") : ""}\n${emitLeanFile(defFile, "regex_test.ts")}`;
}

test("same-named local RegExp constants in two functions get distinct predicates", () => {
  const dfy = compile(`
export function f(s: string): boolean {
  //@ skip
  const re = /^a$/;
  return re.test(s);
}

export function g(s: string): boolean {
  //@ skip
  const re = /^b$/;
  return re.test(s);
}
`);
  assert.match(dfy, /function \{:axiom\} re_test\(s: string\): bool/);
  assert.match(dfy, /function \{:axiom\} re_2_test\(s: string\): bool/);
  assert.match(dfy, /function f\(s: string\): bool[\s\S]*?re_test\(s\)/);
  assert.match(dfy, /function g\(s: string\): bool[\s\S]*?re_2_test\(s\)/);
});

test("parameter named re does not share top-level const re predicate and stays impure", () => {
  const dfy = compile(`
//@ skip
const re = /^a$/;

export function c(s: string): boolean {
  return re.test(s);
}

export function h(re: RegExp, s: string): boolean {
  return re.test(s);
}
`);
  assert.match(dfy, /function \{:axiom\} re_test\(s: string\): bool/);
  assert.match(dfy, /method \{:axiom\} re_2_test\(s: string\) returns \(res: bool\)/);
  assert.match(dfy, /function c\(s: string\): bool[\s\S]*?re_test\(s\)/);
  assert.match(dfy, /method h\(re: RegExp, s: string\) returns \(res: bool\)[\s\S]*?re_2_test\(s\)/);
});

test("new RegExp(p) with non-literal pattern and new RegExp(gRegex) are modeled as impure", () => {
  const dfy = compile(`
export function matchesParam(p: string, s: string): boolean {
  //@ skip
  const dyn = new RegExp(p);
  return dyn.test(s);
}

//@ skip
const g0 = /a/g;

export function copiesStatefulFlag(s: string): boolean {
  //@ skip
  const copy = new RegExp(g0);
  return copy.test(s);
}

export function literalStateful(s: string): boolean {
  //@ skip
  const st = new RegExp(/a/g);
  return st.test(s);
}

export function literalStateless(s: string): boolean {
  //@ skip
  const ok = new RegExp("foo", "i");
  return ok.test(s);
}
`);
  assert.match(dfy, /method \{:axiom\} dyn_test\(s: string\) returns \(res: bool\)/);
  assert.match(dfy, /method \{:axiom\} copy_test\(s: string\) returns \(res: bool\)/);
  assert.match(dfy, /method \{:axiom\} st_test\(s: string\) returns \(res: bool\)/);
  assert.match(dfy, /function \{:axiom\} ok_test\(s: string\): bool/);
});

test("spec-only top-level RegExp.test works for stateless and rejects stateful", () => {
  const dfy = compile(`
//@ skip
const rawRE = /[?&]raw$/;

//@ ensures rawRE.test(s) ==> \\result
export function alwaysTrue(s: string): boolean {
  return true;
}
`);
  assert.match(dfy, /function \{:axiom\} rawRE_test\(s: string\): bool/);
  assert.match(dfy, /rawRE_test\(s\) ==> /);

  assert.throws(
    () => compile(`
//@ skip
const statefulRE = /a/g;

//@ ensures statefulRE.test(s) ==> \\result
export function badSpec(s: string): boolean {
  return true;
}
`),
    /impure extern statefulRE\.test cannot be called from a specification/,
  );
});

test("unskipped regex literal error hints about //@ skip", () => {
  assert.throws(
    () => compile(`
const re = /a/;
export function f(s: string): boolean {
  return re.test(s);
}
`),
    /Unsupported expression: \/a\/.*\/\/@ skip/,
  );
});

test("Lean allows stateless RegExp.test and gives RegExp-specific error for stateful RegExp (no //@ pure advice)", () => {
  const lean = compile(`
//@ skip
const rawRE = /foo/;

export function check(s: string): boolean {
  return rawRE.test(s) || /bar/i.test(s);
}
`, "lean");
  assert.match(lean, /opaque rawRE_test/);
  assert.match(lean, /opaque _regex0_test/);

  assert.throws(
    () => compile(`
//@ skip
const statefulRE = /foo/g;

export function check(s: string): boolean {
  return statefulRE.test(s);
}
`, "lean"),
    (err: unknown) => {
      assert.ok(err instanceof Error);
      assert.match(err.message, /impure RegExp\.test\(\) is not supported in the Lean backend/);
      assert.doesNotMatch(err.message, /add \/\/@ pure/);
      return true;
    },
  );
});
