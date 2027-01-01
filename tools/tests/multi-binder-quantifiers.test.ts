import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { parseExpr, renameSpecVariables } from "../src/specparser.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile } from "../src/lean-emit.ts";

const cli = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));

function compile(source: string): { dafny: string; lean: string } {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  const file = project.createSourceFile("/quantifiers.ts", source);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  const typed = narrowModule(resolveModule(extractModule(file)));

  const dafnyOut = transformModuleDafny(typed);
  const dafnyMod = peepholeModule(
    { ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] },
    "dafny",
  );
  const dafny = emitDafnyFile(dafnyMod, "quantifiers.ts");

  const leanOut = transformModuleLean(typed);
  const leanMod = peepholeModule(leanOut.defFile, "lean");
  const lean = emitLeanFile(leanMod, "quantifiers.ts");

  return { dafny, lean };
}

test("comma-separated forall and exists desugar identically to adjacent nested quantifiers (#488)", () => {
  assert.deepEqual(
    parseExpr("forall(r: int, u: int, 0 <= r && r < n && 0 <= u && u < n ==> cell(n, r, u) >= 0)"),
    parseExpr("forall(r: int, forall(u: int, 0 <= r && r < n && 0 <= u && u < n ==> cell(n, r, u) >= 0))"),
  );
  assert.deepEqual(
    parseExpr("exists(r: int, u: int, 0 <= r && r < n && 0 <= u && u < n && cell(n, r, u) === 0)"),
    parseExpr("exists(r: int, exists(u: int, 0 <= r && r < n && 0 <= u && u < n && cell(n, r, u) === 0))"),
  );
  assert.deepEqual(
    parseExpr("forall(a: int, b: nat, c: string, a <= b && c.length >= 0)"),
    parseExpr("forall(a: int, forall(b: nat, forall(c: string, a <= b && c.length >= 0)))"),
  );
});

test("comma-separated binders support unannotated and mixed type annotations", () => {
  assert.deepEqual(
    parseExpr("forall(r, u, r + u >= 0)"),
    parseExpr("forall(r, forall(u, r + u >= 0))"),
  );
  assert.deepEqual(
    parseExpr("forall(r: nat, u, r + u >= 0)"),
    parseExpr("forall(r: nat, forall(u, r + u >= 0))"),
  );
  assert.deepEqual(
    parseExpr("exists(r, u: nat, r === u)"),
    parseExpr("exists(r, exists(u: nat, r === u))"),
  );
});

test("single-binder quantifiers remain unambiguous with identifier, ternary, call, and nested quantifier bodies", () => {
  assert.deepEqual(parseExpr("forall(r, flag)"), {
    kind: "forall",
    var: "r",
    varType: null,
    body: { kind: "var", name: "flag" },
  });
  assert.deepEqual(parseExpr("forall(r, u ? a : b)"), {
    kind: "forall",
    var: "r",
    varType: null,
    body: {
      kind: "conditional",
      cond: { kind: "var", name: "u" },
      then: { kind: "var", name: "a" },
      else: { kind: "var", name: "b" },
    },
  });
  assert.deepEqual(parseExpr("forall(r, f(r, u))"), {
    kind: "forall",
    var: "r",
    varType: null,
    body: {
      kind: "call",
      fn: { kind: "var", name: "f" },
      args: [{ kind: "var", name: "r" }, { kind: "var", name: "u" }],
    },
  });
  assert.deepEqual(parseExpr("forall(r, exists(u, r === u))"), {
    kind: "forall",
    var: "r",
    varType: null,
    body: {
      kind: "exists",
      var: "u",
      varType: null,
      body: {
        kind: "binop",
        op: "===",
        left: { kind: "var", name: "r" },
        right: { kind: "var", name: "u" },
      },
    },
  });
});

test("malformed multi-binder quantifiers are rejected", () => {
  assert.throws(() => parseExpr("forall(r: int, r: int, r >= 0)"), /Duplicate quantifier binder 'r'/);
  assert.throws(() => parseExpr("exists(r, u, r, r === u)"), /Duplicate quantifier binder 'r'/);
  assert.throws(() => parseExpr("forall(true, x >= 0)"), /Invalid quantifier binder name 'true'/);
  assert.throws(() => parseExpr("forall(undefined: int, undefined >= 0)"), /Invalid quantifier binder name 'undefined'/);
  assert.throws(() => parseExpr("forall(i: int, undefined: int, i !== undefined)"), /Invalid quantifier binder name 'undefined'/);
  assert.throws(() => parseExpr("forall(forall: int, true)"), /Invalid quantifier binder name 'forall'/);
  assert.throws(() => parseExpr("forall(r, false, r >= 0)"), /Invalid quantifier binder name 'false'/);
  assert.throws(() => parseExpr("forall(r: int, u: int)"), /Expected punc ','/);
  assert.throws(() => parseExpr("forall(r, u,)"), /Unexpected/);
});

test("renameSpecVariables treats all comma-separated binders as bound", () => {
  const renamed = renameSpecVariables(
    "forall(r: int, u: int, r + u + n >= 0)",
    name => (name === "r" || name === "u" || name === "n" ? `${name}_1` : name),
  );
  assert.equal(renamed, "forall(r: int, u: int, r + u + n_1 >= 0)");
});

test("Dafny and Lean emission match adjacent nested quantifiers for both forall and exists (#488)", () => {
  const makeSource = (forallClause: string, existsClause: string) => `
//@ verify
export function cell(n: number, r: number, u: number): number {
  return r + u + n;
}

//@ verify
//@ ensures n >= 0 ==> ${forallClause}
//@ ensures n > 0 ==> ${existsClause}
export function checkGrid(n: number): boolean {
  return n >= 0;
}
`;

  const shorthand = compile(makeSource(
    "forall(r: int, u: int, 0 <= r && r < n && 0 <= u && u < n ==> cell(n, r, u) >= 0)",
    "exists(r: int, u: int, 0 <= r && r < n && 0 <= u && u < n && cell(n, r, u) >= 0)",
  ));
  const nested = compile(makeSource(
    "forall(r: int, forall(u: int, 0 <= r && r < n && 0 <= u && u < n ==> cell(n, r, u) >= 0))",
    "exists(r: int, exists(u: int, 0 <= r && r < n && 0 <= u && u < n && cell(n, r, u) >= 0))",
  ));

  assert.equal(shorthand.dafny, nested.dafny);
  assert.equal(shorthand.lean, nested.lean);
  assert.match(shorthand.dafny, /forall r: int, u: int ::/);
  assert.match(shorthand.dafny, /exists r: int, u: int ::/);
  assert.match(shorthand.lean, /∀ r : Int, ∀ u : Int,/);
  assert.match(shorthand.lean, /∃ r : Int, ∃ u : Int,/);
});

test("unannotated multi-binder quantifiers infer binder types from collection usage", () => {
  const { dafny } = compile(`
//@ verify
//@ ensures forall(k, v, m.has(k) && s.has(v) ==> k !== "" || v >= 0)
export function checkCollections(m: Map<string, number>, s: Set<number>): boolean {
  return true;
}
`);
  // Dafny omits `: string` on string binders while emitting `: int` for inferred number binders.
  assert.match(dafny, /forall k, v: int ::/);
});

test("explicit int binders keep negative witnesses when membership would infer nat", () => {
  const { dafny, lean } = compile(`
//@ type nat[]
export type Row = number[];

//@ verify
//@ ensures forall(r: Row, i: int, i in r || i >= 0)
//@ ensures exists(r: Row, i: int, i in r || i < 0)
//@ ensures forall(r: Row, j, j in r || j >= 0)
export function check(): boolean { return true; }
`);
  assert.match(dafny, /forall r: seq<nat>, i: int ::/);
  assert.match(dafny, /exists r: seq<nat>, i: int ::/);
  assert.match(dafny, /forall r: seq<nat>, j: nat ::/);
  assert.match(lean, /∀ i : Int,/);
  assert.match(lean, /∃ i : Int,/);
  assert.match(lean, /∀ j : Nat,/);
});

test("a quantified type parameter shadows a module alias", () => {
  const { dafny, lean } = compile(`
export type T = number[];
export function id<U>(x: U): U { return x; }
export function check<T>(xs: number[], ys: number[]): number {
  //@ requires id(xs) !== id(ys)
  //@ ensures exists(x: T, y: T, id(x) !== id(y))
  return 0;
}
`);
  assert.match(dafny, /function check<T_1>/);
  assert.match(dafny, /lemma check_ensures<T_1>/);
  assert.match(dafny, /exists x: T_1, y: T_1 ::/);
  assert.match(lean, /∃ x : T_1, ∃ y : T_1,/);
});

test("joint-quantifier checkAll verifies in Dafny with --allow-warnings=false (#488)", () => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-multi-binder-")));
  try {
    const file = join(dir, "grid.ts");
    writeFileSync(file, `//@ backend dafny

//@ verify
export function cell(n: number, r: number, u: number): number {
  return r + u + n;
}

//@ verify
//@ ensures n >= 0 ==> forall(r: int, u: int, 0 <= r && r < n && 0 <= u && u < n ==> cell(n, r, u) >= 0)
export function checkAll(n: number): boolean {
  return n >= 0;
}
`);
    const result = spawnSync(
      process.execPath,
      [cli, "check", "--backend=dafny", '--extra-flags=--allow-warnings=false', file],
      { cwd: dir, env: { ...process.env, LSC_RUN_LOG: "false" }, encoding: "utf8", timeout: 60_000 },
    );
    assert.ifError(result.error);
    const combined = result.stdout + result.stderr;
    assert.equal(result.status, 0, combined);
    assert.match(combined, /1 verified, 0 errors/);
    assert.doesNotMatch(combined, /Could not find a trigger/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
