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
  assert.deepEqual(parseExpr("forall(r: int, flag)"), {
    kind: "forall",
    var: "r",
    varType: "int",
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

test("untyped binders can depend on a later binder without eagerly inferring the entire suffix", () => {
  const names = Array.from({ length: 22 }, (_, i) => `i${i}`);
  const chainNames = Array.from({ length: 18 }, (_, i) => `c${i}`);
  const chainBody = chainNames
    .slice(0, -2)
    .map((v, i) => `${v} in [${chainNames.slice(i + 1).join(" - ")}]`)
    .join(" || ");
  const start = performance.now();
  const { dafny } = compile(`
//@ ensures forall(${names.join(", ")}, ${names.join(" + ")} >= 0)
//@ ensures forall(${chainNames.join(", ")}, ${chainBody})
//@ ensures forall(x, row, x in row ==> row in rows)
//@ ensures forall(i, r, i in r || r in [[i]] || i in strings)
export function check(rows: string[][], strings: string[]): boolean { return true; }
`);
  const elapsedMs = performance.now() - start;
  assert.ok(elapsedMs < 2000, `dependent binder inference took ${elapsedMs.toFixed(1)}ms`);
  assert.match(dafny, /i21: int ::/);
  assert.match(dafny, /c17: int ::/);
  assert.match(dafny, /forall x, row: seq<string> ::/);
  assert.match(dafny, /forall i, r: seq<string> ::/);
});

test("explicit int binders keep negative witnesses and emit signed Lean membership over nat collections", () => {
  const { dafny, lean } = compile(`
//@ type nat[]
export type Row = number[];
//@ type Set<nat>
export type NatSet = Set<number>;
//@ type Map<nat, string>
export type NatMap = Map<number, string>;

//@ verify
//@ ensures forall(i: int, i in r || i >= 0)
//@ ensures exists(i: int, i in r || i < 0)
//@ ensures forall(i: int, r.includes(i) ==> i >= 0)
//@ ensures forall(j, j in r || j >= 0)
//@ ensures forall(k: int, k in s || s.has(k) || m.has(k))
//@ ensures forall(i: int, (i - 1) in r ==> i >= 1)
export function check(r: Row, s: NatSet, m: NatMap): boolean {
  return true;
}
`);
  assert.match(dafny, /forall i: int ::/);
  assert.match(dafny, /exists i: int ::/);
  assert.match(dafny, /forall j: nat ::/);
  assert.match(lean, /∀ i : Int, i ≥ 0 ∧ r\.contains i\.toNat ∨ i ≥ 0/);
  assert.match(lean, /∃ i : Int, i ≥ 0 ∧ r\.contains i\.toNat ∨ i < 0/);
  assert.match(lean, /∀ i : Int, i ≥ 0 ∧ r\.contains i\.toNat → i ≥ 0/);
  assert.match(lean, /∀ j : Nat, r\.contains j ∨ j ≥ 0/);
  assert.match(lean, /k ≥ 0 ∧ s\.contains k\.toNat/);
  assert.match(lean, /k ≥ 0 ∧ m\.contains k\.toNat/);
  assert.match(lean, /\(let _m\d+ : Int := \(i : Int\) - \(1 : Int\); _m\d+ ≥ 0 ∧ r\.contains _m\d+\.toNat\)/);
});

test("inner shadowed binder overrides outer collection type during quantifier inference", () => {
  const { dafny, lean } = compile(`
//@ type nat[]
export type Nats = number[];
export type Ints = number[];

//@ verify
//@ ensures forall(i, forall(r, r in ys ==> i in r || i >= 0))
export function check(r: Nats, ys: Ints[]): boolean { return true; }
`);
  assert.match(dafny, /forall i: int, r': seq<int> ::/);
  assert.match(lean, /∀ i : Int, ∀ r' : Array Int,/);
});

test("Dafny rejects false proofs for explicit int and shadowed quantifiers", async t => {
  const cases = [
    {
      name: "explicit int binder over nat[] keeps -1 as counterexample",
      source: `//@ backend dafny
//@ type nat[]
export type Row = number[];
export function check(r: Row): boolean {
  //@ ensures forall(i: int, i in r || i >= 0)
  return true;
}
`,
    },
    {
      name: "inner shadowed Ints binder keeps -1 as counterexample",
      source: `//@ backend dafny
//@ type nat[]
export type Nats = number[];
export type Ints = number[];
export function check(r: Nats, ys: Ints[]): boolean {
  //@ ensures forall(i, forall(r, r in ys ==> i in r || i >= 0))
  return true;
}
`,
    },
    {
      name: "circular binder inference does not capture outer shadowed nat parameter (bindI)",
      source: `//@ backend dafny
export function f(i: number, j: number): boolean {
  //@ type i nat
  //@ ensures forall(i, r, i in r || i >= 0 || r in [[i]])
  return true;
}
`,
    },
    {
      name: "circular binder inference behaves identically under alpha-renaming (bindJ)",
      source: `//@ backend dafny
export function f(i: number, j: number): boolean {
  //@ type i nat
  //@ ensures forall(j, r, j in r || j >= 0 || r in [[j]])
  return true;
}
`,
    },
    {
      name: "circular binder inference with later int anchor does not capture outer nat (bindAnchored)",
      source: `//@ backend dafny
export function f(i: number, xs: number[]): boolean {
  //@ type i nat
  //@ ensures forall(i, r, i in r || i >= 0 || r in [[i]] || i in xs)
  return true;
}
`,
    },
  ];
  for (const { name, source } of cases) await t.test(name, () => {
    const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-quant-sound-")));
    try {
      const file = join(dir, "main.ts");
      writeFileSync(file, source, "utf8");
      const result = spawnSync(
        process.execPath,
        [cli, "check", "--backend=dafny", "--time-limit=10", file],
        { cwd: dir, env: { ...process.env, LSC_RUN_LOG: "false" }, encoding: "utf8", timeout: 60_000 },
      );
      assert.ifError(result.error);
      const combined = result.stdout + result.stderr;
      assert.doesNotMatch(combined, /could not run `dafny`/i, combined);
      assert.equal(result.status, 1, combined);
      assert.match(combined, /postcondition could not be proved/);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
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

test("Lean signed nat membership keeps receiver references to the spec binder", () => {
  const { lean } = compile(`
//@ type nat[]
export type Row = number[];
export function f(r: Row, s: Row): boolean {
  //@ requires 0 in r
  //@ ensures forall(_m1: int, (_m1 === 0 ? r : s).includes(1 - 1))
  return true;
}
`);
  // For r = [0], s = [], the witness _m1 = 1 must still select s.
  assert.match(lean, /∀ _m1 : Int, \(let (\w+'*) : Int := .*?; \1 ≥ 0 ∧ \(if _m1 = 0 then r else s\)\.contains \1\.toNat/);
  assert.doesNotMatch(lean, /let _m1 :/);
});

test("Lean guarded nat map lookups narrow an explicit int key for both spellings", () => {
  const { lean } = compile(`
//@ type Map<nat, number>
export type M = Map<number, number>;
export function f(m: M): boolean {
  //@ ensures forall(k: int, m.has(k) ==> m.get(k) === m.get(k))
  //@ ensures forall(k: int, k in m ==> m[k] === m[k])
  return true;
}
`);
  assert.equal(lean.match(/∀ k : Int, ∀ \(_h\d+ : k ≥ 0 ∧ m\.contains k\.toNat\)/g)?.length, 2);
  assert.equal(lean.match(/m\.get! \(_root_\.LemmaScript\.checkedToNat \(k\)\)/g)?.length, 4);
});
