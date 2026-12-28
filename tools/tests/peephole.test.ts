import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { peepholeModule } from "../src/peephole.ts";
import { pCtor, type Expr, type Module } from "../src/ir.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

const variable = (name: string): Expr => ({ kind: "var", name });
const identity = (name: string): Expr => ({
  kind: "if", cond: variable(name),
  then: { kind: "bool", value: true }, else: { kind: "bool", value: false },
});

function optimize(expr: Expr, backend: "dafny" | "lean" = "dafny"): Expr {
  const mod: Module = {
    comment: "", imports: [], options: [],
    decls: [{ kind: "const", name: "result", type: { kind: "unknown" }, value: expr }],
  };
  const result = peepholeModule(mod, backend).decls[0];
  assert.ok(result.kind === "const");
  return result.value;
}

test("Dafny simplifies multiple and nested constructor arguments like direct expressions", () => {
  const empty: Expr = { kind: "constructor", name: "none", type: "Option", args: [] };
  const unchanged: Expr = { kind: "binop", op: "+", left: variable("x"), right: { kind: "num", value: 1 } };
  const input: Expr = {
    kind: "constructor", name: "bundle", type: "Bundle",
    args: [
      identity("p"), empty,
      { kind: "constructor", name: "some", type: "Option", args: [identity("q")] },
      { kind: "arrayLiteral", elems: [identity("r"), unchanged] },
    ],
  };
  const original = structuredClone(input);
  assert.deepEqual(optimize(identity("p")), variable("p"));
  assert.deepEqual(optimize(input), {
    kind: "constructor", name: "bundle", type: "Bundle",
    args: [
      variable("p"), empty,
      { kind: "constructor", name: "some", type: "Option", args: [variable("q")] },
      { kind: "arrayLiteral", elems: [variable("r"), unchanged] },
    ],
  });
  assert.deepEqual(input, original, "the pass must not mutate its input");
});

const mapType = { kind: "map", key: { kind: "string" }, value: { kind: "int" } } as const;
const get: Expr = {
  kind: "methodCall", obj: variable("values"), objTy: mapType, method: "get",
  args: [{ kind: "str", value: "key" }], monadic: false,
};
const lookup: Expr = {
  kind: "match", scrutinee: get, arms: [
    { pattern: pCtor("none"), body: { kind: "num", value: 0 } },
    {
      pattern: pCtor("some", "value"),
      body: { kind: "let", name: "value", value: { kind: "num", value: 7 }, body: variable("value") },
    },
  ],
};
const rewrittenLookup: Expr = {
  kind: "if",
  cond: {
    kind: "methodCall", obj: variable("values"), objTy: mapType, method: "has",
    args: [{ kind: "str", value: "key" }], monadic: false,
  },
  then: {
    kind: "let", name: "value",
    value: { kind: "index", arr: variable("values"), idx: { kind: "str", value: "key" } },
    body: { kind: "let", name: "value", value: { kind: "num", value: 7 }, body: variable("value") },
  },
  else: { kind: "num", value: 0 },
};

for (const backend of ["dafny", "lean"] as const) {
  for (const usedIn of ["some", "none", "neither"] as const) {
    test(`${backend} collapses a statement map-get binding only when neither arm uses it (${usedIn})`, () => {
      const input: Module = {
        comment: "", imports: [], options: [],
        decls: [{
          kind: "method", name: "lookup", typeParams: [],
          params: [{ name: "values", type: mapType }],
          returnType: { kind: "optional", inner: { kind: "int" } },
          requires: [], ensures: [], decreases: null,
          body: [
            { kind: "let", name: "cached", type: { kind: "optional", inner: { kind: "int" } }, mutable: false, value: get },
            { kind: "match", scrutinee: variable("cached"), arms: [
              { pattern: pCtor("some", "value"), body: [{ kind: "return", value: usedIn === "some"
                ? variable("cached") : { kind: "constructor", name: "some", type: "Option", args: [variable("value")] } }] },
              { pattern: pCtor("none"), body: [{ kind: "return", value: usedIn === "none"
                ? variable("cached") : { kind: "constructor", name: "none", type: "Option", args: [] } }] },
            ] },
          ],
        }],
      };
      const optimized = peepholeModule(input, backend);
      if (usedIn !== "neither") {
        assert.deepEqual(optimized, input, "a branch still needs the original Option binding");
      } else {
        const decl = optimized.decls[0];
        assert.ok(decl.kind === "method");
        assert.equal(decl.body.length, 1, "an unused Option binding should still be removed");
        assert.equal(decl.body[0].kind, "if");
      }
    });
  }

  test(`${backend} rewrites nested map lookups with their existing binders and shadowing`, () => {
    const input: Expr = {
      kind: "constructor", name: "box", type: "Box", args: [
        lookup,
        { kind: "mapLiteral", entries: [
          { key: lookup, value: { kind: "constructor", name: "some", type: "Option", args: [lookup] } },
        ] },
      ],
    };
    assert.deepEqual(optimize(input, backend), {
      kind: "constructor", name: "box", type: "Box", args: [
        rewrittenLookup,
        { kind: "mapLiteral", entries: [
          { key: rewrittenLookup, value: { kind: "constructor", name: "some", type: "Option", args: [rewrittenLookup] } },
        ] },
      ],
    });
  });

  test(`${backend} keeps a map-get binding used inside a nested match arm`, () => {
    const retained: Expr = {
      kind: "let", name: "cached", value: get,
      body: { kind: "match", scrutinee: variable("cached"), arms: [
        {
          pattern: pCtor("some", "value"),
          body: { kind: "constructor", name: "pair", args: [variable("value"), variable("cached")] },
        },
        { pattern: pCtor("none"), body: { kind: "constructor", name: "empty", args: [] } },
      ] },
    };
    const input: Expr = {
      kind: "mapLiteral", entries: [
        { key: retained, value: { kind: "constructor", name: "box", args: [retained] } },
      ],
    };
    assert.deepEqual(optimize(input, backend), input);
  });
}

test("Lean leaves Dafny-only Boolean rules disabled at every new child position", () => {
  const input: Expr = {
    kind: "constructor", name: "box", args: [
      identity("p"),
      { kind: "mapLiteral", entries: [{ key: identity("q"), value: identity("r") }] },
    ],
  };
  assert.deepEqual(optimize(input, "lean"), input);
  assert.deepEqual(optimize(input, "dafny"), {
    kind: "constructor", name: "box", args: [
      variable("p"),
      { kind: "mapLiteral", entries: [{ key: variable("q"), value: variable("r") }] },
    ],
  });
  assert.deepEqual(optimize(input, "lean"), input, "backend selection must not leak between calls");
});

test("Dafny simplifies all map keys and values recursively without reordering entries", () => {
  const unchanged: Expr = { kind: "app", fn: "unchanged", args: [variable("x")] };
  const input: Expr = {
    kind: "mapLiteral", entries: [
      { key: identity("p"), value: identity("q") },
      {
        key: { kind: "unop", op: "¬", expr: identity("r") },
        value: { kind: "constructor", name: "some", args: [identity("s")] },
      },
      {
        key: { kind: "str", value: "nested" },
        value: { kind: "mapLiteral", entries: [{ key: identity("t"), value: identity("u") }] },
      },
      { key: { kind: "str", value: "untouched" }, value: unchanged },
    ],
  };
  const original = structuredClone(input);
  assert.deepEqual(optimize(input), {
    kind: "mapLiteral", entries: [
      { key: variable("p"), value: variable("q") },
      {
        key: { kind: "unop", op: "¬", expr: variable("r") },
        value: { kind: "constructor", name: "some", args: [variable("s")] },
      },
      {
        key: { kind: "str", value: "nested" },
        value: { kind: "mapLiteral", entries: [{ key: variable("t"), value: variable("u") }] },
      },
      { key: { kind: "str", value: "untouched" }, value: unchanged },
    ],
  });
  assert.deepEqual(optimize({ kind: "mapLiteral", entries: [] }), { kind: "mapLiteral", entries: [] });
  assert.deepEqual(input, original, "the pass must not mutate its input");
});

function sourceModule(name: string, backend: "dafny" | "lean"): Module {
  const project = new Project({ compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const source = project.addSourceFileAtPath(fileURLToPath(new URL(`../fixtures/${name}.ts`, import.meta.url)));
  assert.deepEqual(project.getPreEmitDiagnostics().map(d => d.getMessageText()), [], "valid TypeScript");
  const typed = narrowModule(resolveModule(extractModule(source)));
  const { typesFile, defFile } = backend === "dafny" ? transformModuleDafny(typed) : transformModuleLean(typed);
  return { ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] };
}

function definition(mod: Module, name: string): Expr {
  const decl = mod.decls.flatMap(d => d.kind === "namespace" ? d.decls : [d])
    .find(d => d.kind === "def" && d.name === name);
  assert.ok(decl?.kind === "def", name);
  return decl.body;
}

for (const backend of ["dafny", "lean"] as const) {
  test(`${backend} optimizes source optional constructors through generation`, () => {
    const raw = sourceModule("peephole-children", backend);
    const flag = definition(raw, "optionalFlag");
    const lookup = definition(raw, "optionalLookup");
    assert.ok(flag.kind === "if" && flag.then.kind === "constructor");
    assert.ok(lookup.kind === "if" && lookup.then.kind === "constructor");
    assert.equal(flag.then.args[0].kind, "if", "lowering produces a Boolean expression inside Some");
    assert.equal(lookup.then.args[0].kind, "match", "lowering produces a map-get match inside Some");

    const optimized = peepholeModule(raw, backend);
    const expectedFlag: Expr = {
      kind: "if", cond: variable("enabled"),
      then: { kind: "constructor", name: "some", type: "Option",
        args: [backend === "dafny" ? variable("flag") : identity("flag")], intrinsic: true },
      else: { kind: "constructor", name: "none", type: "Option", args: [], intrinsic: true },
    };
    assert.deepEqual(definition(optimized, "optionalFlag"), expectedFlag);
    const optimizedLookup = definition(optimized, "optionalLookup");
    assert.ok(optimizedLookup.kind === "if" && optimizedLookup.then.kind === "constructor");
    const child = optimizedLookup.then.args[0];
    assert.ok(child.kind === "if" && child.cond.kind === "methodCall" && child.then.kind === "let");
    assert.equal(child.cond.method, "has");
    assert.equal(child.then.value.kind, "index");
    assert.deepEqual(child.then.body, variable(child.then.name), "the match binder still denotes the indexed value");

    if (backend === "dafny") {
      const text = emitDafnyFile(optimized);
      assert.match(text, /Option\.Some\(flag\)/);
      assert.match(text, /Option\.Some\(\(if \(key in values\) then/);
      assert.doesNotMatch(text, /match /);
    } else {
      resetLeanModule();
      const text = emitLeanFile(optimized);
      assert.match(text, /Option\.some \(if flag then true else false\)/);
      assert.match(text, /Option\.some \(if values\.contains key then/);
      assert.doesNotMatch(text, /match /);
    }
  });
}

test("Dafny optimizes source record-map values and retains literal key order", () => {
  const raw = sourceModule("peephole-map-entries", "dafny");
  const flags = definition(raw, "flags");
  assert.ok(flags.kind === "mapLiteral");
  assert.deepEqual(flags.entries.map(e => e.key), [{ kind: "str", value: "first" }, { kind: "str", value: "second" }]);
  assert.ok(flags.entries.every(e => e.value.kind === "if"));
  const optimized = peepholeModule(raw, "dafny");
  assert.deepEqual(definition(optimized, "flags"), {
    kind: "mapLiteral", entries: [
      { key: { kind: "str", value: "first" }, value: variable("first") },
      { key: { kind: "str", value: "second" }, value: variable("second") },
    ],
  });
  const text = emitDafnyFile(optimized);
  assert.match(text, /map\["first" := first, "second" := second\]/);
  assert.match(text, /map\["value" := \(if \(key in values\) then/);
  assert.doesNotMatch(text, /match /);
});

test("Dafny verifies a source lookup whose absent branch uses the original binding", () => {
  const mod = peepholeModule(sourceModule("peephole-map-binding", "dafny"), "dafny");
  const dir = mkdtempSync(join(tmpdir(), "lsc-peephole-map-binding-"));
  try {
    const proof = join(dir, "lookup.dfy");
    writeFileSync(proof, emitDafnyFile(mod));
    const result = spawnSync("dafny", ["verify", "--verification-time-limit", "10", proof],
      { encoding: "utf8", timeout: 60_000 });
    assert.ifError(result.error);
    assert.equal(result.status, 0, result.stdout + result.stderr);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("Map<K, V | undefined>.get(k) flattens Option and skips map-has peephole rewrite (#440)", () => {
  const compile = (tsText: string, backend: "dafny" | "lean") => {
    const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
      strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
    } });
    const sf = project.createSourceFile("/map_opt.ts", tsText, { overwrite: true });
    assert.deepEqual(project.getPreEmitDiagnostics(), []);
    const mod = narrowModule(resolveModule(extractModule(sf)));
    resetLeanModule();
    const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
    if (backend === "dafny") {
      const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
      return emitDafnyFile(combined);
    }
    const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
    const optDef = peepholeModule(defFile, "lean");
    return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
  };
  const verifyDafny = (tsText: string) => {
    const dir = mkdtempSync(join(tmpdir(), "lsc-map-opt-"));
    try {
      const p = join(dir, "map_opt.dfy");
      writeFileSync(p, compile(tsText, "dafny"));
      const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
      assert.ifError(res.error);
      return { status: res.status, output: res.stdout + res.stderr };
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  };

  const trueSrc = `//@ verify
//@ ensures \\result === 2
export function mapUndefinedValue(): number {
  const m = new Map<string, number | undefined>();
  m.set("a", undefined);
  const v = m.get("a");
  if (v !== undefined) {
    return 1;
  }
  return 2;
}
//@ verify
//@ ensures \\result === 1
export function mapNullValue(): number {
  const m = new Map<string, number | null>();
  m.set("a", null);
  const v = m.get("a");
  if (v === null) {
    return 1;
  }
  return 2;
}`;
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseSrc = `//@ verify
//@ ensures \\result === 1
export function mapUndefinedValueFalse(): number {
  const m = new Map<string, number | undefined>();
  m.set("a", undefined);
  const v = m.get("a");
  if (v !== undefined) {
    return 1;
  }
  return 2;
}`;
  const bad = verifyDafny(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compile(trueSrc, "lean");
  assert.match(lean, /match m\.get\? "a" with \| some _mv => _mv \| none => none/, lean);
  assert.match(lean, /match m\.get\? "a" with \| some \(some _mv\) => _root_\.Nullish\.value _mv \| some none => _root_\.Nullish\.null \| none => _root_\.Nullish\.undefined/, lean);

  // Spec-context Map.get must select direct lookup (m[k]) even for nullable value types:
  // 1. Out-of-domain lookup on Map<string, number | null | undefined> must be rejected by Dafny.
  const outOfDomainSpec = verifyDafny(`//@ verify
//@ requires !m.has(k)
//@ ensures m.get(k) === undefined
export function missingNullishSpec(m: Map<string, number | null | undefined>, k: string): number {
  return 0;
}`);
  assert.notEqual(outOfDomainSpec.status, 0, outOfDomainSpec.output);
  assert.match(outOfDomainSpec.output, /element (?:might not|could not be proved to) be in domain/, outOfDomainSpec.output);

  // 2. Present-key lookup on Map<string, number | null> must typecheck against Option (not Nullish).
  const presentNullSpec = verifyDafny(`//@ verify
//@ requires m.has(k)
//@ requires m.get(k) === 7
//@ ensures m.get(k) !== null
export function presentNullSpecOk(m: Map<string, number | null>, k: string): number {
  const v = m.get(k);
  if (v !== null && v !== undefined) {
    return v;
  }
  return 0;
}`);
  assert.equal(presentNullSpec.status, 0, presentNullSpec.output);

  // 3. Bracket lookup `r[k]` on nullable `Record<string, number | null>` must
  //    match executable `Map.get()` (`Nullish<int>` when unnarrowed, `Option<int>`
  //    when narrowed via `k in r`).
  const nullableRecordLookup = `//@ verify
//@ ensures \\result === (k in r)
export function hasValue(r: Record<string, number | null>, k: string): boolean {
  return r[k] !== undefined;
}
//@ verify
export function getNarrowedNull(r: Record<string, number | null>, k: string): number | null {
  if (k in r) {
    return r[k];
  }
  return null;
}
//@ verify
//@ ensures \\result === (k in r && r[k] !== undefined)
export function hasDefinedValue(r: Record<string, number | undefined>, k: string): boolean {
  return r[k] !== undefined;
}
//@ verify
//@ ensures \\result === (k in r && r[k] !== undefined)
export function hasNonUndefNullish(r: Record<string, number | null | undefined>, k: string): boolean {
  return r[k] !== undefined;
}`;
  const recOk = verifyDafny(nullableRecordLookup);
  assert.equal(recOk.status, 0, recOk.output);
  const recLean = compile(nullableRecordLookup, "lean");
  assert.match(recLean, /Nullish\.null/, recLean);
});
