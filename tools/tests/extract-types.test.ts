import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget, SyntaxKind, type Type, type TypeNode } from "ts-morph";
import {
  extractTy,
  extractTyFromNode,
  eraseGenericTy,
  wrapNullability,
  type ExtractTypeCtx,
} from "../src/extract-types.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { runInfo, runTypedInfo } from "../src/info-command.ts";
import { DEFAULT_OPTIONS } from "../src/config.ts";
import { tyToCanonical, type TypeDeclInfo } from "../src/types.ts";
import { forEachTyChild, type Ty } from "../src/typedir.ts";
import { parseSpecType } from "../src/spec-type.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModule } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function makeProject(strictNullChecks = true) {
  return new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      target: ScriptTarget.ES2022,
      strict: strictNullChecks,
      strictNullChecks,
    },
  });
}

function getVarType(
  code: string,
  varName = "x",
  opts: { strictNullChecks?: boolean; useTypeNode?: boolean; ctx?: ExtractTypeCtx } = {},
) {
  const project = makeProject(opts.strictNullChecks ?? true);
  const sf = project.createSourceFile("test.ts", code, { overwrite: true });
  const decl = sf.getVariableDeclarationOrThrow(varName);
  const type: Type = decl.getType();
  const tn: TypeNode | undefined = opts.useTypeNode ? decl.getTypeNode() : undefined;
  return {
    type,
    tn,
    ty: extractTy(type, tn, opts.ctx),
  };
}

function getFnReturn(
  code: string,
  fnName = "f",
  opts: { strictNullChecks?: boolean; useTypeNode?: boolean; ctx?: ExtractTypeCtx } = {},
) {
  const project = makeProject(opts.strictNullChecks ?? true);
  const sf = project.createSourceFile("test.ts", code, { overwrite: true });
  const fn = sf.getFunctionOrThrow(fnName);
  const type = fn.getReturnType();
  const tn = opts.useTypeNode ? fn.getReturnTypeNode() : undefined;
  return { type, tn, ty: extractTy(type, tn, opts.ctx) };
}

test("primitives and bigint via both checker Type and syntactic TypeNode", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(getVarType("declare const x: number;", "x", { useTypeNode }).ty, { kind: "int" });
    assert.deepEqual(getVarType("declare const x: bigint;", "x", { useTypeNode }).ty, { kind: "int", big: true });
    assert.deepEqual(getVarType("declare const x: string;", "x", { useTypeNode }).ty, { kind: "string" });
    assert.deepEqual(getVarType("declare const x: boolean;", "x", { useTypeNode }).ty, { kind: "bool" });
    assert.deepEqual(getVarType("declare const x: void;", "x", { useTypeNode }).ty, { kind: "void" });
    assert.deepEqual(getVarType("declare const x: undefined;", "x", { useTypeNode }).ty, { kind: "void" });
    assert.deepEqual(getVarType("declare const x: null;", "x", { useTypeNode }).ty, { kind: "null" });
    assert.deepEqual(getVarType("declare const x: unknown;", "x", { useTypeNode }).ty, { kind: "unknown" });
    assert.deepEqual(getVarType("declare const x: any;", "x", { useTypeNode }).ty, { kind: "unknown" });
  }
});

test("built-in collection aliases (Record, ReadonlyArray, ReadonlySet, ReadonlyMap) resolve before getAliasSymbol()", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("declare const x: Record<string, number>;", "x", { useTypeNode }).ty,
      { kind: "map", key: { kind: "string" }, value: { kind: "int" }, record: true },
    );
    assert.deepEqual(
      getVarType("declare const x: Map<string, bigint>;", "x", { useTypeNode }).ty,
      { kind: "map", key: { kind: "string" }, value: { kind: "int", big: true } },
    );
    assert.deepEqual(
      getVarType("declare const x: ReadonlyMap<number, boolean>;", "x", { useTypeNode }).ty,
      { kind: "map", key: { kind: "int" }, value: { kind: "bool" } },
    );
    assert.deepEqual(
      getVarType("declare const x: ReadonlyArray<string>;", "x", { useTypeNode }).ty,
      { kind: "array", elem: { kind: "string" } },
    );
    assert.deepEqual(
      getVarType("declare const x: readonly number[];", "x", { useTypeNode }).ty,
      { kind: "array", elem: { kind: "int" } },
    );
    assert.deepEqual(
      getVarType("declare const x: Set<string>;", "x", { useTypeNode }).ty,
      { kind: "set", elem: { kind: "string" } },
    );
    assert.deepEqual(
      getVarType("declare const x: ReadonlySet<number>;", "x", { useTypeNode }).ty,
      { kind: "set", elem: { kind: "int" } },
    );
  }
});

test("optional, null, nullish, and non-strict TypeNode nullability preservation", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("declare const x: number | undefined;", "x", { useTypeNode }).ty,
      { kind: "optional", inner: { kind: "int" } },
    );
    assert.deepEqual(
      getVarType("declare const x: number | null;", "x", { useTypeNode }).ty,
      { kind: "optional", inner: { kind: "int" }, absent: "null" },
    );
    assert.deepEqual(
      getVarType("declare const x: number | null | undefined;", "x", { useTypeNode }).ty,
      { kind: "nullish", inner: { kind: "int" } },
    );
    assert.deepEqual(
      getVarType("declare const x: boolean | undefined;", "x", { useTypeNode }).ty,
      { kind: "optional", inner: { kind: "bool" } },
    );
    assert.deepEqual(
      getVarType("declare const x: boolean | null | undefined;", "x", { useTypeNode }).ty,
      { kind: "nullish", inner: { kind: "bool" } },
    );
    assert.deepEqual(
      getVarType("declare const x: null | undefined;", "x", { useTypeNode }).ty,
      { kind: "nullish", inner: { kind: "void" } },
    );
  }
  // In non-strict mode, TS erases `| null` / `| undefined` from `decl.getType()`,
  // so passing the syntactic TypeNode must preserve nullability.
  assert.deepEqual(
    getVarType("declare const x: string | undefined;", "x", { strictNullChecks: false, useTypeNode: true }).ty,
    { kind: "optional", inner: { kind: "string" } },
  );
  assert.deepEqual(
    getVarType("declare const x: string | null | undefined;", "x", { strictNullChecks: false, useTypeNode: true }).ty,
    { kind: "nullish", inner: { kind: "string" } },
  );
});

test("inline string-literal unions preserve values; named string-union aliases keep alias name", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType('declare const x: "a" | "b";', "x", { useTypeNode }).ty,
      { kind: "string", values: ["a", "b"] },
    );
    assert.deepEqual(
      getVarType('declare const x: "a" | "b" | undefined;', "x", { useTypeNode }).ty,
      { kind: "optional", inner: { kind: "string", values: ["a", "b"] } },
    );
    assert.deepEqual(
      getVarType('type Priority = "low" | "high"; declare const x: Priority;', "x", { useTypeNode }).ty,
      { kind: "user", name: "Priority" },
    );
    assert.deepEqual(
      getVarType('type Priority = "low" | "high"; declare const x: Priority | undefined;', "x", { useTypeNode }).ty,
      { kind: "optional", inner: { kind: "user", name: "Priority" } },
    );
  }
});

test("numeric literal unions and const enums lower to int", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("declare const x: 0 | 1 | 2;", "x", { useTypeNode }).ty,
      { kind: "int" },
    );
    assert.deepEqual(
      getVarType("declare const x: -1 | 0 | 1 | undefined;", "x", { useTypeNode }).ty,
      { kind: "optional", inner: { kind: "int" } },
    );
  }
  const isConstEnum = (t: Type) =>
    (t.getSymbol()?.getDeclarations() ?? []).some(d => d.getKind() === SyntaxKind.EnumDeclaration);
  assert.deepEqual(
    getVarType("const enum Mode { A = 0, B = 1 } declare const x: Mode;", "x", {
      useTypeNode: false,
      ctx: { isConstEnum },
    }).ty,
    { kind: "int" },
  );
});

test("tuples: empty, homogeneous -> array, heterogeneous -> tuple, readonly tuples", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("declare const x: [];", "x", { useTypeNode }).ty,
      { kind: "array", elem: { kind: "unknown" } },
    );
    assert.deepEqual(
      getVarType("declare const x: [number, number];", "x", { useTypeNode }).ty,
      { kind: "array", elem: { kind: "int" } },
    );
    assert.deepEqual(
      getVarType("declare const x: [string, number];", "x", { useTypeNode }).ty,
      { kind: "tuple", elems: [{ kind: "string" }, { kind: "int" }] },
    );
    assert.deepEqual(
      getVarType("declare const x: readonly [string, boolean];", "x", { useTypeNode }).ty,
      { kind: "tuple", elems: [{ kind: "string" }, { kind: "bool" }] },
    );
  }
});

test("callable types and TypePredicate return annotations", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("declare const x: (a: number, b: string) => boolean;", "x", { useTypeNode }).ty,
      { kind: "fn", params: [{ kind: "int" }, { kind: "string" }], result: { kind: "bool" } },
    );
  }
  assert.deepEqual(
    getFnReturn("function f(v: unknown): v is string { return typeof v === 'string'; }", "f", { useTypeNode: true }).ty,
    { kind: "bool" },
  );
});

test("IndexedAccessType resolves through checker Type even when TypeNode is supplied", () => {
  const code = `
    interface Entry { id: number; tags: string[]; mode: "fast" | "slow"; }
    declare const a: Entry["id"];
    declare const b: Entry["tags"][number];
    declare const c: Entry["mode"];
  `;
  assert.deepEqual(getVarType(code, "a", { useTypeNode: true }).ty, { kind: "int" });
  assert.deepEqual(getVarType(code, "b", { useTypeNode: true }).ty, { kind: "string" });
  assert.deepEqual(getVarType(code, "c", { useTypeNode: true }).ty, { kind: "string", values: ["fast", "slow"] });
});

test("synthesized T[] | U array union and Opaque_* multi-member union", () => {
  for (const useTypeNode of [false, true]) {
    const synthDecls: TypeDeclInfo[] = [];
    const res = getVarType(
      "interface Part { text: string; } declare const x: Part[] | string;",
      "x",
      { useTypeNode, ctx: { synthArrayUnions: synthDecls } },
    );
    assert.deepEqual(res.ty, { kind: "user", name: "ArrayOf_Part_Or_string" });
    assert.equal(synthDecls.length, 1);
    assert.equal(synthDecls[0].kind, "discriminated-union");
    assert.equal(synthDecls[0].discriminant, "__isArray__");
    assert.deepEqual(synthDecls[0].variants?.[0].fields[0].type, {
      kind: "array",
      elem: { kind: "user", name: "Part" },
    });
    assert.deepEqual(synthDecls[0].variants?.[1].fields[0].type, { kind: "string" });
  }

  const opaqueDecls: TypeDeclInfo[] = [];
  const opaque = getVarType(
    "interface A { a: number } interface B { b: string } declare const x: A | B | undefined;",
    "x",
    { useTypeNode: false, ctx: { synthArrayUnions: opaqueDecls } },
  );
  assert.deepEqual(opaque.ty, { kind: "optional", inner: { kind: "user", name: "Opaque_A_or_B" } });
  assert.deepEqual(opaqueDecls, [{ name: "Opaque_A_or_B", kind: "opaque" }]);
});

test("collapsed single-variant union recovery via collapsedUnionMap", () => {
  const collapsedUnionMap = new Map([["kind,value", "SingleVariant"]]);
  const res = getVarType(
    'declare const x: { kind: "only"; value: number };',
    "x",
    { useTypeNode: false, ctx: { collapsedUnionMap } },
  );
  assert.deepEqual(res.ty, { kind: "user", name: "SingleVariant" });
});

test("generic bounds erasure via typeParamMap and eraseGenericTy", () => {
  const typeParamMap = new Map([["T", { text: "Base", ty: { kind: "user" as const, name: "Base" } }]]);
  const code = `
    interface Base { id: number }
    function f<T extends Base>(items: T[], opt: T | undefined, pair: [T, number]): T {
      return items[0];
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("test.ts", code, { overwrite: true });
  const fn = sf.getFunctionOrThrow("f");
  const ctx: ExtractTypeCtx = { typeParamMap };
  assert.deepEqual(
    extractTyFromNode(fn.getParameters()[0].getTypeNodeOrThrow(), undefined, ctx),
    { kind: "array", elem: { kind: "user", name: "Base" } },
  );
  assert.deepEqual(
    extractTyFromNode(fn.getParameters()[1].getTypeNodeOrThrow(), undefined, ctx),
    { kind: "optional", inner: { kind: "user", name: "Base" } },
  );
  assert.deepEqual(
    extractTyFromNode(fn.getParameters()[2].getTypeNodeOrThrow(), undefined, ctx),
    { kind: "tuple", elems: [{ kind: "user", name: "Base" }, { kind: "int" }] },
  );
  assert.deepEqual(
    eraseGenericTy({ kind: "map", key: { kind: "string" }, value: { kind: "user", name: "T" } }, typeParamMap),
    { kind: "map", key: { kind: "string" }, value: { kind: "user", name: "Base" } },
  );
});

test("wrapNullability flattens nested optional/nullish without double wrapping", () => {
  const intTy = { kind: "int" as const };
  assert.deepEqual(wrapNullability(intTy, false, false), intTy);
  assert.deepEqual(wrapNullability(intTy, false, true), { kind: "optional", inner: intTy });
  assert.deepEqual(wrapNullability(intTy, true, false), { kind: "optional", inner: intTy, absent: "null" });
  assert.deepEqual(wrapNullability({ kind: "optional", inner: intTy, absent: "null" }, false, true), {
    kind: "nullish",
    inner: intTy,
  });
  assert.deepEqual(wrapNullability({ kind: "optional", inner: intTy }, false, true), {
    kind: "optional",
    inner: intTy,
  });
  assert.deepEqual(wrapNullability({ kind: "nullish", inner: intTy }, true, true), {
    kind: "nullish",
    inner: intTy,
  });
});

test("TypeOperatorTypeNode only unwraps readonly, not keyof", () => {
  const code = `
    interface Config { host: string; port: number; }
    declare const ro: readonly number[];
    declare const key: keyof Config;
  `;
  assert.deepEqual(getVarType(code, "ro", { useTypeNode: true }).ty, {
    kind: "array",
    elem: { kind: "int" },
  });
  // keyof Config must NOT unwrap to { kind: "user", name: "Config" }
  assert.deepEqual(getVarType(code, "key", { useTypeNode: true }).ty, {
    kind: "user",
    name: "keyof Config",
  });
});

test("extractModule populates structured Ty and lsc info --typed schema 2 distinguishes Map vs Record via ty.record", () => {
  const code = `
    export function lookup(m: Map<string, number>, r: Record<string, number>): number {
      const a = m.get("k") ?? 0;
      const b = r["k"] ?? 0;
      return a + b;
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("info-test.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const fn = raw.functions.find(f => f.name === "lookup");
  assert.ok(fn);
  assert.deepEqual(fn.params[0].type, { kind: "map", key: { kind: "string" }, value: { kind: "int" } });
  assert.deepEqual(fn.params[1].type, { kind: "map", key: { kind: "string" }, value: { kind: "int" }, record: true });
  assert.deepEqual(fn.returnTy, { kind: "int" });

  // Verify runInfo renders canonical signature from structured Ty
  const tmp = mkdtempSync(path.join(tmpdir(), "lsc-info-test-"));
  try {
    const outPath = path.join(tmp, "info-test.ts.json");
    const origLog = console.log;
    let typedOutput = "";
    try {
      console.log = () => {};
      runInfo(raw, outPath);
      const infoJson = JSON.parse(readFileSync(outPath, "utf-8"));
      assert.equal(infoJson.lookup.sig, "(m: map<string, int>, r: map<string, int>): int");

      const typed = resolveModule(raw);
      console.log = (s: unknown) => { typedOutput += String(s); };
      runTypedInfo(raw, typed, "0.0.0-test", null, DEFAULT_OPTIONS, {});
    } finally {
      console.log = origLog;
    }
    const typedJson = JSON.parse(typedOutput);
    assert.equal(typedJson.schema, 2);
    assert.equal("tsType" in typedJson.functions[0].params[0], false);
    assert.deepEqual(typedJson.functions[0].params[0].ty, { kind: "map", key: { kind: "string" }, value: { kind: "int" } });
    assert.deepEqual(typedJson.functions[0].params[1].ty, { kind: "map", key: { kind: "string" }, value: { kind: "int" }, record: true });
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
});

test("inferLambdaParamTypes propagates complex Ty directly without string round-trip", () => {
  const code = `
    type Handler = (
      m: Map<string, number>,
      pair: [string, number],
      optNull: number | null,
      both: number | null | undefined,
    ) => number;
    function applyHandler(
      h: Handler,
      m: Map<string, number>,
      pair: [string, number],
      optNull: number | null,
      both: number | null | undefined,
    ): number {
      return h(m, pair, optNull, both);
    }
    export function caller(
      m: Map<string, number>,
      pair: [string, number],
      optNull: number | null,
      both: number | null | undefined,
    ): number {
      return applyHandler((a, b, c, d) => {
        const v = a.get(b[0]) ?? 0;
        const cVal = c ?? 0;
        const dVal = d ?? 0;
        return v + b[1] + cVal + dVal;
      }, m, pair, optNull, both);
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("lambda-infer.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const typed = resolveModule(raw);
  const callerFn = typed.functions.find(f => f.name === "caller");
  assert.ok(callerFn);
  const ret = callerFn.body[0];
  assert.equal(ret.kind, "return");
  assert.equal(ret.value?.kind, "call");
  const lam = ret.value.args[0];
  assert.equal(lam.kind, "lambda");
  assert.deepEqual(lam.params.map(p => p.ty), [
    { kind: "map", key: { kind: "string" }, value: { kind: "int" } },
    { kind: "tuple", elems: [{ kind: "string" }, { kind: "int" }] },
    { kind: "optional", inner: { kind: "int" }, absent: "null" },
    { kind: "nullish", inner: { kind: "int" } },
  ]);
});

test("module-level const resolves primitive type alias consistently", () => {
  const code = `
    type UserId = string;
    const INITIAL_OWNER: UserId = "__initial__";
    export function getOwner(): string {
      return INITIAL_OWNER;
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("const-alias.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const c = raw.constants.find(x => x.name === "INITIAL_OWNER");
  assert.ok(c);
  assert.deepEqual(c.type, { kind: "string" });
  const typed = resolveModule(raw);
  const tc = typed.constants.find(x => x.name === "INITIAL_OWNER");
  assert.ok(tc);
  assert.deepEqual(tc.ty, { kind: "string" });
});

test("nullability parity edge cases across checker Type and TypeNode", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(getVarType("declare const x: void | undefined;", "x", { useTypeNode }).ty, { kind: "void" });
    assert.deepEqual(getVarType("declare const x: void | null;", "x", { useTypeNode }).ty, {
      kind: "nullish",
      inner: { kind: "void" },
    });
    assert.deepEqual(getVarType("declare const x: void | null | undefined;", "x", { useTypeNode }).ty, {
      kind: "nullish",
      inner: { kind: "void" },
    });
    assert.deepEqual(getVarType("declare const x: (null) | undefined;", "x", { useTypeNode }).ty, {
      kind: "nullish",
      inner: { kind: "void" },
    });
    assert.deepEqual(getVarType("declare const x: (undefined) | null;", "x", { useTypeNode }).ty, {
      kind: "nullish",
      inner: { kind: "void" },
    });
    assert.deepEqual(getVarType("declare const x: (null) | null;", "x", { useTypeNode }).ty, { kind: "null" });
    assert.deepEqual(getVarType("declare const x: (undefined) | undefined;", "x", { useTypeNode }).ty, { kind: "void" });
  }
});

test("optional function params, optional tuple elements, and non-erased Readonly<T> across Type and TypeNode", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("declare const x: (a: number, b?: string) => boolean;", "x", { useTypeNode }).ty,
      {
        kind: "fn",
        params: [{ kind: "int" }, { kind: "optional", inner: { kind: "string" } }],
        result: { kind: "bool" },
      },
    );
    assert.deepEqual(
      getVarType("declare const x: [a: number, b?: string];", "x", { useTypeNode }).ty,
      {
        kind: "tuple",
        elems: [{ kind: "int" }, { kind: "optional", inner: { kind: "string" } }],
      },
    );
    assert.deepEqual(
      getVarType("declare const x: [number, string?];", "x", { useTypeNode }).ty,
      {
        kind: "tuple",
        elems: [{ kind: "int" }, { kind: "optional", inner: { kind: "string" } }],
      },
    );
    // Readonly<T> is a mapped type (not a no-op on callable interfaces) and
    // must not be erased to T.
    assert.deepEqual(
      getVarType("interface Foo { a: number } declare const x: Readonly<Foo>;", "x", { useTypeNode }).ty,
      { kind: "user", name: "Readonly", args: [{ kind: "user", name: "Foo" }] },
    );
    assert.deepEqual(
      getVarType("interface Fn { (x: number): number } declare const x: Readonly<Fn>;", "x", { useTypeNode }).ty,
      { kind: "user", name: "Readonly", args: [{ kind: "user", name: "Fn" }] },
    );
  }
});

test("recursive callable interfaces and named callable interfaces preserve name without overflowing", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("interface Fix { (x: Fix): void } declare const x: Fix;", "x", { useTypeNode }).ty,
      { kind: "user", name: "Fix" },
    );
    assert.deepEqual(
      getVarType("interface Comparator { (a: number, b: number): boolean } declare const x: Comparator;", "x", { useTypeNode }).ty,
      { kind: "user", name: "Comparator" },
    );
    assert.deepEqual(
      getVarType("type SelfArr = SelfArr[]; declare const x: SelfArr;", "x", { useTypeNode }).ty,
      { kind: "user", name: "SelfArr" },
    );
  }
  // Arrow functions and declared function values still lower to fn types (not "__function" or fn name)
  assert.deepEqual(
    getVarType("const x = (n: number) => n + 1;", "x").ty,
    { kind: "fn", params: [{ kind: "int" }], result: { kind: "int" } },
  );
  assert.deepEqual(
    getVarType("function helper(n: number): boolean { return n > 0; } const x = helper;", "x").ty,
    { kind: "fn", params: [{ kind: "int" }], result: { kind: "bool" } },
  );
});

test("extractModule populates structured Ty on discriminated unions, records, aliases, and classes", () => {
  const code = `
    type Scores = number[];
    interface Box {
      scores: Scores;
      label?: string;
    }
    type Result = { kind: "ok"; value: Box } | { kind: "err"; code: number };
    export class Counter {
      value: number;
      constructor(init: number) { this.value = init; }
      //@ verify
      inc(by: number): number {
        this.value = this.value + by;
        return this.value;
      }
    }
    //@ verify
    export function unwrap(r: Result, fallback: Scores): number {
      if (r.kind === "ok") return r.value.scores.length;
      return r.code + fallback.length;
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("decls-test.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const scores = raw.typeDecls.find(d => d.name === "Scores");
  assert.ok(scores);
  assert.deepEqual(scores.aliasOfTy, { kind: "array", elem: { kind: "int" } });

  const box = raw.typeDecls.find(d => d.name === "Box");
  assert.ok(box && box.fields);
  assert.deepEqual(box.fields.find(f => f.name === "scores")?.type, { kind: "user", name: "Scores" });
  const labelField = box.fields.find(f => f.name === "label");
  assert.ok(labelField);
  assert.equal(labelField.optionalKey, true);
  assert.deepEqual(labelField.type, { kind: "optional", inner: { kind: "string" } });

  const res = raw.typeDecls.find(d => d.name === "Result");
  assert.ok(res && res.kind === "discriminated-union" && res.variants);
  assert.deepEqual(
    res.variants.find(v => v.name === "ok")?.fields.find(f => f.name === "value")?.type,
    { kind: "user", name: "Box" },
  );

  const cls = raw.classes.find(c => c.name === "Counter");
  assert.ok(cls);
  assert.deepEqual(cls.fields[0].type, { kind: "int" });
  assert.deepEqual(cls.methods[0].params[0].type, { kind: "int" });
  assert.deepEqual(cls.methods[0].returnTy, { kind: "int" });
});

test("brownfield pruning retains synthesized T[] | U declared on an annotated local", () => {
  const code = `
    interface Part { text: string }
    //@ verify
    export function check(p: Part[]): number {
      const x: Part[] | string = p;
      return Array.isArray(x) ? x.length : 0;
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("brownfield-synth.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const synth = raw.typeDecls.find(d => d.name === "ArrayOf_Part_Or_string");
  assert.ok(synth, "expected ArrayOf_Part_Or_string to be retained under brownfield pruning");
  const fn = raw.functions.find(f => f.name === "check");
  assert.ok(fn);
  const letStmt = fn.body[0];
  assert.equal(letStmt.kind, "let");
  assert.deepEqual(letStmt.type, { kind: "user", name: "ArrayOf_Part_Or_string" });
});

test("bounded generic T[] | U erases T in synthesized datatype name and fields", () => {
  const code = `
    interface Base { id: number }
    export function accept<T extends Base>(x: T[] | string): number {
      return Array.isArray(x) ? x.length : 0;
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("generic-synth.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const synth = raw.typeDecls.find(d => d.name === "ArrayOf_Base_Or_string");
  assert.ok(synth, `expected ArrayOf_Base_Or_string, found: ${raw.typeDecls.map(d => d.name).join(", ")}`);
  assert.equal(raw.typeDecls.some(d => d.name.includes("ArrayOf_T_")), false);
  assert.deepEqual(synth.variants?.[0].fields[0].type, {
    kind: "array",
    elem: { kind: "user", name: "Base" },
  });
  const fn = raw.functions.find(f => f.name === "accept");
  assert.ok(fn);
  assert.deepEqual(fn.params[0].type, { kind: "user", name: "ArrayOf_Base_Or_string" });
});

test("uninitialized let declarations dispatch default initializers from structured Ty", () => {
  const code = `
    export function defaults(): number {
      let a: number;
      let b: string | undefined;
      let c: number[];
      let d: Map<string, number>;
      let e: Set<string>;
      let f: boolean;
      let g: string;
      a = 1;
      b = undefined;
      c = [];
      d = new Map<string, number>();
      e = new Set<string>();
      f = true;
      g = "";
      return a + c.length + (b ? 1 : 0) + (f ? 1 : 0) + g.length + d.size + e.size;
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("defaults.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const fn = raw.functions.find(f => f.name === "defaults");
  assert.ok(fn);
  const lets = fn.body.slice(0, 7);
  assert.equal(lets[0].kind === "let" && lets[0].init.kind, "num");
  assert.equal(lets[1].kind === "let" && lets[1].init.kind === "var" && lets[1].init.name, "undefined");
  assert.equal(lets[2].kind === "let" && lets[2].init.kind, "arrayLiteral");
  assert.equal(lets[3].kind === "let" && lets[3].init.kind === "emptyCollection" && lets[3].init.collectionType, "Map");
  assert.equal(lets[4].kind === "let" && lets[4].init.kind === "emptyCollection" && lets[4].init.collectionType, "Set");
  assert.equal(lets[5].kind === "let" && lets[5].init.kind, "bool");
  assert.equal(lets[6].kind === "let" && lets[6].init.kind, "str");
});

test("unresolved imported types shadowed by declare-type preserve user names instead of collapsing to unknown", () => {
  const code = `
    import type { AgentMessage } from "@missing/agent-core";
    import type { AssistantMessage } from "@missing/ai";
    import type { DiscoverResult } from "@missing/core-internal";

    //@ declare-type AgentMessage { role: string }
    //@ declare-type AssistantMessage = AgentMessage
    //@ declare-type DiscoverResult { supportedVersions: string[] }

    export type Entry =
      | { id: string; type: "message"; message: AgentMessage }
      | { id: string; type: "compaction" };

    export type Verdict =
      | { kind: "modern"; version: string; discover: DiscoverResult }
      | { kind: "legacy" };

    //@ extern
    export function isRetryable(message: AssistantMessage, extra: any, raw: unknown): boolean {
      return Boolean(message && extra && raw);
    }

    //@ verify
    //@ ensures \\result.kind === "modern" ==> \\result.discover.supportedVersions.includes(\\result.version)
    export function classify(discover: DiscoverResult, version: string, msgs: AgentMessage[], entry: Entry): Verdict {
      if (entry.type === "message" && discover.supportedVersions.includes(version) && msgs.length >= 0) {
        return { kind: "modern", version, discover };
      }
      return { kind: "legacy" };
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("unresolved-import.ts", code, { overwrite: true });
  const raw = extractModule(sf);

  const entry = raw.typeDecls.find(d => d.name === "Entry");
  assert.ok(entry && entry.variants);
  const msgField = entry.variants.find(v => v.name === "message")?.fields.find(f => f.name === "message");
  assert.deepEqual(msgField?.type, { kind: "user", name: "AgentMessage" });

  const verdict = raw.typeDecls.find(d => d.name === "Verdict");
  assert.ok(verdict && verdict.variants);
  const discoverField = verdict.variants.find(v => v.name === "modern")?.fields.find(f => f.name === "discover");
  assert.deepEqual(discoverField?.type, { kind: "user", name: "DiscoverResult" });

  const ext = raw.externs.find(e => e.flat === "isRetryable");
  assert.ok(ext);
  assert.deepEqual(ext.params[0].type, { kind: "user", name: "AssistantMessage" });
  assert.deepEqual(ext.params[1].type, { kind: "unknown" });
  assert.deepEqual(ext.params[2].type, { kind: "unknown" });

  const classifyFn = raw.functions.find(f => f.name === "classify");
  assert.ok(classifyFn);
  assert.deepEqual(classifyFn.params[0].type, { kind: "user", name: "DiscoverResult" });
  assert.deepEqual(classifyFn.params[2].type, { kind: "array", elem: { kind: "user", name: "AgentMessage" } });

  // Verify resolveModule resolves `.discover.supportedVersions.includes(...)` cleanly
  const typed = resolveModule(raw);
  const tClassify = typed.functions.find(f => f.name === "classify");
  assert.ok(tClassify);
  assert.equal(tClassify.ensures.length, 1);
});

test("variadic and rest tuples fail closed across Type, TypeNode, and extractModule", () => {
  for (const useTypeNode of [false, true]) {
    assert.throws(
      () => getVarType("declare const x: [first: number, ...rest: string[]];", "x", { useTypeNode }),
      /Variadic\/rest tuple type/,
    );
    assert.throws(
      () => getVarType("declare const x: [number, ...string[]];", "x", { useTypeNode }),
      /Variadic\/rest tuple type/,
    );
    assert.throws(
      () => getVarType("declare const x: [...number[], string];", "x", { useTypeNode }),
      /Variadic\/rest tuple type/,
    );
  }
  const project = makeProject(true);
  const sf = project.createSourceFile(
    "variadic-alias.ts",
    `
      type Variadic = [first: number, ...rest: string[]];
      export function bad(x: Variadic): boolean { return Boolean(x); }
    `,
    { overwrite: true },
  );
  assert.throws(() => extractModule(sf), /Variadic\/rest tuple type/);
});

test("assertion predicates (asserts x / asserts x is T) fail closed while boolean type guards remain bool", () => {
  for (const useTypeNode of [false, true]) {
    assert.throws(
      () => getVarType("declare const f: (x: number) => asserts x is 0;", "f", { useTypeNode }),
      /Assertion/,
    );
    assert.throws(
      () => getVarType("declare const f: (x: unknown) => asserts x;", "f", { useTypeNode }),
      /Assertion/,
    );
    // Regular boolean type predicate `x is T` still lowers to bool.
    assert.deepEqual(
      getVarType("declare const g: (x: unknown) => x is number;", "g", { useTypeNode }).ty,
      { kind: "fn", params: [{ kind: "unknown" }], result: { kind: "bool" } },
    );
  }

  for (const [label, src] of [
    ["top-level asserts fn", `export function assertZero(x: number): asserts x is 0 { if (x !== 0) throw new Error("bad"); }`],
    ["asserts callback param", `export function f(check: (x: number) => asserts x is 0): boolean { return check(0) !== undefined; }`],
    ["asserts function alias", `type Check = (x: number) => asserts x is 0; export function f(check: Check): boolean { return check(0) !== undefined; }`],
    ["asserts callable interface", `interface ICheck { (x: number): asserts x is 0; } export function f(check: ICheck): boolean { return check(0) !== undefined; }`],
  ] as const) {
    const project = makeProject(true);
    const sf = project.createSourceFile(`${label.replace(/\s+/g, "-")}.ts`, src, { overwrite: true });
    assert.throws(() => extractModule(sf), /Assertion/, `expected ${label} to fail closed`);
  }
});

test("end-to-end lsc check --backend=dafny rejects adversarial false contracts for variadic tuples, asserts callbacks, and Readonly<Fn>", () => {
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  const cases: { name: string; code: string }[] = [
    {
      name: "variadic-named-tuple.ts",
      code: `
//@ ensures \\result
export function bad(x: [first: number, ...rest: string[]]): boolean {
  return Boolean(x[1]);
}
`,
    },
    {
      name: "asserts-callback.ts",
      code: `
//@ ensures \\result
export function f(check: (x: number) => asserts x is 0): boolean {
  return check(0) !== undefined;
}
`,
    },
    {
      name: "readonly-callable.ts",
      code: `
interface Fn {
  (x: number): number;
}
//@ ensures \\result
export function truthy(x: Readonly<Fn>): boolean {
  return !!x;
}
`,
    },
  ];
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-soundness-"));
  try {
    for (const c of cases) {
      const file = path.join(dir, c.name);
      writeFileSync(file, c.code, "utf8");
      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", file], {
        encoding: "utf8",
      });
      assert.notEqual(r.status, 0, `${c.name} must not verify (stdout=${r.stdout}, stderr=${r.stderr})`);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("renamed type imports (named alias, default import, type alias) preserve local names with and without declare-type", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-renamed-import-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    writeFileSync(
      path.join(dir, "dep.ts"),
      `export interface Entity { val: number }
export type Status = "ok" | "err";
export function f(x: Entity): Entity { return x; }
export function check(s: Status): Status { return s; }
export default interface DefaultEntity { val: number }
export function g(x: DefaultEntity): DefaultEntity { return x; }
`,
      "utf8",
    );

    const files: { name: string; code: string; expectedTypeName: string; externName: string }[] = [
      {
        name: "renamed-with-declare-type.ts",
        expectedTypeName: "Renamed",
        externName: "f",
        code: `import { f, type Entity as Renamed } from "./dep";

//@ declare-type Renamed { val: number }
//@ ensures \\result === f(x)
export function relay(x: Renamed): Renamed {
  return f(x);
}
`,
      },
      {
        name: "renamed-without-declare-type.ts",
        expectedTypeName: "Renamed",
        externName: "f",
        code: `import { f, type Entity as Renamed } from "./dep";

//@ ensures \\result === f(x)
export function relay(x: Renamed): Renamed {
  return f(x);
}
`,
      },
      {
        name: "default-import-with-declare-type.ts",
        expectedTypeName: "LocalDefault",
        externName: "g",
        code: `import type LocalDefault from "./dep";
import { g } from "./dep";

//@ declare-type LocalDefault { val: number }
//@ ensures \\result === g(x)
export function relay(x: LocalDefault): LocalDefault {
  return g(x);
}
`,
      },
      {
        name: "default-import-without-declare-type.ts",
        expectedTypeName: "LocalDefault",
        externName: "g",
        code: `import type LocalDefault from "./dep";
import { g } from "./dep";

//@ ensures \\result === g(x)
export function relay(x: LocalDefault): LocalDefault {
  return g(x);
}
`,
      },
      {
        name: "renamed-type-alias.ts",
        expectedTypeName: "LocalStatus",
        externName: "check",
        code: `import { check, type Status as LocalStatus } from "./dep";

//@ ensures \\result === check(s)
export function relay(s: LocalStatus): LocalStatus {
  return check(s);
}
`,
      },
    ];

    for (const tc of files) {
      const filePath = path.join(dir, tc.name);
      writeFileSync(filePath, tc.code, "utf8");

      const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
      project.addSourceFileAtPath(path.join(dir, "dep.ts"));
      const sf = project.addSourceFileAtPath(filePath);
      const raw = extractModule(sf);

      const ext = raw.externs.find(e => e.flat === tc.externName);
      assert.ok(ext, `${tc.name}: expected extern ${tc.externName}`);
      assert.deepEqual(ext.params[0].type, { kind: "user", name: tc.expectedTypeName }, `${tc.name}: extern param Ty`);
      assert.deepEqual(ext.returnTy, { kind: "user", name: tc.expectedTypeName }, `${tc.name}: extern return Ty`);
      assert.ok(
        raw.typeDecls.some(d => d.name === tc.expectedTypeName),
        `${tc.name}: expected typeDecl ${tc.expectedTypeName}, got ${raw.typeDecls.map(d => d.name).join(", ")}`,
      );
      assert.equal(
        raw.typeDecls.some(d => d.name === "Entity" || d.name === "DefaultEntity" || d.name === "Status"),
        false,
        `${tc.name}: should not leak unaliased original type name`,
      );

      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
        encoding: "utf8",
      });
      assert.equal(r.status, 0, `${tc.name} should verify end-to-end (stdout=${r.stdout}, stderr=${r.stderr})`);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("distinct type symbols sharing an emitted name fail closed across aliases, local types, declare-type, and cross-file modules", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-type-collision-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    writeFileSync(
      path.join(dir, "one.ts"),
      `export interface Entity { tag: "one" }
export function makeOne(): Entity { return { tag: "one" }; }
export interface Leaf { a: number }
export interface WrapA { leaf: Leaf }
`,
      "utf8",
    );
    writeFileSync(
      path.join(dir, "two.ts"),
      `export interface Local { tag: "two" }
export function makeTwo(): Local { return { tag: "two" }; }
export interface Leaf { b: string }
export interface WrapB { leaf: Leaf }
`,
      "utf8",
    );
    writeFileSync(
      path.join(dir, "reexport.ts"),
      `export type { Entity } from "./one";
export { makeOne } from "./one";
`,
      "utf8",
    );
    writeFileSync(
      path.join(dir, "union-local.ts"),
      `export interface Box { a: number }
export type Local = Box | number;
export function readLocal(): Local { return 0; }
`,
      "utf8",
    );

    const collisionCases: { name: string; deps: string[]; code: string }[] = [
      {
        name: "renamed-import-vs-external.ts",
        deps: ["one.ts", "two.ts"],
        code: `import { makeOne, type Entity as Local } from "./one";
import { makeTwo } from "./two";

//@ ensures \\result
export function bad(): boolean {
  const first: Local = makeOne();
  const second = makeTwo();
  return first.tag === second.tag;
}
`,
      },
      {
        name: "renamed-import-vs-namespace-type.ts",
        deps: ["one.ts", "two.ts"],
        code: `import type { Entity as Local } from "./one";
import type * as two from "./two";

//@ ensures \\result === false
export function same(x: Local, y: two.Local): boolean {
  return x.tag === y.tag;
}
`,
      },
      {
        name: "local-interface-vs-external.ts",
        deps: ["two.ts"],
        code: `import { makeTwo } from "./two";

export interface Local { tag: "one" }

//@ ensures \\result
export function bad(x: Local): boolean {
  const second = makeTwo();
  return x.tag === second.tag;
}
`,
      },
      {
        name: "declare-type-shadowing-alias-vs-external.ts",
        deps: ["one.ts", "two.ts"],
        code: `import { makeOne, type Entity as Local } from "./one";
import { makeTwo } from "./two";

//@ declare-type Local { tag: "one" }
//@ ensures \\result
export function bad(): boolean {
  const first = makeOne();
  const second = makeTwo();
  return first.tag === second.tag;
}
`,
      },
      {
        name: "two-external-unaliased.ts",
        deps: ["one.ts", "two.ts"],
        code: `import type { WrapA } from "./one";
import type { WrapB } from "./two";

export function combine(a: WrapA, b: WrapB): number {
  return a.leaf.a + b.leaf.b.length;
}
`,
      },
    ];

    for (const tc of collisionCases) {
      const filePath = path.join(dir, tc.name);
      writeFileSync(filePath, tc.code, "utf8");

      const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
      for (const dep of tc.deps) project.addSourceFileAtPath(path.join(dir, dep));
      const sf = project.addSourceFileAtPath(filePath);
      assert.throws(() => extractModule(sf), /Type name collision/, `${tc.name} must throw collision error`);

      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
        encoding: "utf8",
      });
      assert.notEqual(r.status, 0, `${tc.name} must fail closed in lsc check`);
    }

    // Selective //@ verify: an unused local `interface Local { x: number }`
    // must NOT hijack an imported unmodelable `type Local = Box | number` used
    // inside a verified function (which would fold `!!readLocal()` to `true`).
    const unusedHijackPath = path.join(dir, "unused-local-no-hijack.ts");
    writeFileSync(
      unusedHijackPath,
      `import { readLocal } from "./union-local";

interface Local { x: number }

//@ verify
//@ ensures \\result
export function bad(): boolean {
  return !!readLocal();
}
`,
      "utf8",
    );
    const hijackRes = spawnSync("node", [lscBin, "check", "--backend=dafny", unusedHijackPath], {
      encoding: "utf8",
    });
    assert.notEqual(
      hijackRes.status,
      0,
      `unused local interface must not hijack imported Local union (stdout=${hijackRes.stdout}, stderr=${hijackRes.stderr})`,
    );

    // Positive control: re-exporting the same symbol through a barrel module
    // does not trigger a false collision.
    const barrelPath = path.join(dir, "barrel-same-symbol.ts");
    writeFileSync(
      barrelPath,
      `import { makeOne as makeDirect, type Entity } from "./one";
import { makeOne as makeBarrel } from "./reexport";

//@ ensures \\result === makeDirect() || \\result === makeBarrel()
export function pick(flag: boolean): Entity {
  return flag ? makeDirect() : makeBarrel();
}
`,
      "utf8",
    );
    const barrelRes = spawnSync("node", [lscBin, "check", "--backend=dafny", barrelPath], {
      encoding: "utf8",
    });
    assert.equal(
      barrelRes.status,
      0,
      `barrel re-export of the same symbol should verify (stdout=${barrelRes.stdout}, stderr=${barrelRes.stderr})`,
    );

    // Positive control: two script files (no import/export) in the same project
    // declaring the same local type name (e.g. examples/arrayFind.ts +
    // examples/autohavoc.ts under module: node16) keep each file's local type
    // rather than dropping it via an unrelated sibling script's symbol.
    writeFileSync(
      path.join(dir, "script-a.ts"),
      `type ScriptEntry = { key: string; val: number };\n`,
      "utf8",
    );
    const scriptBPath = path.join(dir, "script-b.ts");
    writeFileSync(
      scriptBPath,
      `interface ScriptEntry {
  id: string;
  name: string;
}

function readEntry(raw: any): string {
  //@ verify
  //@ autohavoc
  const entry: ScriptEntry = JSON.parse(raw);
  return entry.name;
}

function readEntryParam(entry: ScriptEntry): string {
  //@ verify
  return entry.name;
}
`,
      "utf8",
    );
    const scriptBRes = spawnSync("node", [lscBin, "check", "--backend=dafny", scriptBPath], {
      encoding: "utf8",
    });
    assert.equal(
      scriptBRes.status,
      0,
      `sibling script file with same type name should keep its own local interface (stdout=${scriptBRes.stdout}, stderr=${scriptBRes.stderr})`,
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("shadowed builtin collection names and undeclared/opaque user truthiness fail closed", () => {
  // Syntactic TypeNode and checker Type must not lower module-locally shadowed
  // builtin collection names (type aliases OR interfaces) to builtin array/set/map.
  for (const useTypeNode of [false, true]) {
    assert.equal(
      getVarType("export {}; type Array<T> = T | number; declare const x: Array<string>;", "x", { useTypeNode }).ty.kind,
      "user",
      `local type Array<T> (useTypeNode=${useTypeNode}) must not lower to array`,
    );
    assert.equal(
      getVarType("export {}; interface Array<T> { tag: T } declare const x: Array<string>;", "x", { useTypeNode }).ty.kind,
      "user",
      `local interface Array<T> (useTypeNode=${useTypeNode}) must not lower to array`,
    );
    assert.equal(
      getVarType("export {}; interface ReadonlyArray<T> { tag: T } declare const x: ReadonlyArray<string>;", "x", { useTypeNode }).ty.kind,
      "user",
      `local interface ReadonlyArray<T> (useTypeNode=${useTypeNode}) must not lower to array`,
    );
    assert.equal(
      getVarType("export {}; type Set<T> = T | number; declare const x: Set<string>;", "x", { useTypeNode }).ty.kind,
      "user",
      `local Set<T> (useTypeNode=${useTypeNode}) must not lower to set`,
    );
    assert.equal(
      getVarType("export {}; type Map<K, V> = K | V; declare const x: Map<string, number>;", "x", { useTypeNode }).ty.kind,
      "user",
      `local Map<K, V> (useTypeNode=${useTypeNode}) must not lower to map`,
    );
    assert.equal(
      getVarType("export {}; type Record<K, V> = K | V; declare const x: Record<string, number>;", "x", { useTypeNode }).ty.kind,
      "user",
      `local Record<K, V> (useTypeNode=${useTypeNode}) must not lower to map`,
    );
  }

  const dir = mkdtempSync(path.join(tmpdir(), "lsc-builtin-shadow-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    writeFileSync(
      path.join(dir, "dep.ts"),
      `export interface Box { a: number }
export type Thing<T> = T | number;
export type NonGenericThing = Box | number;
export function get(): Thing<Box> { return 0; }
export function getNonGeneric(): NonGenericThing { return 0; }
export function getMaybe(): Thing<Box> | undefined { return 0; }
`,
      "utf8",
    );

    const failCases: { name: string; code: string; checkExtractTy?: boolean }[] = [
      {
        name: "import-as-array-double-bang.ts",
        checkExtractTy: true,
        code: `import { get, type Thing as Array } from "./dep";

//@ ensures \\result
export function bad(): boolean {
  return !!get();
}
`,
      },
      {
        name: "import-as-array-if-truthiness.ts",
        code: `import { get, type Thing as Array } from "./dep";

//@ ensures \\result
export function bad(): boolean {
  if (get()) return true;
  return false;
}
`,
      },
      {
        name: "non-generic-union-double-bang.ts",
        code: `import { getNonGeneric } from "./dep";

//@ ensures \\result
export function bad(): boolean {
  return !!getNonGeneric();
}
`,
      },
      {
        name: "optional-opaque-if-truthiness.ts",
        code: `import { getMaybe, type Thing as Array } from "./dep";

//@ ensures \\result
export function bad(): boolean {
  const v = getMaybe();
  if (v) return true;
  return false;
}
`,
      },
      {
        name: "optional-opaque-double-bang.ts",
        code: `import { getMaybe, type Thing as Array } from "./dep";

//@ ensures \\result
export function bad(): boolean {
  return !!getMaybe();
}
`,
      },
      {
        name: "optional-opaque-logical-or.ts",
        code: `import { getMaybe, type Thing as Array, type Box } from "./dep";

//@ ensures \\result !== undefined
export function bad(fallback: Array<Box>): Array<Box> {
  return getMaybe() || fallback;
}
`,
      },
    ];

    for (const tc of failCases) {
      const filePath = path.join(dir, tc.name);
      writeFileSync(filePath, tc.code, "utf8");

      if (tc.checkExtractTy) {
        const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
        project.addSourceFileAtPath(path.join(dir, "dep.ts"));
        const sf = project.addSourceFileAtPath(filePath);
        const raw = extractModule(sf);
        const ext = raw.externs.find(e => e.flat === "get");
        assert.ok(ext, `${tc.name}: expected extern get`);
        assert.notEqual(ext.returnTy.kind, "array", `${tc.name}: Thing as Array must not lower to builtin array`);
        assert.equal(ext.returnTy.kind, "user");
      }

      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
        encoding: "utf8",
      });
      assert.notEqual(
        r.status,
        0,
        `${tc.name} must fail closed in lsc check (stdout=${r.stdout}, stderr=${r.stderr})`,
      );
    }

    // Positive control: genuine default-lib Array and Map still lower normally
    // in a file that shadows an unrelated builtin name (`Thing as Set`).
    const positivePath = path.join(dir, "genuine-builtins-alongside-shadow.ts");
    writeFileSync(
      positivePath,
      `import { type Thing as Set, type Box } from "./dep";

export function helper(s: Set<Box>): Set<Box> { return s; }

//@ verify
//@ ensures \\result === xs.length
export function count(xs: Array<Box>, m: Map<string, number>): number {
  return xs.length + (m.has("k") ? 0 : 0);
}
`,
      "utf8",
    );
    const posRes = spawnSync("node", [lscBin, "check", "--backend=dafny", positivePath], {
      encoding: "utf8",
    });
    assert.equal(
      posRes.status,
      0,
      `genuine default-lib Array/Map should still verify (stdout=${posRes.stdout}, stderr=${posRes.stderr})`,
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("selective //@ verify prunes unreachable unsupported top-level types while rejecting reachable, unskipped const, and whole-file uses", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-selective-prune-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    const passCases: { name: string; code: string }[] = [
      {
        name: "unused-variadic-tuple.ts",
        code: `type LogArgs = [format: string, ...args: number[]];

//@ verify
//@ ensures \\result === x
export function id(x: number): number {
  return x;
}
`,
      },
      {
        name: "unused-asserts-and-skipped-const.ts",
        code: `type AssertZero = (x: number) => asserts x is 0;
interface AssertInterface { (x: number): asserts x is 0; }
//@ skip
const badArgs: [format: string, ...args: number[]] = ["%d", 1];

//@ verify
//@ ensures \\result === x + 1
export function inc(x: number): number {
  return x + 1;
}
`,
      },
      {
        name: "overridden-param-type.ts",
        code: `type LogArgs = [format: string, ...args: number[]];

//@ verify
//@ type x number
//@ ensures \\result === x
export function id(x: LogArgs): number {
  return x as unknown as number;
}
`,
      },
    ];

    for (const tc of passCases) {
      const filePath = path.join(dir, tc.name);
      writeFileSync(filePath, tc.code, "utf8");
      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
        encoding: "utf8",
      });
      assert.equal(
        r.status,
        0,
        `${tc.name} should verify under selective //@ verify (stdout=${r.stdout}, stderr=${r.stderr})`,
      );
    }

    const rejectCases: { name: string; code: string; errRe: RegExp }[] = [
      {
        name: "reachable-direct-variadic.ts",
        errRe: /Variadic\/rest tuple type/,
        code: `type LogArgs = [format: string, ...args: number[]];

//@ verify
export function bad(x: LogArgs): boolean {
  return Boolean(x);
}
`,
      },
      {
        name: "reachable-transitive-interface.ts",
        errRe: /Variadic\/rest tuple type/,
        code: `type LogArgs = [format: string, ...args: number[]];
interface Wrap { args: LogArgs; }

//@ verify
export function bad(w: Wrap): number {
  return 0;
}
`,
      },
      {
        name: "reachable-transitive-array-alias.ts",
        errRe: /Variadic\/rest tuple type/,
        code: `type LogArgs = [format: string, ...args: number[]];
type Wrap = LogArgs[];

//@ verify
export function bad(w: Wrap): number {
  return w.length;
}
`,
      },
      {
        name: "reachable-record-value.ts",
        errRe: /Variadic\/rest tuple type/,
        code: `type LogArgs = [format: string, ...args: number[]];

//@ verify
export function bad(m: Record<string, LogArgs>): number {
  return 0;
}
`,
      },
      {
        name: "unskipped-const-variadic.ts",
        errRe: /Variadic\/rest tuple type/,
        code: `const badArgs: [format: string, ...args: number[]] = ["%d", 1];

//@ verify
//@ ensures \\result === x + 1
export function inc(x: number): number {
  return x + 1;
}
`,
      },
      {
        name: "reachable-const-variadic.ts",
        errRe: /Variadic\/rest tuple type/,
        code: `const badArgs: [format: string, ...args: number[]] = ["%d", 1];

//@ verify
export function bad(): boolean {
  return Boolean(badArgs);
}
`,
      },
      {
        name: "whole-file-mode-still-rejects.ts",
        errRe: /Variadic\/rest tuple type/,
        code: `type LogArgs = [format: string, ...args: number[]];

//@ ensures \\result === x
export function id(x: number): number {
  return x;
}
`,
      },
    ];

    for (const tc of rejectCases) {
      const filePath = path.join(dir, tc.name);
      writeFileSync(filePath, tc.code, "utf8");

      const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
      const sf = project.addSourceFileAtPath(filePath);
      assert.throws(() => extractModule(sf), tc.errRe, `${tc.name}: expected extractModule to reject`);

      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
        encoding: "utf8",
      });
      assert.notEqual(
        r.status,
        0,
        `${tc.name} must fail closed in lsc check (stdout=${r.stdout}, stderr=${r.stderr})`,
      );
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("resolveTypeNodeRefs preserves imported type emission order and declare-type shadowing", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-import-order-"));
  try {
    writeFileSync(
      path.join(dir, "dep.ts"),
      `export type Req =
  | { kind: "bash"; command: string }
  | { kind: "other"; tool: string };

export interface TToolResult {
  toolCallId: string;
  isError: boolean;
}

export type Shadowed = { kind: "a"; x: number } | { kind: "b"; y: string };
`,
      "utf8",
    );
    const mainPath = path.join(dir, "main.ts");
    writeFileSync(
      mainPath,
      `import { type Req, type TToolResult, type Shadowed } from "./dep";

//@ declare-type Shadowed { kind: string }

export interface SCall {
  id: string;
  req: Req;
}

export function batch(calls: SCall[], done: TToolResult[]): number {
  //@ verify
  return calls.length + done.length;
}

export function anchorReq(req: Req): Req {
  //@ verify
  return req;
}

export function takeShadowed(s: Shadowed): Shadowed {
  //@ verify
  return s;
}
`,
      "utf8",
    );

    const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
    project.addSourceFileAtPath(path.join(dir, "dep.ts"));
    const sf = project.addSourceFileAtPath(mainPath);
    const mod = extractModule(sf);
    const declNames = mod.typeDecls.map(d => d.name);

    assert.ok(declNames.includes("Req"), `expected Req in ${declNames.join(", ")}`);
    assert.ok(declNames.includes("TToolResult"), `expected TToolResult in ${declNames.join(", ")}`);
    assert.ok(
      declNames.indexOf("Req") < declNames.indexOf("TToolResult"),
      `expected Req before TToolResult via SCall.req traversal, got: ${declNames.join(", ")}`,
    );
    const shadowedDecls = mod.typeDecls.filter(d => d.name === "Shadowed");
    assert.equal(
      shadowedDecls.length,
      1,
      `expected exactly one Shadowed declaration, got: ${JSON.stringify(shadowedDecls)}`,
    );
    assert.equal(
      shadowedDecls[0].kind,
      "record",
      `declare-type Shadowed must keep its declared record shape rather than materializing imported union`,
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("double-underscore named declarations participate in type-name collision checking", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-dunder-collision-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    writeFileSync(
      path.join(dir, "one.ts"),
      `export interface __Entity { value: Box }
export type __Alias = { value: Box };
export interface Box { n: number }
`,
      "utf8",
    );
    writeFileSync(
      path.join(dir, "two.ts"),
      `export interface Local { value: string }
export function read(): Local { return { value: "" }; }
`,
      "utf8",
    );

    const cases: { name: string; code: string }[] = [
      {
        name: "dunder-interface-import-collision.ts",
        code: `import type { __Entity as Local } from "./one";
import { read } from "./two";

//@ verify
//@ ensures \\result
export function check(x: Local): boolean { return !!read().value; }
`,
      },
      {
        name: "dunder-alias-import-collision.ts",
        code: `import type { __Alias as Local } from "./one";
import { read } from "./two";

//@ verify
//@ ensures \\result
export function check(x: Local): boolean { return !!read().value; }
`,
      },
    ];

    for (const tc of cases) {
      const filePath = path.join(dir, tc.name);
      writeFileSync(filePath, tc.code, "utf8");

      const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
      project.addSourceFileAtPath(path.join(dir, "one.ts"));
      project.addSourceFileAtPath(path.join(dir, "two.ts"));
      const sf = project.addSourceFileAtPath(filePath);
      assert.throws(() => extractModule(sf), /Type name collision/, `${tc.name} must throw collision error`);

      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
        encoding: "utf8",
      });
      assert.notEqual(
        r.status,
        0,
        `${tc.name} must fail closed in lsc check (stdout=${r.stdout}, stderr=${r.stderr})`,
      );
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("Array.isArray union synthesis skips non-array arms that can admit runtime arrays", () => {
  // Both syntactic (useTypeNode: true) and checker-based (useTypeNode: false) extraction
  // must skip ArrayOf_* synthesis when the other arm can hold runtime JS arrays.
  for (const useTypeNode of [false, true]) {
    for (const [label, decls, typeExpr] of [
      [
        "local Array interface",
        "export {}; interface Array<T = string> { length: number; [n: number]: T } interface Box { value: number }",
        "Box[] | Array",
      ],
      [
        "array-like interface",
        "export {}; interface ArrayLikeShape<T = string> { length: number; [n: number]: T } interface Box { value: number }",
        "Box[] | ArrayLikeShape",
      ],
      [
        "tuple arm",
        "export {}; interface Box { value: number }",
        "Box[] | [string]",
      ],
      [
        "length-only interface",
        "export {}; interface HasLength { length: number } interface Box { value: number }",
        "Box[] | HasLength",
      ],
      [
        "Record<string, any>",
        "export {}; interface Box { value: number }",
        "Box[] | Record<string, any>",
      ],
    ] as const) {
      const synthDecls: TypeDeclInfo[] = [];
      const res = getVarType(`${decls}\ndeclare const x: ${typeExpr};`, "x", {
        useTypeNode,
        ctx: { synthArrayUnions: synthDecls },
      });
      assert.equal(
        synthDecls.some(d => d.discriminant === "__isArray__"),
        false,
        `${label} (useTypeNode=${useTypeNode}) must not synthesize __isArray__ union (got ${JSON.stringify(res.ty)})`,
      );
    }

    // Genuine non-array arms still synthesize ArrayOf_* unions.
    for (const [label, decls, typeExpr, expectedName] of [
      [
        "primitive string arm",
        "export {}; interface Box { value: number }",
        "Box[] | string",
        "ArrayOf_Box_Or_string",
      ],
      [
        "disjoint record arm",
        "export {}; interface Box { value: number } interface Tag { label: string }",
        "Box[] | Tag",
        "ArrayOf_Box_Or_Tag",
      ],
      [
        "Record<string, number> arm",
        "export {}; interface Box { value: number }",
        "Box[] | Record<string, number>",
        "ArrayOf_Box_Or_Record_string_number",
      ],
    ] as const) {
      const synthDecls: TypeDeclInfo[] = [];
      const res = getVarType(`${decls}\ndeclare const x: ${typeExpr};`, "x", {
        useTypeNode,
        ctx: { synthArrayUnions: synthDecls },
      });
      assert.deepEqual(
        res.ty,
        { kind: "user", name: expectedName },
        `${label} (useTypeNode=${useTypeNode}) should still synthesize ${expectedName}`,
      );
      assert.equal(synthDecls.some(d => d.name === expectedName && d.discriminant === "__isArray__"), true);
    }
  }

  // End-to-end: Box[] | Array (local Array interface) must fail closed rather than verify false contract.
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-array-union-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    const filePath = path.join(dir, "check.ts");
    writeFileSync(
      filePath,
      `interface Array<T = string> { length: number; [n: number]: T }
interface Box { value: number }

//@ ensures \\result
export function good(xs: Box[] | Array): boolean {
  if (Array.isArray(xs)) {
    return xs.length === 0 || !!xs[0];
  }
  return true;
}
`,
      "utf8",
    );
    const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
      encoding: "utf8",
    });
    assert.notEqual(
      r.status,
      0,
      `local Array interface in Box[] | Array must not verify false contract (stdout=${r.stdout}, stderr=${r.stderr})`,
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("optional callback truthiness guards verify in Dafny for direct callbacks, aliases, and double negation", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-opt-cb-truthy-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    const filePath = path.join(dir, "sample.ts");
    writeFileSync(
      filePath,
      `type Cb = (x: number) => number;

//@ ensures (f === undefined) ==> \\result === 0
export function run(f: ((x: number) => number) | undefined): number {
  if (f) return f(1);
  return 0;
}

//@ ensures \\result === 0
export function runAbsent(): number {
  return run(undefined);
}

//@ ensures \\result === 42
export function runPresent(): number {
  return run((x: number) => x + 41);
}

//@ ensures (f === undefined) ==> \\result === 0
export function runAlias(f: Cb | undefined): number {
  if (f) return f(1);
  return 0;
}

//@ ensures \\result === 42
export function runAliasPresent(): number {
  return runAlias((x: number) => x + 41);
}

//@ ensures \\result === (f !== undefined)
export function hasCb(f: ((x: number) => number) | undefined): boolean {
  return !!f;
}
`,
      "utf8",
    );
    const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
      encoding: "utf8",
    });
    assert.equal(
      r.status,
      0,
      `optional callback truthiness should verify in Dafny (stdout=${r.stdout}, stderr=${r.stderr})`,
    );

    // Non-variable function expressions (e.g. unchecked `fs[0]`) must NOT fold
    // truthiness to constant true and erase the indexing obligation.
    for (const [name, code] of [
      [
        "indexed-callback-double-bang.ts",
        `//@ ensures \\result
export function present(fs: ((x: number) => number)[]): boolean {
  return !!fs[0];
}
`,
      ],
      [
        "indexed-callback-if.ts",
        `//@ ensures \\result
export function present(fs: ((x: number) => number)[]): boolean {
  if (fs[0]) return true;
  return false;
}
`,
      ],
      [
        "indexed-callback-alias-double-bang.ts",
        `type Cb = (x: number) => number;
//@ ensures \\result
export function present(fs: Cb[]): boolean {
  return !!fs[0];
}
`,
      ],
    ] as const) {
      const badPath = path.join(dir, name);
      writeFileSync(badPath, code, "utf8");
      const badRes = spawnSync("node", [lscBin, "check", "--backend=dafny", badPath], {
        encoding: "utf8",
      });
      assert.notEqual(
        badRes.status,
        0,
        `${name} must not fold unchecked function element truthiness to true (stdout=${badRes.stdout}, stderr=${badRes.stderr})`,
      );
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("lsc info --typed schema 2 preserves record repr when //@ type overrides a Record parameter", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-info-override-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    const filePath = path.join(dir, "sample.ts");
    writeFileSync(
      filePath,
      `export function f(m: Record<string, number>, i: number, k = 0): number {
  //@ type m Map<string,number>
  //@ type i nat
  //@ type k nat
  return i + k;
}
`,
      "utf8",
    );
    const r = spawnSync("node", [lscBin, "info", "--typed", filePath], {
      encoding: "utf8",
    });
    assert.equal(r.status, 0, `lsc info --typed failed (stdout=${r.stdout}, stderr=${r.stderr})`);
    const typedJson = JSON.parse(r.stdout);
    assert.equal(typedJson.schema, 2);
    const params = typedJson.functions[0].params;
    assert.equal(params[0].name, "m");
    assert.equal("tsType" in params[0], false);
    assert.deepEqual(params[0].ty, { kind: "map", key: { kind: "string" }, value: { kind: "int" }, record: true });
    assert.equal(params[1].name, "i");
    assert.deepEqual(params[1].ty, { kind: "nat" });
    assert.equal(params[2].name, "k");
    assert.deepEqual(params[2].ty, { kind: "nat" });
    assert.equal("body" in typedJson.functions[0], false, "default --typed omits function bodies");

    const rBodies = spawnSync("node", [lscBin, "info", "--typed", "--bodies", filePath], {
      encoding: "utf8",
    });
    assert.equal(rBodies.status, 0, `lsc info --typed --bodies failed (stderr=${rBodies.stderr})`);
    const withBodies = JSON.parse(rBodies.stdout);
    assert.ok(Array.isArray(withBodies.functions[0].body), "--bodies includes resolved TStmt[]");
    assert.equal(withBodies.functions[0].body[0].kind, "return");

    const bad = spawnSync("node", [lscBin, "info", "--bodies", filePath], { encoding: "utf8" });
    assert.notEqual(bad.status, 0);
    assert.match(bad.stderr, /--bodies is only valid with `lsc info --typed`/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("//@ type \\result override bypasses return-type synthesis for hidden unsupported aliases", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-result-override-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    const passPath = path.join(dir, "pass.ts");
    writeFileSync(
      passPath,
      `type Validator = (v: number) => asserts v is 0;

//@ verify
//@ type v unknown
//@ type \\result unknown
//@ ensures \\result === v
export function id(v: Validator): Validator { return v; }

export class Holder {
  //@ verify
  //@ type v unknown
  //@ type \\result unknown
  //@ ensures \\result === v
  pass(v: Validator): Validator { return v; }
}
`,
      "utf8",
    );
    const passRes = spawnSync("node", [lscBin, "check", "--backend=dafny", passPath], {
      encoding: "utf8",
    });
    assert.equal(
      passRes.status,
      0,
      `result override should verify without resolving hidden Validator alias (stdout=${passRes.stdout}, stderr=${passRes.stderr})`,
    );

    const failPath = path.join(dir, "fail.ts");
    writeFileSync(
      failPath,
      `type Validator = (v: number) => asserts v is 0;

//@ verify
//@ type v unknown
export function exposed(v: Validator): Validator { return v; }
`,
      "utf8",
    );
    const failRes = spawnSync("node", [lscBin, "check", "--backend=dafny", failPath], {
      encoding: "utf8",
    });
    assert.notEqual(
      failRes.status,
      0,
      `unoverridden Validator return type must still fail closed (stdout=${failRes.stdout}, stderr=${failRes.stderr})`,
    );
    assert.match(failRes.stdout + failRes.stderr, /Assertion function type alias 'Validator' is not supported/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("overloaded callables fail closed instead of keeping only the first signature", () => {
  // Unit check: multi-signature callables do not lower to `fn`, while single-signature callables still do.
  const overloaded = getVarType(
    "interface R { n: number } declare const f: { (x: 1): R; (x: 2): undefined };",
    "f",
    { useTypeNode: false },
  );
  assert.notEqual(overloaded.ty.kind, "fn");
  const single = getVarType(
    "declare const f: { (x: number): number };",
    "f",
    { useTypeNode: false },
  );
  assert.deepEqual(single.ty, { kind: "fn", params: [{ kind: "int" }], result: { kind: "int" } });

  const dir = mkdtempSync(path.join(tmpdir(), "lsc-overloaded-callable-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    for (const [name, code] of [
      [
        "overloaded-field.ts",
        `interface R { n: number }
interface Box { f: { (x: 1): R; (x: 2): undefined } }
//@ ensures \\result
export function present(box: Box): boolean {
  return !!box.f(2);
}
`,
      ],
      [
        "overloaded-method.ts",
        `interface R { n: number }
interface Box { f(x: 1): R; f(x: 2): undefined }
//@ ensures \\result
export function present(box: Box): boolean {
  return !!box.f(2);
}
`,
      ],
      [
        "overloaded-alias.ts",
        `interface R { n: number }
type Overloaded = { (x: 1): R; (x: 2): undefined };
//@ ensures \\result
export function present(f: Overloaded): boolean {
  return !!f(2);
}
`,
      ],
    ] as const) {
      const filePath = path.join(dir, name);
      writeFileSync(filePath, code, "utf8");
      const r = spawnSync("node", [lscBin, "check", "--backend=dafny", filePath], {
        encoding: "utf8",
      });
      assert.notEqual(
        r.status,
        0,
        `${name} must fail closed instead of verifying false contract (stdout=${r.stdout}, stderr=${r.stderr})`,
      );
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("local //@ type overrides bypass eager TS extraction for initialized bindings without fabricating defaults for uninitialized ones", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-local-override-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    const passPath = path.join(dir, "pass.ts");
    writeFileSync(
      passPath,
      `//@ ensures \\result === 2
export function len(): number {
  //@ type xs number[]
  const xs: [number, ...number[]] = [1, 2];
  return xs.length;
}
`,
      "utf8",
    );
    const passRes = spawnSync("node", [lscBin, "check", "--backend=dafny", passPath], {
      encoding: "utf8",
    });
    assert.equal(
      passRes.status,
      0,
      `local //@ type override on initialized variadic tuple should verify (stdout=${passRes.stdout}, stderr=${passRes.stderr})`,
    );

    // An uninitialized overridden local must NOT synthesize `ys := []` before a read.
    const uninitFalsePath = path.join(dir, "uninit-false.ts");
    writeFileSync(
      uninitFalsePath,
      `//@ ensures \\result
export function initialized(): boolean {
  //@ type ys number[]
  let ys: [number, ...number[]];
  const hasValues = () => ys !== undefined;
  const result = hasValues();
  ys = [0];
  return result;
}
`,
      "utf8",
    );
    const uninitRes = spawnSync("node", [lscBin, "check", "--backend=dafny", uninitFalsePath], {
      encoding: "utf8",
    });
    assert.notEqual(
      uninitRes.status,
      0,
      `uninitialized overridden local must fail closed rather than verify false contract (stdout=${uninitRes.stdout}, stderr=${uninitRes.stderr})`,
    );

    const failPath = path.join(dir, "fail.ts");
    writeFileSync(
      failPath,
      `export function bad(): number {
  const xs: [number, ...number[]] = [1, 2];
  return xs.length;
}
`,
      "utf8",
    );
    const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
    const sf = project.addSourceFileAtPath(failPath);
    assert.throws(() => extractModule(sf), /Variadic\/rest tuple type/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});


test("string-union constructor order follows source order across shared-Project batch and single-file runs, including shared alias diamonds", () => {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-enum-order-"));
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  try {
    const aPath = path.join(dir, "a.ts");
    const bPath = path.join(dir, "b.ts");
    writeFileSync(
      path.join(dir, "tsconfig.json"),
      JSON.stringify({
        compilerOptions: { strict: true, target: "ES2022", module: "ESNext", moduleResolution: "bundler" },
        include: ["*.ts"],
      }),
      "utf8",
    );
    writeFileSync(
      aPath,
      `export type A = "d" | "c" | "b" | "a";
export function fa(x: A): A { return x; }
`,
      "utf8",
    );
    writeFileSync(
      bPath,
      `export type Base = "a" | "b";
export type Left = Base | "c";
export type Right = Base | "d";
export type B = Left | Right;
export function fb(x: B): B { return x; }
`,
      "utf8",
    );
    writeFileSync(path.join(dir, "LemmaScript-files.txt"), "a.ts\nb.ts\n", "utf8");

    // In-memory shared Project: extracting A ("d" | "c" | "b" | "a") before B keeps diamond source order.
    const project = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ES2022 } });
    const sfA = project.addSourceFileAtPath(aPath);
    const sfB = project.addSourceFileAtPath(bPath);
    const modA = extractModule(sfA);
    const modB = extractModule(sfB);
    assert.deepEqual(modA.typeDecls.find(d => d.name === "A")?.values, ["d", "c", "b", "a"]);
    assert.deepEqual(modB.typeDecls.find(d => d.name === "B")?.values, ["a", "b", "c", "d"]);

    // End-to-end CLI with tsconfig.json so batch check shares one TS checker across a.ts and b.ts.
    const single = spawnSync("node", [lscBin, "gen", "--backend=dafny", bPath], {
      cwd: dir,
      env: { ...process.env, LSC_RUN_LOG: "false" },
      encoding: "utf8",
    });
    assert.equal(single.status, 0, single.stdout + single.stderr);
    const singleGen = readFileSync(path.join(dir, "b.dfy.gen"), "utf8");
    assert.match(singleGen, /datatype B = a \| b \| c \| d/);

    const batchGenA = spawnSync("node", [lscBin, "gen", "--backend=dafny", aPath], {
      cwd: dir,
      env: { ...process.env, LSC_RUN_LOG: "false" },
      encoding: "utf8",
    });
    assert.equal(batchGenA.status, 0, batchGenA.stdout + batchGenA.stderr);

    const batchCheck = spawnSync("node", [lscBin, "gen-check", "--backend=dafny"], {
      cwd: dir,
      env: { ...process.env, LSC_RUN_LOG: "false" },
      encoding: "utf8",
    });
    assert.equal(
      batchCheck.status,
      0,
      `batch gen-check must match single-file enum order (stdout=${batchCheck.stdout}, stderr=${batchCheck.stderr})`,
    );
    assert.equal(readFileSync(path.join(dir, "b.dfy.gen"), "utf8"), singleGen);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("schema 2: nested Map vs Record repr tags and structured Ty.user.args across both backends", () => {
  for (const useTypeNode of [false, true]) {
    assert.deepEqual(
      getVarType("declare const x: Map<string, Record<string, number>>;", "x", { useTypeNode }).ty,
      {
        kind: "map",
        key: { kind: "string" },
        value: { kind: "map", key: { kind: "string" }, value: { kind: "int" }, record: true },
      },
    );
    assert.deepEqual(
      getVarType("declare const x: Record<string, Map<string, number>>[];", "x", { useTypeNode }).ty,
      {
        kind: "array",
        elem: {
          kind: "map",
          key: { kind: "string" },
          value: { kind: "map", key: { kind: "string" }, value: { kind: "int" } },
          record: true,
        },
      },
    );
  }

  const code = `
    type Result<T, E> = { ok: true; value: T } | { ok: false; error: E };
    export function wrap(n: number): Result<number, string[]> {
      return { ok: true, value: n };
    }
  `;
  const project = makeProject(true);
  const sf = project.createSourceFile("generic-args.ts", code, { overwrite: true });
  const raw = extractModule(sf);
  const fn = raw.functions.find(f => f.name === "wrap");
  assert.ok(fn);
  const expectedRet: Ty = {
    kind: "user",
    name: "Result",
    args: [{ kind: "int" }, { kind: "array", elem: { kind: "string" } }],
  };
  assert.deepEqual(fn.returnTy, expectedRet);
  assert.equal(tyToCanonical(fn.returnTy), "Result<int, seq<string>>");

  const visited: string[] = [];
  forEachTyChild(expectedRet, c => visited.push(c.kind));
  assert.deepEqual(visited, ["int", "array"]);

  const narrowed = narrowModule(resolveModule(raw));
  const dafnyMod = transformModuleDafny(narrowed);
  const dafny = emitDafnyFile(
    { ...dafnyMod.defFile, decls: [...(dafnyMod.typesFile?.decls ?? []), ...dafnyMod.defFile.decls] },
    "generic-args.ts",
  );
  assert.match(dafny, /function wrap\(n: int\): Result<int, seq<string>>/);

  resetLeanModule();
  const leanMod = transformModule(narrowed);
  const lean = emitLeanFile(
    { ...leanMod.defFile, decls: [...(leanMod.typesFile?.decls ?? []), ...leanMod.defFile.decls] },
  );
  assert.match(lean, /def wrap \(n : Int\) : Result Int \(Array String\)/);
});

test("schema 2 review regressions: record-union spacing, Set<Exclude<...>>, nested //@ type map repr, mixed Map/Record tuple", () => {
  const lscBin = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-schema2-review-"));
  try {
    // 1. Whitespace-insensitive and generic-bounded record-union parameter projection
    const unionPath = path.join(dir, "record-union.ts");
    writeFileSync(
      unionPath,
      `type A = { n: number };
type B = { n: number; s: string };
export function getN(x: A|B): number {
  //@ ensures \\result === x.n
  return x.n;
}

interface Connection { source: string; target: string; }
interface EdgeBase { id: string; source: string; target: string; }
export function addEdge<EdgeType extends EdgeBase>(edgeParams: EdgeType | Connection): string {
  //@ ensures \\result === edgeParams.source
  return edgeParams.source;
}
export function addEdgeCompact<EdgeType extends EdgeBase>(edgeParams: EdgeType|Connection): string {
  //@ ensures \\result === edgeParams.target
  return edgeParams.target;
}
`,
      "utf8",
    );
    const unionCheck = spawnSync("node", [lscBin, "check", "--backend=dafny", unionPath], { encoding: "utf8" });
    assert.equal(unionCheck.status, 0, unionCheck.stdout + unionCheck.stderr);
    const unionDfy = readFileSync(path.join(dir, "record-union.dfy.gen"), "utf8");
    assert.match(unionDfy, /function getN\(x: A\): int/);
    assert.match(unionDfy, /function addEdge\(edgeParams: Connection\): string/);
    assert.match(unionDfy, /function addEdgeCompact\(edgeParams: Connection\): string/);
    assert.doesNotMatch(unionDfy, /type A\|B/);
    assert.doesNotMatch(unionDfy, /type EdgeBase \| Connection/);

    // 2. `new Set<Exclude<string | number, string>>([1, 2]).size` falls back to checker Type
    const excludePath = path.join(dir, "set-exclude.ts");
    writeFileSync(
      excludePath,
      `export function excludedSetSize(): number {
  //@ ensures \\result === 2
  return new Set<Exclude<string | number, string>>([1, 2]).size;
}
`,
      "utf8",
    );
    const excludeCheck = spawnSync("node", [lscBin, "check", "--backend=dafny", excludePath], { encoding: "utf8" });
    assert.equal(excludeCheck.status, 0, excludeCheck.stdout + excludeCheck.stderr);

    // 3. Recursive `record` repr preservation across containers & dictionary shapes under `//@ type` overrides
    const overridePath = path.join(dir, "nested-override.ts");
    writeFileSync(
      overridePath,
      `interface Dict { [key: string]: number; }
interface SubMap extends Map<string, number> {}
type Counts = Record<"a" | "b", number>;
export function lookupAll(
  xs: Record<string, number>[],
  ys: Map<string, number>[],
  nested: Record<string, Map<string, number>>,
  mixed: [Record<string, number>, Map<string, number>],
  dict: Dict,
  counts: Counts,
  dicts: Dict[],
  countsList: Counts[],
  subMap: SubMap,
  key: string,
): number {
  //@ type xs Map<string,nat>[]
  //@ type ys Record<string,nat>[]
  //@ type nested Map<string,Map<string,nat>>
  //@ type mixed [Map<string,nat>,Map<string,nat>]
  //@ type dict Map<string,nat>
  //@ type counts Map<string,nat>
  //@ type dicts Map<string,nat>[]
  //@ type countsList Map<string,nat>[]
  //@ type subMap Record<string,nat>
  return xs.length + ys.length + (nested[key]?.get(key) ?? 0) + (mixed[0][key] ?? 0) + (mixed[1].get(key) ?? 0)
    + (dict[key] ?? 0) + (counts["a"] ?? 0) + dicts.length + countsList.length + (subMap.get(key) ?? 0);
}
`,
      "utf8",
    );
    const overrideInfo = spawnSync("node", [lscBin, "info", "--typed", overridePath], { encoding: "utf8" });
    assert.equal(overrideInfo.status, 0, overrideInfo.stdout + overrideInfo.stderr);
    const overrideParams = JSON.parse(overrideInfo.stdout).functions[0].params;
    assert.deepEqual(overrideParams[0].ty, {
      kind: "array",
      elem: { kind: "map", key: { kind: "string" }, value: { kind: "nat" }, record: true },
    });
    assert.deepEqual(overrideParams[1].ty, {
      kind: "array",
      elem: { kind: "map", key: { kind: "string" }, value: { kind: "nat" } },
    });
    assert.deepEqual(overrideParams[2].ty, {
      kind: "map",
      key: { kind: "string" },
      value: { kind: "map", key: { kind: "string" }, value: { kind: "nat" } },
      record: true,
    });
    assert.deepEqual(overrideParams[3].ty, {
      kind: "tuple",
      elems: [
        { kind: "map", key: { kind: "string" }, value: { kind: "nat" }, record: true },
        { kind: "map", key: { kind: "string" }, value: { kind: "nat" } },
      ],
    });
    assert.deepEqual(overrideParams[4].ty, { kind: "map", key: { kind: "string" }, value: { kind: "nat" }, record: true });
    assert.deepEqual(overrideParams[5].ty, { kind: "map", key: { kind: "string" }, value: { kind: "nat" }, record: true });
    assert.deepEqual(overrideParams[6].ty, {
      kind: "array",
      elem: { kind: "map", key: { kind: "string" }, value: { kind: "nat" }, record: true },
    });
    assert.deepEqual(overrideParams[7].ty, {
      kind: "array",
      elem: { kind: "map", key: { kind: "string" }, value: { kind: "nat" }, record: true },
    });
    assert.deepEqual(overrideParams[8].ty, { kind: "map", key: { kind: "string" }, value: { kind: "nat" } });

    // 4. Mixed `[Map<string, number>, Record<string, number>]` tuple stays a tuple (preserves slot 2 `record: true`)
    const mixedTuplePath = path.join(dir, "mixed-tuple.ts");
    writeFileSync(
      mixedTuplePath,
      `export function readPair(p: [Map<string, number>, Record<string, number>], k: string): number {
  return (p[0].get(k) ?? 0) + (p[1][k] ?? 0);
}
`,
      "utf8",
    );
    const tupleInfo = spawnSync("node", [lscBin, "info", "--typed", mixedTuplePath], { encoding: "utf8" });
    assert.equal(tupleInfo.status, 0, tupleInfo.stdout + tupleInfo.stderr);
    const expectedMixedTuple: Ty = {
      kind: "tuple",
      elems: [
        { kind: "map", key: { kind: "string" }, value: { kind: "int" } },
        { kind: "map", key: { kind: "string" }, value: { kind: "int" }, record: true },
      ],
    };
    assert.deepEqual(JSON.parse(tupleInfo.stdout).functions[0].params[0].ty, expectedMixedTuple);
    assert.deepEqual(parseSpecType("[Map<string, number>, Record<string, number>]"), expectedMixedTuple);
    assert.deepEqual(
      getVarType("declare const x: [Map<string, number>, Record<string, number>];", "x", { useTypeNode: true }).ty,
      expectedMixedTuple,
    );
    assert.deepEqual(
      getVarType("declare const x: [Map<string, number>, Record<string, number>];", "x", { useTypeNode: false }).ty,
      expectedMixedTuple,
    );
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
