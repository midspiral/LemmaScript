import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { ModuleKind, ModuleResolutionKind, Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { checkModuleLiveAliases } from "../src/alias-check-pass.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileMultiFile(
  files: Record<string, string>,
  entry: string,
  validateDependency?: (sf: import("ts-morph").SourceFile) => void,
) {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      module: ModuleKind.NodeNext,
      moduleResolution: ModuleResolutionKind.NodeNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
    useInMemoryFileSystem: true,
  });
  for (const [name, text] of Object.entries(files)) {
    project.createSourceFile(name, text, { overwrite: true });
  }
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const sf = project.getSourceFileOrThrow(entry);
  return narrowModule(resolveModule(extractModule(sf, undefined, validateDependency)));
}

function compileDafny(files: Record<string, string>, entry: string): string {
  const { typesFile, defFile } = transformModuleDafny(compileMultiFile(files, entry));
  const mod = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(mod, entry.replace(/^\//, ""));
}

function compileLean(files: Record<string, string>, entry: string): { types: string; def: string } {
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(compileMultiFile(files, entry));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return {
    types: optTypes ? emitLeanFile(optTypes) : "",
    def: emitLeanFile(optDef),
  };
}

function verifyDafny(dfyText: string): { status: number | null; output: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-imported-const-dfy-"));
  try {
    const filePath = join(dir, "check.dfy");
    writeFileSync(filePath, dfyText);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit", "15", filePath], {
      encoding: "utf8",
      timeout: 60_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
const hasLean = !leanProbe.error && leanProbe.status === 0;

function checkStandaloneLean(typesText: string, checkCode: string): void {
  const dir = mkdtempSync(join(tmpdir(), "lsc-imported-const-lean-"));
  try {
    const standalone = typesText.replace(/^import LemmaScript$/m, "import Std") + "\n" + checkCode + "\n";
    const filePath = join(dir, "check.lean");
    writeFileSync(filePath, standalone);
    const res = spawnSync("lean", [filePath], { encoding: "utf8", timeout: 60_000 });
    assert.ifError(res.error);
    assert.equal(res.status, 0, `Lean check failed:\n${standalone}\nOutput:\n${res.stdout}\n${res.stderr}`);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("issue #265: spreading an imported const array in Set constructor verifies on Dafny and Lean", () => {
  const files = {
    "/a.ts": `export const methods = ["get", "post"];\n`,
    "/b.verify.ts": `
import { methods } from "./a.js";
const known = new Set<string>([...methods, "put"]);
const direct = new Set<string>(methods);
const dedup = [...new Set([...methods, "put", "get"])];

export function isKnown(method: string): boolean {
  //@ verify
  //@ ensures \\result <==> (method === "get" || method === "post" || method === "put")
  return known.has(method);
}

export function isBase(m: string): boolean {
  //@ verify
  //@ ensures \\result <==> (m === "get" || m === "post")
  return direct.has(m);
}

export function dedupMethods(): string[] {
  //@ verify
  return dedup;
}
`,
  };

  const dafny = compileDafny(files, "/b.verify.ts");
  const res = verifyDafny(dafny + `
lemma CheckDedupOrder()
  ensures dedupMethods() == ["get", "post", "put"]
{
  var xs := methods + ["put", "get"];
  assert xs == ["get", "post", "put", "get"];
  assert SeqDistinct(xs[..0]) == [];
  assert xs[..1][..0] == xs[..0] && SeqDistinct(xs[..1]) == ["get"];
  assert xs[..2][..1] == xs[..1] && SeqDistinct(xs[..2]) == ["get", "post"];
  assert xs[..3][..2] == xs[..2] && SeqDistinct(xs[..3]) == ["get", "post", "put"];
  assert xs[..3] == xs[..|xs| - 1] && SeqDistinct(xs) == ["get", "post", "put"];
  assert dedup == SeqDistinct(xs);
}
`);
  assert.equal(res.status, 0, res.output);

  const lean = compileLean(files, "/b.verify.ts");
  // Constants must precede `namespace Pure` in `.types.lean` so pure mirrors resolve them.
  assert.ok(lean.types.indexOf("def known") < lean.types.indexOf("namespace Pure"), lean.types);
  // Velvet keyword `method` must be escaped.
  assert.match(lean.def, /\(«method» : String\)/);
  if (hasLean) {
    checkStandaloneLean(lean.types, `
example : Pure.isKnown "get" = true := by simp [Pure.isKnown, known, methods]
example : Pure.isKnown "post" = true := by simp [Pure.isKnown, known, methods]
example : Pure.isKnown "put" = true := by simp [Pure.isKnown, known, methods]
example : Pure.isKnown "delete" = false := by simp [Pure.isKnown, known, methods]
example : Pure.isBase "get" = true := by simp [Pure.isBase, direct, methods]
example : Pure.isBase "put" = false := by simp [Pure.isBase, direct, methods]
example : Pure.dedupMethods = #["get", "post", "put"] := by rfl
`);
  }
});

test("issue #264: cross-file as const array import resolves with typed element operations on Dafny and Lean", () => {
  const files = {
    "/a.ts": `export const methods = ["get", "post", "put"] as const;\n`,
    "/b.verify.ts": `
import { methods } from "./a.js";

export function isKnown(m: string): boolean {
  //@ verify
  //@ ensures \\result <==> (m === "get" || m === "post" || m === "put")
  return (methods as readonly string[]).includes(m);
}

export function methodCount(): number {
  //@ verify
  //@ ensures \\result === 3
  return methods.length;
}
`,
  };

  const dafny = compileDafny(files, "/b.verify.ts");
  const res = verifyDafny(dafny);
  assert.equal(res.status, 0, res.output);

  const lean = compileLean(files, "/b.verify.ts");
  if (hasLean) {
    checkStandaloneLean(lean.types, `
example : Pure.isKnown "get" = true := by simp [Pure.isKnown, methods]
example : Pure.isKnown "put" = true := by simp [Pure.isKnown, methods]
example : Pure.isKnown "delete" = false := by simp [Pure.isKnown, methods]
example : Pure.methodCount = 3 := by decide
`);
  }
});

test("supports chained imports, barrel re-exports, as const tuples, renamed imports, and collision avoidance", () => {
  const files = {
    "/base.ts": `
export const HEAD = "head";
export const readOnly = ["get", HEAD] as const;
`,
    "/barrel.ts": `
import { readOnly } from "./base.js";
export const methods = [...readOnly, "post"];
`,
    "/other.ts": `
export const methods: readonly string[] = ["delete"];
`,
    "/reexport.ts": `
export { methods } from "./other.js";
`,
    "/main.ts": `
import { methods as primary } from "./barrel.js";
import { methods as secondary } from "./reexport.js";
const methods = ["local"];
const all = new Set<string>([...primary, ...secondary, ...methods]);

export function hasMethod(m: string): boolean {
  //@ verify
  //@ ensures \\result <==> (m === "get" || m === "head" || m === "post" || m === "delete" || m === "local")
  return all.has(m);
}
`,
  };

  const dafny = compileDafny(files, "/main.ts");
  const res = verifyDafny(dafny);
  assert.equal(res.status, 0, res.output);

  const lean = compileLean(files, "/main.ts");
  if (hasLean) {
    checkStandaloneLean(lean.types, `
example : Pure.hasMethod "head" = true := by simp [Pure.hasMethod, all, primary, secondary, methods]
example : Pure.hasMethod "delete" = true := by simp [Pure.hasMethod, all, primary, secondary, methods]
example : Pure.hasMethod "local" = true := by simp [Pure.hasMethod, all, primary, secondary, methods]
example : Pure.hasMethod "patch" = false := by simp [Pure.hasMethod, all, primary, secondary, methods]
`);
  }
});

test("fails closed on non-const, mutated, aliased, cyclic, call-initialized, untyped-empty, or heterogeneous imported arrays", () => {
  for (const [label, files, pattern] of [
    [
      "mutable let export",
      {
        "/a.ts": `export let methods = ["get"];`,
        "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /non-constant/,
    ],
    [
      "mutated via push in defining file",
      {
        "/a.ts": `export const methods = ["get"]; methods.push("post");`,
        "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /may be mutated/,
    ],
    [
      "mutated via index assignment in defining file",
      {
        "/a.ts": `export const methods = ["get"]; methods[0] = "post";`,
        "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /may be mutated/,
    ],
    [
      "mutated via length assignment in defining file",
      {
        "/a.ts": `export const methods = ["get"]; methods.length = 0;`,
        "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /may be mutated/,
    ],
    [
      "nested array element mutated in defining file",
      {
        "/a.ts": `export const rows = [[0]]; rows[0].push(1);`,
        "/b.ts": `import { rows } from "./a.js"; export function f(): number { return rows.length; }`,
      },
      /may be mutated/,
    ],
    [
      "aliased to local in defining file",
      {
        "/a.ts": `export const methods = ["get"]; const ref = methods; ref.push("post");`,
        "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /may be mutated/,
    ],
    [
      "passed to helper in defining file",
      {
        "/a.ts": `function mutate(xs: string[]) { xs.push("post"); } export const methods = ["get"]; mutate(methods);`,
        "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /may be mutated/,
    ],
    [
      "call initializer",
      {
        "/a.ts": `function make(): string[] { return ["get"]; } export const methods = make();`,
        "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /Unsupported imported constant array initializer/,
    ],
    [
      "cyclic imported arrays",
      {
        "/a.ts": `import { b } from "./b.js"; export const a: string[] = [...b, "a"];`,
        "/b.ts": `import { a } from "./a.js"; export const b: string[] = [...a, "b"];`,
        "/c.ts": `import { a } from "./a.js"; const s = new Set([...a]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /Cyclic imported constant array/,
    ],
    [
      "untyped empty array",
      {
        "/a.ts": `export const empty = [];`,
        "/b.ts": `import { empty } from "./a.js"; const s = new Set([...empty, "put"]); export function f(x: string): boolean { return s.has(x); }`,
      },
      /explicit element type/,
    ],
    [
      "heterogeneous tuple as const",
      {
        "/a.ts": `export const pair = [1, "a"] as const;`,
        "/b.ts": `import { pair } from "./a.js"; export function f(): number { return pair.length; }`,
      },
      /homogeneous typed array/,
    ],
  ] as const) {
    assert.throws(() => compileMultiFile(files, Object.keys(files).at(-1)!), pattern, label);
  }

  // Mutating an imported constant array through a local alias in the importing file is flagged.
  const aliasedMut = compileMultiFile({
    "/a.ts": `export const methods = ["get", "post"];`,
    "/b.ts": `
import { methods } from "./a.js";
export function bad(): number {
  const copy = methods;
  copy.push("delete");
  return copy.length;
}
`,
  }, "/b.ts");
  assert.ok(checkModuleLiveAliases(aliasedMut).length > 0, "mutating imported const via local alias must be flagged");

  // validateDependency hook is invoked for imported constant files.
  const visited: string[] = [];
  compileMultiFile({
    "/a.ts": `export const methods = ["get", "post"];`,
    "/b.ts": `import { methods } from "./a.js"; const s = new Set([...methods, "put"]); export function f(x: string): boolean { return s.has(x); }`,
  }, "/b.ts", sf => { visited.push(sf.getBaseName()); });
  assert.deepEqual(visited, ["a.ts"]);
});
