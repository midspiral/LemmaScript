import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract";
import { resolveModule } from "../src/resolve";
import { narrowModule } from "../src/narrow";
import { transformModule, transformModuleDafny } from "../src/transform";
import { emitDafnyFile } from "../src/dafny-emit";
import { emitLeanFile } from "../src/lean-emit";

function makeProject(files: Record<string, string>) {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  for (const [name, content] of Object.entries(files)) {
    project.createSourceFile(name, content);
  }
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "test input must be valid TypeScript");
  return project;
}

function emitDafny(files: Record<string, string>, entry = "main.ts"): string {
  const project = makeProject(files);
  const file = project.getSourceFileOrThrow(entry);
  const raw = extractModule(file, { backend: "dafny" });
  const typed = narrowModule(resolveModule(raw));
  const { typesFile, defFile } = transformModuleDafny(typed);
  return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, entry);
}

function emitLean(files: Record<string, string>, entry = "main.ts"): { types: string; def: string } {
  const project = makeProject(files);
  const file = project.getSourceFileOrThrow(entry);
  const raw = extractModule(file, { backend: "lean" });
  const typed = narrowModule(resolveModule(raw));
  const { typesFile, defFile } = transformModule(typed);
  const types = typesFile ? emitLeanFile(typesFile, entry) : "";
  const def = emitLeanFile(defFile, entry);
  return { types, def };
}

test("cross-file interface function field on parameter stays receiver-dependent (no global axiom)", () => {
  const dfy = emitDafny({
    "remote.ts": `
export interface RemoteConfig {
  strict: boolean;
  fsDenyGlob: (path: string) => boolean;
}
export interface RemoteEnv {
  config: RemoteConfig;
}
`,
    "main.ts": `
import type { RemoteEnv } from "./remote";

export function f1(env: RemoteEnv, p: string): boolean {
  return env.config.fsDenyGlob(p);
}

export function f2(e: RemoteEnv, p: string): boolean {
  return e.config.fsDenyGlob(p);
}
`,
  });
  assert.doesNotMatch(dfy, /function \{:axiom\} env_config_fsDenyGlob/);
  assert.doesNotMatch(dfy, /function \{:axiom\} e_config_fsDenyGlob/);
  assert.match(dfy, /\(env\.config\.fsDenyGlob\)\(p\)/);
  assert.match(dfy, /\(e\.config\.fsDenyGlob\)\(p\)/);
});

test("shadowed root parameter does not bind to //@ extern path.posix.join or path.join", () => {
  const dfy = emitDafny({
    "main.ts": `
//@ skip
const path = {
  join(a: string, b: string): string { return a + b; },
  posix: {
    join(a: string, b: string): string { return a + "/" + b; },
  },
};

//@ extern path.join
//@ ensures \\result.startsWith(a)
function pathJoin(a: string, b: string): string {
  return path.join(a, b);
}

//@ extern path.posix.join
//@ ensures \\result.startsWith(a)
function pathPosixJoin(a: string, b: string): string {
  return path.posix.join(a, b);
}

interface FakePosix {
  join: (a: string, b: string) => string;
}

interface FakePath {
  join: (a: string, b: string) => string;
  posix: FakePosix;
}

export function realCall(a: string, b: string): string {
  return path.posix.join(a, b);
}

export function shadowedChain(path: FakePath, a: string, b: string): string {
  return path.posix.join(a, b);
}

export function shadowedSingle(path: FakePath, a: string, b: string): string {
  return path.join(a, b);
}
`,
  });
  assert.match(dfy, /function realCall[\s\S]*?path_posix_join\(a, b\)/);
  assert.match(dfy, /function shadowedChain[\s\S]*?\(path\.posix\.join\)\(a, b\)/);
  assert.match(dfy, /function shadowedSingle[\s\S]*?\(path\.join\)\(a, b\)/);
});

test("class and aliased interface method calls are not lowered as fnField", () => {
  assert.throws(
    () => emitDafny({
      "main.ts": `
class Counter {
  n: number = 0;
  inc(k: number): number {
    return this.n + k;
  }
}

export function bump(c: Counter): number {
  return c.inc(1);
}
`,
    }),
    /Unsupported Dafny method call: \.inc\(\)/,
  );
  assert.throws(
    () => emitDafny({
      "main.ts": `
interface HasMethod {
  inc(k: number): number;
}
type HasMethodAlias = HasMethod;

export function bump(c: HasMethodAlias): number {
  return c.inc(1);
}
`,
    }),
    /Unsupported Dafny method call: \.inc\(\)/,
  );
});

test("Lean drops Repr and DecidableEq for structures with direct or transitive function fields and parenthesizes fnField args", () => {
  const { types, def } = emitLean({
    "main.ts": `
interface Inner {
  get: () => number;
  add: (x: number, y: number) => number;
}

interface Outer {
  inner: Inner;
}

export function useOuter(o: Outer, a: number, b: number): number {
  return o.inner.get() + o.inner.add(a + 1, b);
}
`,
  });
  const combined = `${types}\n${def}`;
  assert.match(types, /structure Inner where[\s\S]*?deriving Inhabited\b/);
  assert.doesNotMatch(types, /Repr|DecidableEq/);
  assert.match(types, /structure Outer where[\s\S]*?deriving Inhabited\b/);
  assert.match(combined, /\(o\.inner\.get \(\)\)/);
  assert.match(combined, /\(o\.inner\.add \(a \+ 1\) b\)/);
});

test("optional chaining on cross-file namespace does not create a static extern", () => {
  const project = makeProject({
    "ns.ts": `
export const ns = {
  sub: {
    fn(x: number): number { return x + 1; },
  },
};
`,
    "main.ts": `
import { ns } from "./ns";

export function maybe(x: number): number | undefined {
  return ns?.sub.fn(x);
}
`,
  });
  const raw = extractModule(project.getSourceFileOrThrow("main.ts"), { backend: "dafny" });
  assert.equal(raw.externs.length, 0);
});
