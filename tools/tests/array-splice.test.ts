import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract";
import { resolveModule } from "../src/resolve";
import { narrowModule } from "../src/narrow";
import { assertNoLiveAliasMutations } from "../src/alias-check-pass";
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
  const file = project.createSourceFile("splice_test.ts", code);
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "test input must be valid TypeScript");
  const raw = extractModule(file, { backend });
  const typed = assertNoLiveAliasMutations(narrowModule(resolveModule(raw)));
  if (backend === "dafny") {
    const { typesFile, defFile } = transformModuleDafny(typed);
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "splice_test.ts");
  }
  const { defFile } = transformModule(typed);
  return emitLeanFile(defFile, "splice_test.ts");
}

test("non-Place receivers report the actual method name for pop, shift, and splice", () => {
  for (const [method, call] of [
    ["pop", "mk().pop()"],
    ["shift", "mk().shift()"],
    ["splice", "mk().splice(0, 1)"],
  ] as const) {
    assert.throws(
      () => compile(`
function mk(): number[] { return [1, 2]; }
export function f(): void {
  ${call};
}
`),
      new RegExp(`Cannot mutate \`mk\\(\\.\\.\\.\\)\\.${method}\\(\\.\\.\\.\\)\` in place: receiver must be a variable or field path`),
    );
  }
});

test("alias check allows early return splice inside a loop even when alias is used after the loop", () => {
  const dfy = compile(`
export function takeFirstPositive(xs: number[]): number[] {
  const a = xs;
  let i = 0;
  while (i < a.length) {
    //@ invariant 0 <= i && i <= a.length
    if (a[i]! > 0) {
      return a.splice(i, 1);
    }
    i = i + 1;
  }
  return xs;
}
`);
  assert.match(dfy, /SeqSpliceRemoved\(a, i, 1\)/);
  assert.match(dfy, /a := SeqSplice\(a, i, 1, \[\]\)/);
});

test("alias check still rejects in-loop splice without return when alias is used after the loop", () => {
  assert.throws(
    () => compile(`
export function mutateLiveAliasInLoop(xs: number[]): number {
  const a = xs;
  let i = 0;
  while (i < a.length) {
    if (a[i]! > 0) {
      a.splice(i, 1);
      break;
    }
    i = i + 1;
  }
  return xs.length;
}
`),
    /Live-alias mutation/,
  );
});

test("rejects nested expression position and Lean backend for splice", () => {
  assert.throws(
    () => compile(`
export function f(xs: number[]): number {
  const c = xs.slice();
  return c.splice(0, 1).length;
}
`),
    /Array\.splice\(\) is only supported as a statement or direct let\/assignment\/return/,
  );

  assert.throws(
    () => compile(`
export function f(xs: number[]): number[] {
  const c = xs.slice();
  c.splice(0, 1);
  return c;
}
`, "lean"),
    /Unsupported Lean method call: \.splice\(\) on array/,
  );
});
