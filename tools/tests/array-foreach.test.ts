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
  const file = project.createSourceFile("foreach_test.ts", code);
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "test input must be valid TypeScript");
  const raw = extractModule(file, { backend });
  const typed = assertNoLiveAliasMutations(narrowModule(resolveModule(raw)));
  if (backend === "dafny") {
    const { typesFile, defFile } = transformModuleDafny(typed);
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "foreach_test.ts");
  }
  const { defFile } = transformModule(typed);
  return emitLeanFile(defFile, "foreach_test.ts");
}

test("index parameter shadows an outer optional variable safely across passes (Dafny & Lean)", () => {
  const src = `
export function shadowOuterIdx(xs: number[], idx: number | undefined): number {
  let sum = 0;
  xs.forEach((x, idx) => {
    //@ invariant sum >= 0
    sum = sum + idx + (x > 0 ? 1 : 0);
  });
  return idx !== undefined ? sum + idx : sum;
}
`;
  const dfy = compile(src, "dafny");
  assert.match(dfy, /var idx_\d+ := i_x_idx;/);
  const lean = compile(src, "lean");
  assert.match(lean, /let idx_\d+ : Nat := _x_idx/);
});

test("resolve lowers indexParam to a regular let statement in TStmt.forof body", () => {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
  });
  const file = project.createSourceFile("raw_shadow.ts", `
export function f(xs: number[], idx: number | undefined): number {
  let sum = 0;
  xs.forEach((x, i) => {
    sum = sum + i + x;
  });
  return idx !== undefined ? sum + idx : sum;
}
`);
  const raw = extractModule(file, { backend: "dafny" });
  // Simulate an un-renamed colliding indexParam ("idx") directly on RawForOf.
  const loop = raw.functions[0]!.body.find(s => s.kind === "forof");
  assert.ok(loop && loop.kind === "forof");
  loop.indexParam = "idx";
  loop.body = [{ kind: "assign", target: "sum", value: { kind: "binop", op: "+", left: { kind: "var", name: "sum" }, right: { kind: "var", name: "idx" } }, line: 5 }];
  const typed = assertNoLiveAliasMutations(narrowModule(resolveModule(raw)));
  const resolvedLoop = typed.functions[0]!.body.find(s => s.kind === "forof");
  assert.ok(resolvedLoop && resolvedLoop.kind === "forof");
  assert.equal("indexParam" in resolvedLoop, false);
  assert.equal(resolvedLoop.body[0]?.kind, "let");
  if (resolvedLoop.body[0]?.kind === "let") {
    assert.equal(resolvedLoop.body[0].name, "idx");
    assert.deepEqual(resolvedLoop.body[0].ty, { kind: "nat" });
  }
});

test("specs can reference the callback index parameter name directly (Dafny & Lean)", () => {
  const src = `
export function countIdx(xs: number[]): number {
  //@ ensures \\result === xs.length
  let n = 0;
  xs.forEach((x, idx) => {
    //@ invariant n === idx
    n = n + 1;
  });
  return n;
}
`;
  const dfy = compile(src, "dafny");
  assert.match(dfy, /invariant \(n == i_x_idx\)/);
  const lean = compile(src, "lean");
  assert.match(lean, /invariant/);
});

test("nested expression-bodied forEach desugars recursively", () => {
  const src = `
export function nested(xs: number[], ys: number[]): number[] {
  const out: number[] = [];
  xs.forEach((x) => ys.forEach((y) => out.push(x + y)));
  return out;
}
`;
  const dfy = compile(src, "dafny");
  assert.match(dfy, /while i_x_idx < \|xs\|/);
  assert.match(dfy, /while i_y_idx < \|ys\|/);
});

test("Set.forEach lowers on both Dafny and Lean", () => {
  const src = `
export function countSet(s: Set<number>): number {
  let n = 0;
  s.forEach((x) => {
    //@ invariant n === _x_idx
    n = n + 1;
  });
  return n;
}
`;
  const dfy = compile(src, "dafny");
  assert.match(dfy, /SetToSeq\(s\)/);
  const lean = compile(src, "lean");
  assert.match(lean, /s\.toArray/);
});

test("rejects async, generator, and this/arguments function callbacks", () => {
  assert.throws(
    () => compile(`
export function f(xs: number[]): number[] {
  const out: number[] = [];
  xs.forEach(async (x) => { out.push(x); });
  return out;
}
`),
    /`async` callbacks are not supported/,
  );

  assert.throws(
    () => compile(`
export function f(xs: number[]): number[] {
  const out: number[] = [];
  xs.forEach(function* (x) { out.push(x); });
  return out;
}
`),
    /generator callbacks are not supported/,
  );

  assert.throws(
    () => compile(`
export class Box {
  items: number[] = [];
  //@ verify
  addAll(xs: number[]): void {
    xs.forEach(function (this: Box, x: number) { this.items.push(x); });
  }
}
`),
    /referencing `this` or `arguments` are not supported/,
  );

  assert.throws(
    () => compile(`
export function f(xs: number[]): number {
  let n = 0;
  xs.forEach(function (x) { n = n + arguments.length + x; });
  return n;
}
`),
    /referencing `this` or `arguments` are not supported/,
  );
});

test("rejects disallowed returns, thisArg, Map.forEach, and mutating iterated Set", () => {
  assert.throws(
    () => compile(`
export function f(xs: number[]): number {
  let n = 0;
  xs.forEach((x) => {
    n = n + 1;
    return x;
  });
  return n;
}
`),
    /value-returning `return`/,
  );

  assert.throws(
    () => compile(`
export function f(xs: number[], ys: number[]): number {
  let n = 0;
  xs.forEach((x) => {
    for (const y of ys) {
      if (y === x) return;
    }
    n = n + 1;
  });
  return n;
}
`),
    /`return` inside a nested loop/,
  );

  assert.throws(
    () => compile(`
export function f(xs: number[]): number[] {
  const out: number[] = [];
  xs.forEach((x) => { out.push(x); }, out);
  return out;
}
`),
    /`thisArg` argument is not supported/,
  );

  assert.throws(
    () => compile(`
export function f(m: Map<string, number>): number {
  let n = 0;
  m.forEach((v) => { n = n + v; });
  return n;
}
`),
    /Unsupported/,
  );

  assert.throws(
    () => compile(`
export function f(s: Set<number>): void {
  s.forEach((x) => {
    if (x > 0) s.add(x + 1);
  });
}
`),
    /mutating the iterated Set/,
  );
});
