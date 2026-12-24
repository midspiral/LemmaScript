import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { peepholeModule } from "../src/peephole.ts";
import { DEFAULT_OPTIONS, type LscOptions } from "../src/config.ts";

function source(text: string, fileName = "/empty_blocks.ts") {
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
  const file = project.createSourceFile(fileName, text);
  const diagnostics = project.getPreEmitDiagnostics();
  assert.equal(diagnostics.length, 0, project.formatDiagnosticsWithColorAndContext(diagnostics));
  return file;
}

function generate(
  text: string,
  backend: "dafny" | "lean" = "dafny",
  options: Partial<LscOptions> = {},
) {
  const raw = extractModule(source(text), { ...DEFAULT_OPTIONS, ...options });
  const mod = narrowModule(resolveModule(raw));
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  const output = peepholeModule({ ...defFile, decls: [...typesFile?.decls ?? [], ...defFile.decls] }, backend);
  resetLeanModule();
  return backend === "dafny" ? emitDafnyFile(output) : emitLeanFile(output);
}

function verifyDafny(dfy: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-empty-blocks-"));
  try {
    const file = join(dir, "empty_blocks.dfy");
    writeFileSync(file, dfy);
    const stdlib = dfy.includes("Std.") ? ["--standard-libraries"] : [];
    const result = spawnSync("dafny", ["verify", ...stdlib, "--verification-time-limit=15", file], {
      encoding: "utf8",
      timeout: 120_000,
    });
    assert.ifError(result.error);
    return { status: result.status, output: result.stdout + result.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

const FALSE_ASSERTS_SHARED = `
type Tag = "a" | "b";

export function emptyIf(c: boolean): number {
  let t = 0;
  if (c) {
    //@ assert t === 99
  }
  return t;
}

export function emptyElse(c: boolean): number {
  let t = 0;
  if (c) {
    t = 1;
  } else {
    //@ assert t === 99
  }
  return t;
}

export function emptyElseIf(a: boolean, b: boolean): number {
  let t = 0;
  if (a) {
    t = 1;
  } else if (b) {
    //@ assert t === 99
  }
  return t;
}

export function emptyWhile(c: boolean): number {
  let t = 0;
  while (c) {
    //@ assert t === 99
  }
  return t;
}

export function emptyFor(n: number): number {
  //@ requires n >= 0
  let t = 0;
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ assert t === 99
  }
  return t;
}

export function emptyForOf(xs: number[]): number {
  let t = 0;
  for (const x of xs) {
    //@ assert t === 99
  }
  return t;
}

export function emptyFn(x: number): void {
  //@ assert x === 99
}

export const emptyArrow = (x: number): void => {
  //@ assert x === 99
};

export function emptyBareBlock(): number {
  let t = 0;
  {
    //@ assert t === 99
  }
  return t;
}

export function emptySwitchTrailingCase(k: Tag): number {
  let t = 0;
  switch (k) {
    case "a":
      t = 1;
      break;
    case "b":
      //@ assert t === 99
  }
  return t;
}

export function emptySwitchFallthrough(k: Tag): number {
  let t = 0;
  switch (k) {
    case "a":
      //@ assert t === 99
    case "b":
      t = 1;
      break;
  }
  return t;
}

export function emptySwitchDefault(k: Tag): number {
  let t = 0;
  switch (k) {
    case "a":
      t = 1;
      break;
    default:
      //@ assert t === 99
  }
  return t;
}

export function sameLineOpenBrace(c: boolean): number {
  let t = 0;
  if (c) { //@ assert t === 99
  }
  return t;
}

export function sameLineSwitchCase(k: Tag): number {
  let t = 0;
  switch (k) {
    case "a":
      t = 1;
      break;
    case "b": //@ assert t === 99
  }
  return t;
}
`;

const FALSE_ASSERTS_DAFNY_ONLY = `
export function emptyForIn(m: Record<string, number>): number {
  let t = 0;
  for (const k in m) {
    //@ assert t === 99
  }
  return t;
}
`;

const FALSE_ASSERT_CLASS_METHOD = `
export class Holder {
  n: number = 0;
  emptyMethod(): void {
    //@ verify
    //@ assert this.n === 99
  }
}
`;

const ASSERT_FAIL_RE = /Error: assertion (?:might not hold|could not be proved)/g;

test("false //@ assert in every empty block kind fails Dafny verification", () => {
  const dfy = generate(FALSE_ASSERTS_SHARED + FALSE_ASSERTS_DAFNY_ONLY, "dafny");
  const assertCount = (dfy.match(/assert \(.* == 99\);/g) ?? []).length;
  assert.equal(assertCount, 15, dfy);

  const result = verifyDafny(dfy);
  assert.notEqual(result.status, 0, result.output);
  assert.equal((result.output.match(ASSERT_FAIL_RE) ?? []).length, 15, result.output);
  assert.doesNotMatch(result.output, /resolution\/type errors|unresolved identifier|timed out/);

  const classDfy = generate(FALSE_ASSERT_CLASS_METHOD, "dafny");
  assert.match(classDfy, /assert \(this\.n == 99\);/);
  const classResult = verifyDafny(classDfy);
  assert.notEqual(classResult.status, 0, classResult.output);
  assert.equal((classResult.output.match(ASSERT_FAIL_RE) ?? []).length, 1, classResult.output);
  assert.doesNotMatch(classResult.output, /resolution\/type errors|unresolved identifier|timed out/);
});

test("false //@ assert in every empty block kind is emitted by Lean backend", () => {
  const lean = generate(FALSE_ASSERTS_SHARED, "lean");
  const assertCount = (lean.match(/assertGadget \(.* = 99\)/g) ?? []).length;
  assert.equal(assertCount, 14, lean);
});

test("//@ assume in empty blocks takes effect in Dafny and is rejected (not dropped) in Lean", () => {
  const ts = `
export function assumeInIf(c: boolean): number {
  //@ ensures !c
  if (c) {
    //@ assume false
  }
  return 0;
}

export function assumeInElse(c: boolean): number {
  //@ ensures c
  if (c) {
    return 1;
  } else {
    //@ assume false
  }
  return 0;
}

export function assumeInFor(n: number): number {
  //@ requires n >= 0
  //@ ensures \\result === 0
  let t = 0;
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ assume i < n && t === 0
    //@ assert t === 0
  }
  return t;
}

export function assumeInForOf(xs: number[]): number {
  let t = 0;
  for (const x of xs) {
    //@ assume x > 0
    //@ assert x > 0
  }
  return t;
}

export function assumeInEmptyFn(x: number): void {
  //@ ensures x === 99
  //@ assume x === 99
}

export function assumeInWhile(c: boolean): number {
  while (c) {
    //@ assume false
  }
  return 0;
}
`;
  const dfy = generate(ts, "dafny");
  assert.equal((dfy.match(/assume \{:axiom\}/g) ?? []).length, 6, dfy);
  const result = verifyDafny(dfy);
  assert.equal(result.status, 0, result.output);

  // Lean does not support //@ assume and must throw rather than silently dropping it.
  for (const snippet of [
    `export function f(c: boolean): number { if (c) {\n  //@ assume false\n} return 0; }`,
    `export function f(x: number): void {\n  //@ assume x === 0\n}`,
    `export function f(n: number): number { for (let i = 0; i < n; i++) {\n  //@ assume i >= 0\n} return 0; }`,
  ]) {
    assert.throws(() => generate(snippet, "lean"), /\/\/@ assume: not supported in Lean backend/);
  }
});

test("//@ ghost updates and declarations in empty blocks affect subsequent assertions", () => {
  const validTs = `
export function ghostAssignInIf(c: boolean): number {
  //@ ghost let g = 0
  if (c) {
    //@ ghost g = 1
  }
  //@ assert c ? g === 1 : g === 0
  return 0;
}

export function ghostAssignInElse(c: boolean): number {
  //@ ghost let g = 0
  if (c) {
    //@ ghost g = 1
  } else {
    //@ ghost g = 2
  }
  //@ assert c ? g === 1 : g === 2
  return 0;
}

export function ghostAssignInFor(n: number): number {
  //@ requires n >= 0
  //@ ghost let count = 0
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ invariant count === i
    //@ ghost count = count + 1
  }
  //@ assert count === n
  return n;
}

export function ghostAssignInForOf(xs: number[]): number {
  //@ ghost let count = 0
  for (const x of xs) {
    //@ invariant count === _x_idx
    //@ ghost count = count + 1
  }
  //@ assert count === xs.length
  return xs.length;
}

export function ghostLetInEmptyBlocks(c: boolean): number {
  let g = 0;
  if (c) {
    //@ ghost let g = 1
    //@ assert g === 1
  }
  {
    //@ ghost let h = 2
    //@ assert h === 2
  }
  {
    //@ ghost let h = 3
    //@ assert h === 3
  }
  //@ assert g === 0
  return g;
}

export function ghostInEmptyFn(x: number): void {
  //@ requires x > 0
  //@ ghost let y = x + 1
  //@ assert y > 1
}
`;
  const dfy = generate(validTs, "dafny");
  const ok = verifyDafny(dfy);
  assert.equal(ok.status, 0, ok.output);

  const lean = generate(validTs, "lean");
  assert.match(lean, /if c then\n\s+g := 1/);
  assert.match(lean, /count := count \+ 1/);
  assert.match(lean, /let mut y : Int := x \+ 1/);

  // Soundness check: stale ghost value assertions MUST fail verification when
  // the empty-block ghost update runs.
  const staleGhostTs = `
export function staleAfterIf(c: boolean): number {
  //@ ghost let g = 0
  if (c) {
    //@ ghost g = 1
  }
  //@ assert g === 0
  return 0;
}

export function staleAfterElse(c: boolean): number {
  //@ ghost let g = 0
  if (c) {
    return 1;
  } else {
    //@ ghost g = 2
  }
  //@ assert g === 0
  return 0;
}

export function staleAfterFor(n: number): number {
  //@ requires n > 0
  //@ ghost let count = 0
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ invariant count === i
    //@ ghost count = count + 1
  }
  //@ assert count === 0
  return n;
}

export function staleAfterForOf(xs: number[]): number {
  //@ requires xs.length > 0
  //@ ghost let count = 0
  for (const x of xs) {
    //@ invariant count === _x_idx
    //@ ghost count = count + 1
  }
  //@ assert count === 0
  return xs.length;
}
`;
  const staleDfy = generate(staleGhostTs, "dafny");
  const fail = verifyDafny(staleDfy);
  assert.notEqual(fail.status, 0, fail.output);
  assert.equal((fail.output.match(ASSERT_FAIL_RE) ?? []).length, 4, fail.output);
  assert.doesNotMatch(fail.output, /resolution\/type errors|unresolved identifier|timed out/);
});

test("empty-block directives resolve shadowed lexical bindings accurately", () => {
  const validTs = `
export function shadowedScopes(x: number, xs: number[], c: boolean): number {
  let i = 100;
  for (let i = 0; i < xs.length; i++) {
    //@ invariant 0 <= i && i <= xs.length
    //@ assert i < xs.length
  }
  for (const x of xs) {
    //@ assert x === xs[_x_idx]
  }
  {
    const x = 5;
    if (c) {
      //@ assert x === 5
    }
  }
  return i + x;
}
`;
  const ok = verifyDafny(generate(validTs, "dafny"));
  assert.equal(ok.status, 0, ok.output);

  const wrongTs = `
export function wrongShadowed(x: number, c: boolean): number {
  //@ requires x === 0
  {
    const x = 5;
    if (c) {
      //@ assert x === 0
    }
  }
  return x;
}
`;
  const fail = verifyDafny(generate(wrongTs, "dafny"));
  assert.notEqual(fail.status, 0, fail.output);
  assert.equal((fail.output.match(ASSERT_FAIL_RE) ?? []).length, 1, fail.output);
  assert.doesNotMatch(fail.output, /resolution\/type errors|unresolved identifier|timed out/);
});

test("comments outside an empty block do not leak inside, and unread annotations still fail", () => {
  const outsideTs = `
export function outsideComment(c: boolean): number {
  let t = 0;
  if (c) {
  } // regular trailing comment
  //@ assert t === 0
  return t;
}
`;
  const raw = extractModule(source(outsideTs));
  const ifStmt = raw.functions[0].body[1];
  assert.equal(ifStmt.kind, "if");
  assert.equal(ifStmt.then.length, 0);
  assert.equal(raw.functions[0].body[2].kind, "assert");

  // Local arrow lambda with an empty block body retains its directive in Raw IR.
  const lambdaTs = `
export function withLambda(): number {
  const f = (x: number): void => {
    //@ assert x === 99
  };
  return 0;
}
`;
  const lambdaRaw = extractModule(source(lambdaTs));
  const lambdaLet = lambdaRaw.functions[0].body[0];
  assert.equal(lambdaLet.kind, "let");
  assert.equal(lambdaLet.init.kind, "lambda");
  assert.ok(Array.isArray(lambdaLet.init.body));
  assert.equal(lambdaLet.init.body.length, 1);
  assert.equal(lambdaLet.init.body[0].kind, "assert");

  const unreadLoopRequires = `
export function badLoop(n: number): number {
  for (let i = 0; i < n; i++) {
    //@ requires false
  }
  return 0;
}
`;
  assert.throws(
    () => extractModule(source(unreadLoopRequires, "f.ts"), { ...DEFAULT_OPTIONS, "unread-annotations": "error" }),
    /f\.ts:4: lsc does not read this annotation/,
  );
});

test("narrowing applies inside empty blocks containing directives", () => {
  const narrowedOk = `
type Shape = { kind: "a"; n: number } | { kind: "b"; s: string };

export function narrowedOptional(x: number | undefined): number {
  //@ ghost let seen: int = 0
  if (x !== undefined) {
    //@ ghost seen = x
    //@ assert seen === x
  }
  return 0;
}

export function narrowedUnion(s: Shape): number {
  if (s.kind === "a") {
    //@ assert s.n === s.n
  }
  return 0;
}
`;
  const ok = verifyDafny(generate(narrowedOk, "dafny"));
  assert.equal(ok.status, 0, ok.output);
  const leanOk = generate(narrowedOk, "lean");
  assert.match(leanOk, /assertGadget/);

  const narrowedFail = `
type Shape = { kind: "a"; n: number } | { kind: "b"; s: string };

export function narrowedOptionalFail(x: number | undefined): number {
  if (x !== undefined) {
    //@ assert x === 99
  }
  return 0;
}

export function narrowedUnionFail(s: Shape): number {
  if (s.kind === "a") {
    //@ assert s.n === 99
  }
  return 0;
}
`;
  const fail = verifyDafny(generate(narrowedFail, "dafny"));
  assert.notEqual(fail.status, 0, fail.output);
  assert.equal((fail.output.match(ASSERT_FAIL_RE) ?? []).length, 2, fail.output);
  assert.doesNotMatch(fail.output, /resolution\/type errors|unresolved identifier|timed out/);
});
