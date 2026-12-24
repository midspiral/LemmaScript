import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Project, ScriptTarget, ModuleKind, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { peepholeModule } from "../src/peephole.ts";
import { DEFAULT_OPTIONS, type LscOptions } from "../src/config.ts";

const ASSERT_FAIL_RE = /Error: assertion (?:might not hold|could not be proved)/g;

function source(text: string, fileName = "/empty_blocks.ts", deps: Record<string, string> = {}) {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true, target: ScriptTarget.ESNext,
      module: ModuleKind.NodeNext, moduleResolution: ModuleResolutionKind.NodeNext,
      lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
    },
  });
  for (const [name, content] of Object.entries(deps)) project.createSourceFile(`/${name}`, content);
  const file = project.createSourceFile(fileName, text);
  const diags = project.getPreEmitDiagnostics();
  assert.equal(diags.length, 0, project.formatDiagnosticsWithColorAndContext(diags));
  return file;
}

function generate(
  text: string,
  backend: "dafny" | "lean" = "dafny",
  options: Partial<LscOptions> = {},
  deps: Record<string, string> = {},
) {
  const mod = narrowModule(resolveModule(extractModule(source(text, "/empty_blocks.ts", deps), { ...DEFAULT_OPTIONS, "unread-annotations": "error", ...options })));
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

const FALSE_ASSERTS = `
type Tag = "a" | "b";
export function emptyIf(c: boolean): number { let t = 0; if (c) {\n  //@ assert t === 99\n} return t; }
export function emptyElse(c: boolean): number { let t = 0; if (c) { t = 1; } else {\n  //@ assert t === 99\n} return t; }
export function emptyElseIf(a: boolean, b: boolean): number { let t = 0; if (a) { t = 1; } else if (b) {\n  //@ assert t === 99\n} return t; }
export function emptyWhile(c: boolean): number { let t = 0; while (c) {\n  //@ assert t === 99\n} return t; }
export function emptyFor(n: number): number {
  //@ requires n >= 0
  let t = 0;
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ assert t === 99
  }
  return t;
}
export function emptyForOf(xs: number[]): number { let t = 0; for (const x of xs) {\n  //@ assert t === 99\n} return t; }
export function emptyFn(x: number): void {\n  //@ assert x === 99\n}
export const emptyArrow = (x: number): void => {\n  //@ assert x === 99\n};
export function emptyBareBlock(): number { let t = 0; {\n  //@ assert t === 99\n} return t; }
export function emptySwitchCase(k: Tag): number { let t = 0; switch (k) { case "a": t = 1; break; case "b":\n  //@ assert t === 99\n} return t; }
export function emptySwitchFallthrough(k: Tag): number { let t = 0; switch (k) { case "a":\n  //@ assert t === 99\ncase "b": t = 1; break; } return t; }
export function emptySwitchDefault(k: Tag): number { let t = 0; switch (k) { case "a": t = 1; break; default:\n  //@ assert t === 99\n} return t; }
export function sameLineOpenBrace(c: boolean): number { let t = 0; if (c) { //@ assert t === 99\n} return t; }
export function sameLineCase(k: Tag): number { let t = 0; switch (k) { case "a": t = 1; break; case "b": //@ assert t === 99\n} return t; }
`;

const FALSE_ASSERT_FOR_IN = `
export function emptyForIn(m: Record<string, number>): number { let t = 0; for (const k in m) {\n  //@ assert t === 99\n} return t; }
`;

const FALSE_ASSERT_CLASS_METHOD = `
export class Holder { n: number = 0; emptyMethod(): void {\n  //@ verify\n  //@ assert this.n === 99\n} }
`;

test("false //@ assert in every empty block kind fails Dafny verification and emits in Lean", () => {
  const dfy = generate(FALSE_ASSERTS + FALSE_ASSERT_FOR_IN, "dafny");
  assert.equal((dfy.match(/assert \(.* == 99\);/g) ?? []).length, 15, dfy);
  const res = verifyDafny(dfy);
  assert.notEqual(res.status, 0, res.output);
  assert.equal((res.output.match(ASSERT_FAIL_RE) ?? []).length, 15, res.output);
  assert.doesNotMatch(res.output, /resolution\/type errors|unresolved identifier|timed out/);

  const classRes = verifyDafny(generate(FALSE_ASSERT_CLASS_METHOD, "dafny"));
  assert.notEqual(classRes.status, 0, classRes.output);
  assert.equal((classRes.output.match(ASSERT_FAIL_RE) ?? []).length, 1, classRes.output);

  const lean = generate(FALSE_ASSERTS, "lean");
  assert.equal((lean.match(/assertGadget \(.* = 99\)/g) ?? []).length, 14, lean);
});

test("//@ assume in empty blocks takes effect in Dafny and is rejected in Lean", () => {
  const ts = `
export function assumeIf(c: boolean): number {
  //@ ensures !c
  if (c) {
    //@ assume false
  }
  return 0;
}
export function assumeElse(c: boolean): number {
  //@ ensures c
  if (c) { return 1; } else {
    //@ assume false
  }
  return 0;
}
export function assumeFor(n: number): number {
  //@ requires n >= 0
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ assume i < n
    //@ assert i < n
  }
  return 0;
}
export function assumeForOf(xs: number[]): number {
  for (const x of xs) {
    //@ assume x > 0
    //@ assert x > 0
  }
  return 0;
}
export function assumeWhile(c: boolean): number { while (c) {\n  //@ assume false\n} return 0; }
export function assumeFn(x: number): void {
  //@ ensures x === 99
  //@ assume x === 99
}
`;
  const dfy = generate(ts, "dafny");
  assert.equal((dfy.match(/assume \{:axiom\}/g) ?? []).length, 6, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);

  for (const snippet of [
    `export function f(c: boolean): number { if (c) {\n  //@ assume false\n} return 0; }`,
    `export function f(x: number): void {\n  //@ assume x === 0\n}`,
  ]) {
    assert.throws(() => generate(snippet, "lean"), /\/\/@ assume: not supported in Lean backend/);
  }
});

test("//@ ghost updates and declarations in empty blocks affect subsequent assertions", () => {
  const valid = `
export function ghostIfElse(c: boolean): number {
  //@ ghost let g = 0
  if (c) {
    //@ ghost g = 1
  } else {
    //@ ghost g = 2
  }
  //@ assert c ? g === 1 : g === 2
  return 0;
}
export function ghostFor(n: number): number {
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
export function ghostForOf(xs: number[]): number {
  //@ ghost let count = 0
  for (const x of xs) {
    //@ invariant count === _x_idx
    //@ ghost count = count + 1
  }
  //@ assert count === xs.length
  return xs.length;
}
export function ghostFn(x: number): void {
  //@ requires x > 0
  //@ ghost let y = x + 1
  //@ assert y > 1
}
`;
  const ok = verifyDafny(generate(valid, "dafny"));
  assert.equal(ok.status, 0, ok.output);
  const lean = generate(valid, "lean");
  assert.match(lean, /g := 1/);
  assert.match(lean, /count := count \+ 1/);
  assert.match(lean, /let mut y : Int := x \+ 1/);

  const stale = `
export function staleIf(c: boolean): number {
  //@ ghost let g = 0
  if (c) {\n    //@ ghost g = 1\n  }
  //@ assert g === 0
  return 0;
}
export function staleFor(n: number): number {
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
export function staleForOf(xs: number[]): number {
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
  const fail = verifyDafny(generate(stale, "dafny"));
  assert.notEqual(fail.status, 0, fail.output);
  assert.equal((fail.output.match(ASSERT_FAIL_RE) ?? []).length, 3, fail.output);
  assert.doesNotMatch(fail.output, /resolution\/type errors|unresolved identifier|timed out/);
});

test("empty-block directives respect lexical shadowing, narrowing, and block boundaries", () => {
  const valid = `
export function shadowedAndNarrowed(x: number | undefined, xs: number[], c: boolean): number {
  let i = 100;
  for (let i = 0; i < xs.length; i++) {
    //@ invariant 0 <= i && i <= xs.length
    //@ assert i < xs.length
  }
  for (const x of xs) {
    //@ assert x === xs[_x_idx]
  }
  //@ ghost let seen: int = 0
  if (x !== undefined) {
    //@ ghost seen = x
    //@ assert seen === x
  }
  {
    const i = 5;
    if (c) {
      //@ assert i === 5
    }
  }
  return i;
}
`;
  assert.equal(verifyDafny(generate(valid, "dafny")).status, 0);

  const wrong = `
export function wrongShadow(x: number, c: boolean): number {
  //@ requires x === 0
  { const x = 5; if (c) {\n    //@ assert x === 0\n  } }
  return x;
}
export function wrongNarrowed(x: number | undefined): number {
  if (x !== undefined) {\n    //@ assert x === 99\n  }
  return 0;
}
`;
  const fail = verifyDafny(generate(wrong, "dafny"));
  assert.notEqual(fail.status, 0, fail.output);
  assert.equal((fail.output.match(ASSERT_FAIL_RE) ?? []).length, 2, fail.output);

  // Outside comment does not leak into empty block; local arrow block retains directive;
  // unread annotations inside empty blocks still error.
  const raw = extractModule(source(`
export function boundaries(c: boolean): number {
  let t = 0;
  if (c) {}
  //@ assert t === 0
  const f = (x: number): void => {\n    //@ assert x === 99\n  };
  return t;
}
`));
  const ifStmt = raw.functions[0].body[1];
  assert.equal(ifStmt.kind, "if");
  assert.equal(ifStmt.then.length, 0);
  assert.equal(raw.functions[0].body[2].kind, "assert");
  const lam = raw.functions[0].body[3];
  assert.ok(lam.kind === "let" && lam.init.kind === "lambda" && Array.isArray(lam.init.body) && lam.init.body[0]?.kind === "assert");

  assert.throws(
    () => extractModule(source(`export function f(n: number): number { for (let i = 0; i < n; i++) {\n  //@ requires false\n} return 0; }`, "f.ts"), { ...DEFAULT_OPTIONS, "unread-annotations": "error" }),
    /f\.ts:2: lsc does not read this annotation/,
  );
});

test("PR #568 regressions: same-line ghost decl, runtime ghost assign, bare-block module shadow, and /**/ leakage", () => {
  // 1. Same-line opening-token ghost declaration shadows runtime x; false postcondition must fail.
  const sameLineGhost = `
export function example(c: boolean): number {
  //@ requires c
  //@ ensures \\result === 1
  let x = 0;
  if (c) { //@ ghost let x = 0
    //@ ghost x = 1
  }
  return x;
}
`;
  const sameLineDfy = generate(sameLineGhost, "dafny");
  assert.match(sameLineDfy, /ghost var x_2: nat := 0;\s+x_2 := 1;/);
  const sameLineRes = verifyDafny(sameLineDfy);
  assert.notEqual(sameLineRes.status, 0, sameLineRes.output);
  assert.match(sameLineRes.output, /postcondition/);

  // 2. //@ ghost assignment to a runtime variable, parameter, module const, shadowed ghost, or out-of-scope ghost is rejected.
  for (const bad of [
    `export function f(c: boolean): number { let x = 0; if (c) {\n  //@ ghost x = 1\n} return x; }`,
    `export function f(x: number, c: boolean): number { if (c) {\n  //@ ghost x = 1\n} return x; }`,
    `const x = 0; export function f(c: boolean): number { if (c) {\n  //@ ghost x = 1\n} return 0; }`,
    `export function f(c: boolean): number {\n  //@ ghost let x = 0\n  if (c) { let x = 0;\n    //@ ghost x = 1\n  } return 0; }`,
    `export function f(c: boolean): number { if (c) {\n  //@ ghost let x = 0\n}\n  //@ ghost x = 1\n  return 0; }`,
  ]) {
    assert.throws(() => extractModule(source(bad)), /not a visible ghost variable/);
  }

  // 3. Bare-block ghost freshened against visible module constants referenced only in specs.
  const bareBlockOk = `
const x = 0;
const x_2 = 2;
export function f(): number {
  {
    //@ ghost let x = 1
    //@ assert x === 1
  }
  //@ assert x === 0
  //@ assert x_2 === 2
  return 0;
}
`;
  const bareOk = verifyDafny(generate(bareBlockOk, "dafny"));
  assert.equal(bareOk.status, 0, bareOk.output);

  const bareBlockFalse = `
const x = 0;
export function f(): number {
  {
    //@ ghost let x = 1
    //@ assert x === 1
  }
  //@ assert x === 1
  return 0;
}
`;
  const bareFail = verifyDafny(generate(bareBlockFalse, "dafny"));
  assert.notEqual(bareFail.status, 0, bareFail.output);
  assert.equal((bareFail.output.match(ASSERT_FAIL_RE) ?? []).length, 1, bareFail.output);

  // 4. Empty /**/ comment does not leak the following branch's or switch clause's directives.
  const noLeak = `
type Tag = "a" | "b";
export function noBranchLeak(c: boolean): number {
  //@ ghost let g = 0
  if (c) {
    /**/
  } else {
    //@ ghost g = 1
  }
  //@ assert c ==> g === 0
  //@ assert !c ==> g === 1
  return 0;
}
export function noNonEmptyLeak(c: boolean): number {
  //@ ghost let g = 0
  let a = 0;
  if (c) {
    a = 1;
    /**/
  } else {
    //@ ghost g = 1
  }
  //@ assert c ==> g === 0
  return a;
}
export function noSwitchLeak(k: Tag): number {
  //@ ghost let g = 0
  switch (k) {
    case "a":
      /**/
      break;
    case "b":
      //@ ghost g = 1
      break;
  }
  //@ assert k === "a" ==> g === 0
  return 0;
}
`;
  const noLeakRes = verifyDafny(generate(noLeak, "dafny"));
  assert.equal(noLeakRes.status, 0, noLeakRes.output);
});

test("PR #568 regressions: proof-only branches preserve narrowing and exhaustive switches omit redundant default", () => {
  const valid = `
type Tag = "a" | "b";
type Shape = { kind: "a"; n: number } | { kind: "b"; m: number };

export function narrowElseAssert(xs: number[] | undefined): number {
  if (xs === undefined) {
    return 0;
  } else {
    //@ assert xs !== undefined
  }
  return xs.length;
}

export function narrowThenAssert(xs: number[] | undefined): number {
  if (xs !== undefined) {
    //@ assert xs.length >= 0
  } else {
    return 0;
  }
  return xs.length;
}

export function narrowOrChain(xs: number[] | undefined, ys: number[] | undefined): number {
  if (xs === undefined || ys === undefined) {
    return 0;
  } else {
    //@ assert xs.length >= 0
  }
  return xs.length + ys.length;
}

export function narrowDiscriminant(s: Shape): number {
  if (s.kind !== "a") {
    return 0;
  } else {
    //@ assert s.n === s.n
  }
  return s.n;
}

export function narrowDefiniteAssign(xs: number[] | undefined): number {
  if (xs === undefined) {
    xs = [1];
  } else {
    //@ assert xs !== undefined
  }
  return xs.length;
}

export function exhaustiveTagDefault(k: Tag): number {
  let t = 0;
  switch (k) {
    case "a": t = 1; break;
    case "b": t = 2; break;
    default:
      //@ assert false
  }
  return t;
}

export function exhaustiveUnionDefault(s: Shape): number {
  let t = 0;
  switch (s.kind) {
    case "a": t = s.n; break;
    case "b": t = s.m; break;
    default:
      //@ assert false
  }
  return t;
}
`;
  const ok = verifyDafny(generate(valid, "dafny"));
  assert.equal(ok.status, 0, ok.output);
  const lean = generate(valid, "lean");
  assert.match(lean, /assertGadget/);

  // A false assertion inside the proof-only else branch is still checked while continuation narrows cleanly.
  const falseAssertInElse = `
export function f(xs: number[] | undefined): number {
  if (xs === undefined) {
    return 0;
  } else {
    //@ assert xs.length === 99
  }
  return xs.length;
}
`;
  const fail = verifyDafny(generate(falseAssertInElse, "dafny"));
  assert.notEqual(fail.status, 0, fail.output);
  assert.equal((fail.output.match(ASSERT_FAIL_RE) ?? []).length, 1, fail.output);
  assert.doesNotMatch(fail.output, /resolution\/type errors|unresolved identifier|timed out/);
});

test("PR #568 round-2 regressions: evaluation order, _idx ghost/counter hygiene, imported consts, and pure exhaustive switch", () => {
  // 1. OR-chain narrowing must not move x === undefined ahead of trapping xs[0].length === 0.
  const orOrder = `
export function f(x: number | undefined, xs: string[]): number {
  //@ requires x !== undefined ==> xs.length > 0
  if (xs[0].length === 0 || x === undefined) return 0;
  else {
    //@ assert x !== undefined
    {}
  }
  return 1;
}
`;
  const orRes = verifyDafny(generate(orOrder, "dafny"));
  assert.notEqual(orRes.status, 0, orRes.output);
  assert.match(orRes.output, /index out of range/);

  // 2. Optional-chain compare must not skip evaluating trapping right operand xs[0].length.
  const optOrder = `
type Box = { n: number };
export function f(x: Box | undefined, xs: string[]): number {
  //@ requires x !== undefined ==> xs.length > 0
  if (x?.n !== xs[0].length) return 0;
  else {
    //@ assert x !== undefined
    {}
  }
  return 1;
}
`;
  const optRes = verifyDafny(generate(optOrder, "dafny"));
  assert.notEqual(optRes.status, 0, optRes.output);
  assert.match(optRes.output, /index out of range/);

  // 3. Ghost named _g_idx outside loops resolves consistently across ghost assign and assert even when g is renamed.
  const ghostIdxOutside = `
export function f(g: number): number {
  {
    const g = 1;
    //@ ghost let _g_idx = 0
    //@ ghost _g_idx = 1
    //@ assert _g_idx === 1
    //@ assert g === 1
  }
  return g;
}
`;
  const ghostIdxOk = verifyDafny(generate(ghostIdxOutside, "dafny"));
  assert.equal(ghostIdxOk.status, 0, ghostIdxOk.output);

  const ghostIdxFalse = `
export function f(g: number): number {
  {
    const g = 1;
    //@ ghost let _g_idx = 0
    //@ ghost _g_idx = 1
    //@ assert _g_idx === 0
    //@ assert g === 1
  }
  return g;
}
`;
  const ghostIdxFail = verifyDafny(generate(ghostIdxFalse, "dafny"));
  assert.notEqual(ghostIdxFail.status, 0, ghostIdxFail.output);
  assert.equal((ghostIdxFail.output.match(ASSERT_FAIL_RE) ?? []).length, 1, ghostIdxFail.output);

  // 4. Block-local ghost named _x_idx cannot capture a subsequent for...of loop counter invariant/assertion.
  const captureLoopCounter = `
export function f(xs: number[]): number {
  {
    //@ ghost let _x_idx = 99
    //@ assert _x_idx === 99
  }
  for (const x of xs) {
    //@ invariant _x_idx === 99
    //@ assert _x_idx === 99
  }
  return 0;
}
`;
  const captureFail = verifyDafny(generate(captureLoopCounter, "dafny"));
  assert.notEqual(captureFail.status, 0, captureFail.output);
  assert.match(captureFail.output, /invariant|assertion/);
  assert.doesNotMatch(captureFail.output, /resolution\/type errors|unresolved identifier|timed out/);

  // 5. Bare-block ghost freshened against imported value constants (SymbolFlags.Alias).
  const importedOk = `
import { ITEMS } from "./dep.js";
export function useItems(): number { return ITEMS.length; }
export function f(): number {
  {
    //@ ghost let ITEMS = [1, 2]
    //@ assert ITEMS.length === 2
  }
  //@ assert ITEMS.length === 1
  return 0;
}
`;
  const dep = { "dep.ts": "export const ITEMS: readonly number[] = [0];\n" };
  const impOkRes = verifyDafny(generate(importedOk, "dafny", {}, dep));
  assert.equal(impOkRes.status, 0, impOkRes.output);

  const importedFalse = `
import { ITEMS } from "./dep.js";
export function useItems(): number { return ITEMS.length; }
export function f(): number {
  {
    //@ ghost let ITEMS = [1, 2]
    //@ assert ITEMS.length === 2
  }
  //@ assert ITEMS.length === 2
  return 0;
}
`;
  const impFailRes = verifyDafny(generate(importedFalse, "dafny", {}, dep));
  assert.notEqual(impFailRes.status, 0, impFailRes.output);
  assert.equal((impFailRes.output.match(ASSERT_FAIL_RE) ?? []).length, 1, impFailRes.output);

  // 6. Ghost named _x_idx in one function must not prime the loop counter in another function.
  const crossFnCounter = `
export function a(): void {
  //@ ghost let _x_idx = 0
  //@ assert _x_idx === 0
}
export function b(xs: number[]): number {
  //@ ghost let seen = 0
  for (const x of xs) {
    //@ invariant seen === _x_idx
    //@ ghost seen = seen + 1
  }
  //@ assert seen === xs.length
  return xs.length;
}
`;
  const crossRes = verifyDafny(generate(crossFnCounter, "dafny"));
  assert.equal(crossRes.status, 0, crossRes.output);

  // 7. Unreachable assertion-only default in an exhaustive switch keeps an otherwise pure function pure.
  const pureExhaustive = `
type Tag = "a" | "b";
export function classify(k: Tag): number {
  switch (k) {
    case "a": return 1;
    case "b": return 2;
    default:
      //@ assert false
  }
  return 0;
}
export function caller(k: Tag): number {
  //@ ensures \\result === classify(k)
  return classify(k);
}
`;
  const pureDfy = generate(pureExhaustive, "dafny");
  assert.match(pureDfy, /function classify\(/);
  const pureRes = verifyDafny(pureDfy);
  assert.equal(pureRes.status, 0, pureRes.output);
});

test("PR #568 round-3 regressions: pending non-null unwraps and loop counter vs helper function", () => {
  // 1. Optional-chain compare must not skip evaluating a non-null assertion `y!` on None.
  const nonNullOptChain = `
type T = { n: number };
export function f(x: T | undefined, y: number | undefined): number {
  //@ requires x !== undefined ==> y !== undefined
  //@ ensures x === undefined ==> \\result === 0
  if (x?.n !== y!) return 0;
  else {
    //@ assert true
    {}
  }
  return 1;
}
`;
  const nnOptRes = verifyDafny(generate(nonNullOptChain, "dafny"));
  assert.notEqual(nnOptRes.status, 0, nnOptRes.output);
  assert.match(nnOptRes.output, /destructor 'value' can only be applied/);

  // Non-null assertion on receiver object (`b!.n`) or inside OR-chain (`y! === 0 || x === undefined`) is also rejected.
  const nonNullField = `
type T = { n: number };
export function f(x: T | undefined, b: T | undefined): number {
  //@ requires x !== undefined ==> b !== undefined
  //@ ensures x === undefined ==> \\result === 0
  if (x?.n !== b!.n) return 0;
  else {
    //@ assert true
    {}
  }
  return 1;
}
`;
  const nnFieldRes = verifyDafny(generate(nonNullField, "dafny"));
  assert.notEqual(nnFieldRes.status, 0, nnFieldRes.output);
  assert.match(nnFieldRes.output, /destructor 'value' can only be applied/);

  const nonNullOr = `
export function f(x: number | undefined, y: number | undefined): number {
  //@ requires x !== undefined ==> y !== undefined
  if (y! === 0 || x === undefined) return 0;
  else {
    //@ assert true
    {}
  }
  return 1;
}
`;
  const nnOrRes = verifyDafny(generate(nonNullOr, "dafny"));
  assert.notEqual(nnOrRes.status, 0, nnOrRes.output);
  assert.match(nnOrRes.output, /destructor 'value' can only be applied/);

  // 2. Generated for...of loop counter must not shadow a helper function named `_x_idx`.
  const helperNamedCounter = `
export function _x_idx(n: number): number {
  return n + 1;
}
export function sum(xs: number[]): number {
  let acc = 0;
  for (const x of xs) {
    acc += _x_idx(x);
  }
  return acc;
}
`;
  const helperRes = verifyDafny(generate(helperNamedCounter, "dafny"));
  assert.equal(helperRes.status, 0, helperRes.output);
});
