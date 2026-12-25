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
import { transformModule, transformModuleDafny } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile } from "../src/lean-emit.ts";
import { DEFAULT_OPTIONS, type LscOptions } from "../src/config.ts";

const ASSERT_FAIL_RE = /Error: assertion (?:might not hold|could not be proved)/g;

function source(code: string, fileName = "same_line.ts") {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  const file = project.createSourceFile(fileName, code);
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "test input must be valid TypeScript");
  return file;
}

function generate(code: string, backend: "dafny" | "lean", opts: Partial<LscOptions> = {}) {
  const raw = extractModule(source(code), { ...DEFAULT_OPTIONS, "unread-annotations": "error", ...opts });
  const typed = narrowModule(resolveModule(raw));
  if (backend === "dafny") {
    const { typesFile, defFile } = transformModuleDafny(typed);
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "same_line.ts");
  }
  const { defFile } = transformModule(typed);
  return emitLeanFile(defFile, "same_line.ts");
}

function verifyDafny(dfy: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-same-line-"));
  try {
    const proof = join(dir, "same_line.dfy");
    writeFileSync(proof, dfy);
    const result = spawnSync("dafny", ["verify", "--verification-time-limit", "30", proof], {
      encoding: "utf8",
      timeout: 180_000,
    });
    assert.ifError(result.error);
    return { status: result.status, output: result.stdout + result.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("same-line trailing //@ assert after statements is checked in Dafny and emitted in Lean", () => {
  const valid = `
type Tag = "a" | "b";
export function validAssertions(c: boolean, k: Tag, n: number, xs: number[]): number {
  //@ requires n >= 0
  let t = 0; //@ assert t === 0
  t = 1; //@ assert t === 1
  if (c) t = 2; //@ assert t === 2
  if (c) { t = 3; } //@ assert t >= 1
  { const local = 5; //@ assert local === 5
  } //@ assert t >= 1
  switch (k) {
    case "a": t = 4; //@ assert t === 4
      break;
    case "b": t = 5; //@ assert t === 5
      break;
  } //@ assert t >= 4
  let sum = 0;
  for (let i = 0; i < n; i++) {
    //@ invariant 0 <= i && i <= n
    //@ invariant sum >= 0
    sum += i; //@ assert sum >= i
  } //@ assert sum >= 0
  for (const x of xs) sum += 0; //@ assert x === xs[_x_idx]
  return t + sum;
}
`;
  const ok = verifyDafny(generate(valid, "dafny"));
  assert.equal(ok.status, 0, ok.output);
  const lean = generate(valid, "lean");
  assert.ok((lean.match(/assertGadget/g) ?? []).length >= 9, lean);

  // False same-line assertions after assign, var decl, braced/braceless if, switch, block, and without semicolons all fail.
  const failing = `
type Tag = "a" | "b";
export function falseAssign(): number {
  let t = 0;
  t = 1; //@ assert t === 99
  return t;
}
export function falseDecl(): number {
  const x = 1; //@ assert x === 99
  return x;
}
export function falseNoSemi(): number {
  let t = 0
  t = 1 //@ assert t === 99
  return t
}
export function falseBracelessIf(c: boolean): number {
  let t = 0;
  if (c) t = 1; //@ assert t === 99
  return t;
}
export function falseElseIfChain(a: boolean, b: boolean): number {
  let t = 0;
  if (a) {
    t = 1;
  } else if (b) {
    t = 2;
  } //@ assert !a
  return t;
}
export function falseAfterBareBlock(): number {
  const x = 0;
  {
    const x = 1;
  } //@ assert x === 1
  return x;
}
export function falseInSwitchCase(k: Tag): number {
  let t = 0;
  switch (k) {
    case "a": t = 1; //@ assert t === 99
      break;
    case "b": t = 2; break;
  }
  return t;
}
`;
  const fail = verifyDafny(generate(failing, "dafny"));
  assert.notEqual(fail.status, 0, fail.output);
  assert.equal((fail.output.match(ASSERT_FAIL_RE) ?? []).length, 7, fail.output);
  assert.doesNotMatch(fail.output, /resolution\/type errors|unresolved identifier|timed out/);
});

test("same-line trailing //@ assume and //@ ghost directives take effect and respect scoping", () => {
  const valid = `
export function assumeAndGhost(c: boolean, x: number): number {
  //@ ghost let g = 0
  let t = 0; //@ ghost g = 1
  t = x; //@ assume t > 0
  //@ assert t > 0 && g === 1
  if (c) t = 2; //@ ghost g = 2
  //@ assert c ? g === 2 : g === 1
  const a = 3; //@ ghost let b = a + 1
  //@ assert b === 4
  return t;
}

export function ghostShadowingOnSameLine(): number {
  //@ ghost let x = 0
  let x = 1; //@ assert x === 1
  let y = 2; //@ ghost let y = 9
  //@ assert y === 9
  return x + y;
}

export function bracelessGhostDoesNotCaptureLoopCounter(c: boolean, xs: number[]): number {
  let t = 0;
  if (c) t = 1; //@ ghost let _x_idx = 99
  for (const x of xs) {
    //@ invariant _x_idx <= xs.length
    t = t + 0;
  }
  return t;
}
`;
  const ok = verifyDafny(generate(valid, "dafny"));
  assert.equal(ok.status, 0, ok.output);

  // Ghost update after a statement cannot mutate a runtime variable.
  assert.throws(
    () => extractModule(source(`export function f(): number { let x = 0; x = 1; //@ ghost x = 2\n return x; }`), { ...DEFAULT_OPTIONS, "unread-annotations": "error" }),
    /not a visible ghost variable/,
  );

  // Same-line //@ assume is rejected on Lean.
  assert.throws(
    () => generate(`export function f(x: number): number { let t = x; //@ assume t > 0\n return t; }`, "lean"),
    /\/\/@ assume: not supported in Lean backend/,
  );

  // Trailing comment after `/**/` does not leak across branches.
  const noLeak = `
export function f(c: boolean): number {
  //@ ghost let g = 0
  let t = 0;
  if (c) { t = 1; /**/ } else { //@ ghost g = 1
  }
  //@ assert c ==> g === 0
  //@ assert !c ==> g === 1
  return t;
}
`;
  const noLeakRes = verifyDafny(generate(noLeak, "dafny"));
  assert.equal(noLeakRes.status, 0, noLeakRes.output);
});

test("unread-annotations reports unread or malformed assert/assume/ghost and trailing leading-only directives", () => {
  const cases: [string, string, number][] = [
    ["trailing assert on return", "export function f(): number {\n  return 0; //@ assert false\n}\n", 2],
    ["trailing assert on braceless if return", "export function f(c: boolean): number {\n  if (c) return 0; //@ assert false\n  return 1;\n}\n", 2],
    ["trailing assert on break", "export function f(k: \"a\" | \"b\"): number {\n  let t = 0;\n  switch (k) {\n    case \"a\": t = 1; break; //@ assert t === 99\n    case \"b\": t = 2; break;\n  }\n  return t;\n}\n", 4],
    ["assert between } and else", "export function f(c: boolean): number {\n  let t = 0;\n  if (c) {\n    t = 1;\n  } //@ assert c\n  else {\n    t = 2;\n  }\n  return t;\n}\n", 5],
    ["top-level assert", "//@ assert false\nexport function f(): number { return 0; }\n", 1],
    ["malformed empty assert", "export function f(): number {\n  //@ assert\n  return 0;\n}\n", 2],
    ["malformed empty assume", "export function f(): number {\n  //@ assume\n  return 0;\n}\n", 2],
    ["malformed ghost without =", "export function f(): number {\n  //@ ghost foo\n  return 0;\n}\n", 2],
    ["trailing skip on statement", "export function f(): number {\n  let t = 0;\n  t = 1; //@ skip\n  return t;\n}\n", 3],
    ["trailing havoc on declaration", "export function f(): number {\n  const x = 1; //@ havoc\n  return x;\n}\n", 2],
    ["trailing verify on opening brace", "export function f(): number { //@ verify\n  return 0;\n}\n", 1],
    ["trailing option alias on code line", "const x = 1; //@ safe-slice\nexport function f(): number { return x; }\n", 1],
  ];

  for (const [name, code, line] of cases) {
    assert.throws(
      () => extractModule(source(code, "f.ts"), { ...DEFAULT_OPTIONS, "unread-annotations": "error" }),
      new RegExp(`^Error: f\\.ts:${line}: lsc does not read this annotation`),
      name,
    );
  }

  // Directives inside skipped statements or unselected functions remain ignored without warning.
  const skipped = `
export function selected(): number {
  //@ verify
  //@ skip
  const ignored = 1; //@ assert false
  return 0;
}
export function unselected(): number {
  return 0; //@ assert false
}
`;
  assert.doesNotThrow(() => extractModule(source(skipped, "f.ts"), { ...DEFAULT_OPTIONS, "unread-annotations": "error" }));
});
