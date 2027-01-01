import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { classify, classifyContent } from "../fixtures/negated-array-ternary.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileInline(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/narrow_inline.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  }
  return [typesFile ? emitLeanFile(typesFile) : "", emitLeanFile(defFile)].filter(Boolean).join("\n\n");
}

function verifyDafnyInline(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-narrow-"));
  try {
    const p = join(dir, "narrow.dfy");
    writeFileSync(p, compileInline(tsText, "dafny"));
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function fixture() {
  const project = new Project({ compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const source = project.addSourceFileAtPath(fileURLToPath(new URL("../fixtures/negated-array-ternary.ts", import.meta.url)));
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "the regression must be valid TypeScript");
  return narrowModule(resolveModule(extractModule(source)));
}

test("negated Array.isArray ternaries agree with source execution for both variants", () => {
  for (const value of ["", "text", [], [0]] as (string | number[])[]) {
    const expected = Array.isArray(value) ? 2 : 1;
    assert.equal(classify(value), expected);
    assert.equal(classifyContent({ content: value }), expected);
  }
  for (const fn of fixture().functions) {
    const statement = fn.body[0];
    assert.equal(statement.kind, "return");
    if (statement.kind !== "return") continue;
    const value = statement.value;
    assert.equal(value.kind, "tagMatch");
    if (value.kind !== "tagMatch") continue;
    assert.equal(value.cases[0].variant, "NonArrayBranch");
    assert.deepEqual(value.cases[0].body, { kind: "num", value: 1, ty: { kind: "nat" } });
    assert.deepEqual(value.fallthrough, { kind: "num", value: 2, ty: { kind: "nat" } });
  }
});

test("Dafny preserves the branches of negated array tests on variables and paths", () => {
  const { typesFile, defFile } = transformModuleDafny(fixture());
  const output = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  assert.equal([...output.matchAll(/case NonArrayBranch\([^)]*\) =>\s+1\s+case _ =>\s+2/g)].length, 2, output);
});

test("Lean preserves the branches of negated array tests on variables and paths", () => {
  const { typesFile } = transformModuleLean(fixture());
  assert.ok(typesFile);
  resetLeanModule();
  const output = emitLeanFile(typesFile);
  assert.equal([...output.matchAll(/\| \.NonArrayBranch [^\n]+ =>\s+1\s+\| _ =>\s+2/g)].length, 2, output);
});

test("ruleNullishIndex and ruleOptChainIndex unwrap optional and nullish array elements (#422)", () => {
  const src = `interface Box { x: number; }
export function getOrFallback(
  arr: (number | undefined)[],
  i: number,
  fallback: number | undefined,
): number | undefined {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === undefined && i === 0 && fallback === 99
  //@ ensures \\result === 99
  return arr[i] ?? fallback;
}
export function readOptBox(
  arr: (Box | undefined)[],
  i: number,
): number | undefined {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === undefined && i === 0
  //@ ensures \\result === undefined
  return arr[i]?.x;
}
export function getNullishOrFallback(
  arr: (number | null | undefined)[],
  i: number,
  fallback: number,
): number {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === null && i === 0 && fallback === 7
  //@ ensures \\result === 7
  return arr[i] ?? fallback;
}`;
  const ok = verifyDafnyInline(src);
  assert.equal(ok.status, 0, ok.output);

  const bad = verifyDafnyInline(`export function getOrFallbackFalse(
  arr: (number | undefined)[],
  i: number,
  fallback: number | undefined,
): number | undefined {
  //@ verify
  //@ requires arr.length === 1 && arr[0] === undefined && i === 0 && fallback === 99
  //@ ensures \\result === undefined
  return arr[i] ?? fallback;
}`);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compileInline(src, "lean");
  assert.match(lean, /match arr\[i\.toNat\]! with/, lean);
});

test("ruleImplOptional checks value truthiness for falsy-capable bare optional premises (#438)", () => {
  const falseBool = `//@ verify
//@ requires enabled ==> limit > 0
//@ ensures \\result === 1
export function checkLimit(enabled: boolean | undefined, limit: number): number {
  if (enabled !== undefined) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}`;
  const badBool = verifyDafnyInline(falseBool);
  assert.notEqual(badBool.status, 0, badBool.output);
  assert.match(badBool.output, /Error: a postcondition could not be proved/, badBool.output);

  const trueBool = `//@ verify
//@ requires enabled ==> limit > 0
//@ ensures \\result === 1
export function checkLimitSound(enabled: boolean | undefined, limit: number): number {
  if (enabled) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}
//@ verify
//@ requires n ==> limit > 0
//@ ensures \\result === 1
export function checkNumSound(n: number | undefined, limit: number): number {
  if (n) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}
//@ verify
//@ requires s ==> limit > 0
//@ ensures \\result === 1
export function checkStrSound(s: string | undefined, limit: number): number {
  if (s) {
    return limit > 0 ? 1 : 0;
  }
  return 1;
}`;
  const ok = verifyDafnyInline(trueBool);
  assert.equal(ok.status, 0, ok.output);

  const lean = compileInline(falseBool, "lean");
  assert.match(lean, /match enabled with \| \.some _enabled_val => if _enabled_val then limit > 0 else true \| \.none => true/, lean);
});

test("ruleDiscriminantChain does not merge non-terminating if with a following else or scrutinee mutation (#433)", () => {
  const trueSrc = `type Tag = { kind: "a" } | { kind: "b" } | { kind: "c" };
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 3
export function fallthroughElse(x: Tag): number {
  let r = 0;
  if (x.kind === "a") {
    r = 1;
  }
  if (x.kind === "b") {
    r = 2;
  } else {
    r = 3;
  }
  return r;
}
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 2
export function reassignScrutinee(x: Tag): number {
  let cur: Tag = x;
  let r = 0;
  if (cur.kind === "a") {
    cur = { kind: "b" };
  }
  if (cur.kind === "b") {
    r = 2;
  }
  return r;
}
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 3
export function repeatVariant(x: Tag): number {
  let r = 0;
  if (x.kind === "a") {
    r = r + 1;
  }
  if (x.kind === "a") {
    r = r + 2;
  }
  return r;
}`;
  const ok = verifyDafnyInline(trueSrc);
  assert.equal(ok.status, 0, ok.output);

  const falseSrc = `type Tag = { kind: "a" } | { kind: "b" } | { kind: "c" };
//@ verify
//@ requires x.kind === "a"
//@ ensures \\result === 1
export function badChain(x: Tag): number {
  let r = 0;
  if (x.kind === "a") {
    r = 1;
  }
  if (x.kind === "b") {
    r = 2;
  } else {
    r = 3;
  }
  return r;
}`;
  const bad = verifyDafnyInline(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.match(bad.output, /Error: a postcondition could not be proved/, bad.output);

  const lean = compileInline(falseSrc, "lean");
  assert.equal((lean.match(/if \(match x with/g) ?? []).length, 2, lean);
});

test("early returns preserve earlier disjuncts and both operands of !== (#571)", () => {
  const bad = verifyDafnyInline(`
    interface Box { n: number }
    export function before(x: Box | undefined, xs: string[]): number {
      //@ requires x !== undefined ==> xs.length > 0
      if (xs[0].length === 0 || x === undefined) return 0;
      return 1;
    }
    export function premise(x: Box | undefined, xs: string[]): number {
      //@ requires x === undefined
      //@ ensures xs[0].length === 0 && x !== undefined ==> \\result === x.n
      return 0;
    }
    export function beside(x: Box | undefined, xs: string[]): number {
      //@ requires x !== undefined ==> xs.length > 0
      if (x?.n !== xs[0].length) return 0;
      return 1;
    }
    export function asserted(x: Box | undefined, y: number | undefined): number {
      //@ requires x !== undefined ==> y !== undefined
      if (x?.n !== y!) return 0;
      return 1;
    }
  `);
  assert.notEqual(bad.status, 0, bad.output);
  assert.equal(bad.output.match(/Error: index out of range/g)?.length, 3, bad.output);
  assert.match(bad.output, /Error: destructor 'value'/, bad.output);
});

test("a later optional or array test cannot hide a call in the prefix", () => {
  const src = `
    function probe(n: number): boolean {
      //@ requires n > 0
      let ok = true;
      return ok;
    }
    export function discarded(xs: number[] | undefined): void {
      //@ requires xs === undefined
      probe(0) && xs !== undefined;
    }
    export function mixed(a: number[] | string, xs: number[] | undefined): number {
      //@ requires !Array.isArray(a)
      let r = 0;
      if (probe(0) && Array.isArray(a) && xs !== undefined) r = xs.length;
      return r;
    }
    export function ternary(a: number[] | string): number {
      //@ requires !Array.isArray(a)
      return probe(0) && Array.isArray(a) ? 1 : 0;
    }
  `;
  const bad = verifyDafnyInline(src);
  assert.notEqual(bad.status, 0, bad.output);
  assert.equal(bad.output.match(/Error: a precondition for this call/g)?.length, 3, bad.output);
  const lean = compileInline(src, "lean");
  assert.match(lean, /method discarded[^]*?do\s+let \w+ ← probe 0/, lean);
});

test("ordered guards keep payloads in scope and short circuit skipped calls", () => {
  const src = `
    type Shape = { kind: "a", n: number } | { kind: "b" };
    function accept(n: number): boolean {
      //@ requires n >= 0
      let ok = true;
      return ok;
    }
    export function count(p: boolean, xs: number[] | undefined): number {
      //@ ensures \\result >= 0
      let r = 0;
      if (p && xs !== undefined && accept(xs.length)) r = xs.length;
      if (!p || xs === undefined || !accept(xs.length)) return 0;
      return r;
    }
    export function payload(s: Shape | null | undefined, x: number | undefined): number {
      if (s == null) return 0;
      if (s.kind !== "a" || x === undefined) return 0;
      return s.n + x;
    }
    export function array(a: (number[] | string) | null | undefined, x: number | undefined): number {
      if (a == null) return 0;
      if (!Array.isArray(a) || x === undefined) return 0;
      return a.length + x;
    }
    export function repeated(x: number | undefined): number {
      if (x === undefined || x === undefined) return 0;
      return x;
    }
  `;
  const good = verifyDafnyInline(src);
  assert.equal(good.status, 0, good.output);
  const lean = compileInline(src, "lean");
  assert.match(lean, /if p then\s+if \w+ : \(xs\)\.isSome/, lean);
});

test("ordered exits preserve computed tags and whole array unions", () => {
  const src = `
    type Shape = { kind: "a", n: number } | { kind: "b", m: number };
    export function sameTag(s: Shape | undefined, k: string): number {
      if (s?.kind !== k) return 0;
      return 1;
    }
    function score(a: number[] | string): number {
      return Array.isArray(a) ? a.length : 1;
    }
    export function select(a: number[] | string, p: boolean, n: number | undefined): number {
      if (p || Array.isArray(a) || n === undefined) return score(a);
      return n;
    }
  `;
  const good = verifyDafnyInline(src);
  assert.equal(good.status, 0, good.output);
  const lean = compileInline(src, "lean");
  assert.match(lean, /Shape_kind _oc\d+_val/, lean);
  assert.doesNotMatch(lean, /score _a_(arr|val)/, lean);
});

test("narrowed payloads keep the union when passed back to a nullable parameter", () => {
  const src = `
    function score(a: (string | number[]) | null | undefined): number { return 1; }
    export function retry(a: (string | number[]) | null | undefined): number {
      if (a == null) return 0;
      let z = 2;
      if (Array.isArray(a)) z = score(a);
      return z;
    }
  `;
  const good = verifyDafnyInline(src);
  assert.equal(good.status, 0, good.output);
  assert.match(compileInline(src, "lean"), /← score a\b/);
});

test("pure tag matches keep the trailing return on both unmatched and matched paths", () => {
  const src = `
    type S = { kind: "a", n: number } | { kind: "b", m: number };
    export function value(s: S | undefined): number {
      if (s !== undefined && s.kind === "a") return s.n;
      return 0;
    }
    export function count(x: number | undefined, a: number[] | string, p: boolean): number {
      if (x !== undefined && Array.isArray(a)) {
        if (p) return a.length + x;
      }
      return 42;
    }
    export function caller(x: number | undefined, a: number[] | string): number {
      //@ ensures \\result === count(x, a, false)
      return 42;
    }
  `;
  const good = verifyDafnyInline(src);
  assert.equal(good.status, 0, good.output);
  const lean = compileInline(src, "lean");
  assert.match(lean, /\| \.b \w+ =>\s+0/);
  assert.match(lean, /\| \.NonArrayBranch \w+ =>\s+42/);
});

test("pure statement matches prime binders past enclosing someMatch binders", () => {
  const falseSrc = `
    type S = { kind: "a", n_val: number } | { kind: "b", m: number };
    type S2 = { kind: "a", m: number } | { kind: "b", n_val: number };
    interface Box { b?: number }
    export function inTagMatch(x_n: number | undefined, x: S): number {
      //@ ensures \\result === 0
      if (x_n !== undefined && x.kind === "a") return x.n_val - x_n;
      return 0;
    }
    export function inSwitch(x_n: number | undefined, x: S): number {
      //@ ensures \\result === 0
      if (x_n !== undefined) {
        switch (x.kind) {
          case "a": return x.n_val - x_n;
          case "b": return 0;
        }
      }
      return 0;
    }
    export function inRemaining(x_n: number | undefined, x: S2): number {
      //@ ensures \\result === 0
      if (x_n !== undefined) {
        if (x.kind === "a") return 0;
        return x.n_val - x_n;
      }
      return 0;
    }
    export function inArrayRemaining(a: Box, a_b: number | string[]): number {
      //@ ensures \\result === 0
      if (a.b !== undefined) {
        if (Array.isArray(a_b)) return 0;
        return a_b - a.b;
      }
      return 0;
    }
  `;
  const bad = verifyDafnyInline(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.doesNotMatch(bad.output, /resolution|type errors/i, bad.output);
  assert.equal(bad.output.match(/Error: a postcondition could not be proved/g)?.length, 4, bad.output);

  const trueSrc = `
    type S = { kind: "a", n_val: number } | { kind: "b", m: number };
    export function diff(x_n: number | undefined, x: S): number {
      //@ requires x_n === 1 && x.kind === "a" && x.n_val === 5
      //@ ensures \\result === 4
      if (x_n !== undefined && x.kind === "a") return x.n_val - x_n;
      return 0;
    }
  `;
  const good = verifyDafnyInline(trueSrc);
  assert.equal(good.status, 0, good.output);

  const lean = compileInline(falseSrc, "lean");
  assert.match(lean, /\| \.a _x_n_val' =>\s+\(_x_n_val' : Int\) - \(_x_n_val : Int\)/, lean);
  assert.match(lean, /\| \.b _x_n_val' =>\s+\(_x_n_val' : Int\) - \(_x_n_val : Int\)/, lean);
  assert.match(lean, /\| \.NonArrayBranch _a_b_val' =>\s+\(_a_b_val' : Int\) - \(_a_b_val : Int\)/, lean);
});

test("optional path substitution keeps optional-typed reads in shared exits and falsy branches", () => {
  const src = `
    interface Inner { b?: number }
    interface Outer { a?: Inner }
    function helper(x: number | undefined): number {
      return x === undefined ? -1 : x + 10;
    }
    function score(a: (string | number[]) | undefined): number {
      return a === undefined ? 0 : 9;
    }
    export function exitHelperPure(x: number | undefined, p: boolean): number {
      //@ ensures x === 7 && p ==> \\result === 17
      //@ ensures x === undefined ==> \\result === -1
      if (x === undefined || p) return helper(x);
      return x;
    }
    export function exitHelperImpure(x: number | undefined, p: boolean): number {
      //@ ensures x === 7 && p ==> \\result === 17
      let r = 0;
      if (x === undefined || p) return helper(x);
      r = x;
      return r;
    }
    export function exitReturnOpt(x: number | undefined, p: boolean): number | undefined {
      //@ ensures x === 7 && p ==> \\result === 7
      if (x === undefined || p) return x;
      return x;
    }
    export function exitCoalesce(x: number | undefined, p: boolean): number {
      //@ ensures x === 7 && p ==> \\result === 7
      if (x === undefined || p) return x ?? 0;
      return x;
    }
    export function exitNestedField(box: Outer, p: boolean): number {
      if (box.a === undefined || p) return box.a?.b ?? 0;
      return box.a.b ?? 0;
    }
    export function exitSynthArray(a: (string | number[]) | undefined, p: boolean): number {
      //@ ensures a === undefined ==> \\result === 0
      if (a === undefined || p) return score(a);
      if (Array.isArray(a)) return a.length;
      return 1;
    }
    export function falsyElseHelper(x: number | undefined): number {
      //@ ensures x === 0 ==> \\result === 10
      //@ ensures x === undefined ==> \\result === -1
      if (x) return x;
      else return helper(x);
    }
  `;
  const good = verifyDafnyInline(src);
  assert.equal(good.status, 0, good.output);

  const lean = compileInline(src, "lean");
  assert.match(lean, /helper x\b/, lean);
  assert.match(lean, /score a\b/, lean);
  assert.doesNotMatch(lean, /helper _x_val\b/, lean);
  assert.doesNotMatch(lean, /score _a_val/, lean);
});

test("match binders avoid bound quantifier names in specs", () => {
  const falseSrc = `
    type S = { kind: "a", n: number } | { kind: "b" };
    interface Msg { a: number[] | number }
    function box(n: number): number { return n + 1; }
    export function forallArray(a: number[] | number): number {
      //@ ensures !Array.isArray(a) ==> forall(_a_val: number, box(a) === box(_a_val))
      return 0;
    }
    export function existsUnused(a: number[] | number): number {
      //@ ensures !Array.isArray(a) ==> exists(_a_val: number, a === 0)
      return 0;
    }
    export function forallEnsuresUnion(x: S): number {
      //@ ensures x.kind === "a" ==> forall(_x_n: number, x.n === _x_n)
      let r = 0;
      r = 0;
      return r;
    }
    export function forallNestedMatch(a: number[] | number, m: Msg): number {
      //@ ensures !Array.isArray(a) ==> forall(_a_val: number, !Array.isArray(m.a) ? box(a) === box(_a_val) : true)
      return 0;
    }
  `;
  const bad = verifyDafnyInline(falseSrc);
  assert.notEqual(bad.status, 0, bad.output);
  assert.doesNotMatch(bad.output, /resolution|type errors/i, bad.output);
  assert.equal(bad.output.match(/Error: a postcondition could not be proved/g)?.length, 4, bad.output);

  const lean = compileInline(falseSrc, "lean");
  assert.match(lean, /\| \.NonArrayBranch _a_val' => ∀ _a_val : Int, Pure\.box _a_val' = Pure\.box _a_val/, lean);
  assert.match(lean, /\| \.NonArrayBranch _a_val' => ∃ _a_val : Int, _a_val' = 0/, lean);
  assert.match(lean, /\| \.a _x_n' => ∀ _x_n : Int, _x_n' = _x_n/, lean);
  assert.match(lean, /\| \.NonArrayBranch _a_val' => ∀ _a_val : Int, \(match m\.a with \| \.NonArrayBranch _a_val'' => Pure\.box _a_val' = Pure\.box _a_val/, lean);
});
