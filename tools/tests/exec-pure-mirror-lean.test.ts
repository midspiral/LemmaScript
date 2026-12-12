import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean, transformModuleDafny } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

function compile(tsText: string, backend: "lean" | "dafny"): string {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile("/execPure.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  if (backend === "dafny") {
    const { typesFile, defFile } = transformModuleDafny(mod);
    return emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  }
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(mod);
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

const BASE_HELPERS = `
//@ pure
export function small(k: number): boolean {
  return k < 3;
}

//@ pure
export function checkedSmall(k: number): boolean {
  //@ requires k >= 0
  return k < 3;
}

export function checkWrapper(k: number): boolean {
  return checkedSmall(k);
}
`;

test("Lean uses Pure mirrors for precondition-free HOF callbacks and lambdas (#491)", () => {
  const src = `${BASE_HELPERS}
export function anySmallBare(xs: number[]): boolean {
  return xs.some(small);
}

export function anySmallLambda(xs: number[]): boolean {
  return xs.some(x => small(x));
}
`;
  const lean = compile(src, "lean");
  assert.match(lean, /def anySmallBare[\s\S]*xs\.any Pure\.small/, lean);
  assert.match(lean, /def anySmallLambda[\s\S]*xs\.any \(fun x => Pure\.small x\)/, lean);
});

test("Lean lifts precondition-bearing callbacks, lambdas, and pure wrappers monadically (#491)", () => {
  const src = `${BASE_HELPERS}
export function mapCheckedBare(xs: number[]): boolean[] {
  return xs.map(checkedSmall);
}

export function anyCheckedBare(xs: number[]): boolean {
  return xs.some(checkedSmall);
}

export function anyCheckedLambda(xs: number[]): boolean {
  return xs.some(x => checkedSmall(x));
}

export function anyWrapperBare(xs: number[]): boolean {
  return xs.some(checkWrapper);
}

export function anyWrapperLambda(xs: number[]): boolean {
  return xs.some(x => checkWrapper(x));
}
`;
  const lean = compile(src, "lean");
  const defSection = lean.split("set_option velvet.semantics.termination")[1] ?? "";

  // checkedSmall enforces its own requires on its Velvet method, so it may delegate to Pure.checkedSmall.
  assert.match(defSection, /method checkedSmall[\s\S]*requires require_1: \(k ≥ 0 : Prop\)[\s\S]*return Pure\.checkedSmall k/, defSection);

  // checkWrapper calls checkedSmall, so its Velvet method must lift the call instead of delegating to Pure.checkWrapper.
  assert.match(defSection, /method checkWrapper \(k : Int\) returns \(res : Bool\)\n  do\n    let _t\d+ ← checkedSmall k\n    return _t\d+/, defSection);
  assert.doesNotMatch(defSection, /return Pure\.checkWrapper/, defSection);

  // HOF bare callbacks and lambdas with direct or transitive preconditions lift monadically.
  assert.match(defSection, /method mapCheckedBare[\s\S]*let _t\d+ ← xs\.mapM checkedSmall/, defSection);
  assert.match(defSection, /method anyCheckedBare[\s\S]*let _t\d+ ← xs\.anyM checkedSmall/, defSection);
  assert.match(defSection, /method anyCheckedLambda[\s\S]*let _t\d+ ← xs\.anyM \(fun x => do\n    let _t\d+ ← checkedSmall x/, defSection);
  assert.match(defSection, /method anyWrapperBare[\s\S]*let _t\d+ ← xs\.anyM checkWrapper/, defSection);
  assert.match(defSection, /method anyWrapperLambda[\s\S]*let _t\d+ ← xs\.anyM \(fun x => do\n    let _t\d+ ← checkWrapper x/, defSection);

  // None of those executable methods should reference Pure.checkedSmall or Pure.checkWrapper.
  assert.doesNotMatch(defSection, /xs\.(map|any) Pure\.checkedSmall/, defSection);
  assert.doesNotMatch(defSection, /xs\.(map|any) Pure\.checkWrapper/, defSection);
});

test("Lean keeps Pure mirrors available in specification contexts (#491)", () => {
  const src = `${BASE_HELPERS}
export function checkSpec(xs: number[], k: number): boolean {
  //@ requires k >= 0
  //@ ensures \\result === checkedSmall(k)
  //@ ensures xs.every(checkedSmall) ==> forall(i: nat, i < xs.length ==> checkedSmall(xs[i]))
  return checkedSmall(k);
}
`;
  const lean = compile(src, "lean");
  const defSection = lean.split("set_option velvet.semantics.termination")[1] ?? "";
  assert.match(defSection, /ensures ensures_1: \(res = Pure\.checkedSmall k : Prop\)/, defSection);
  assert.match(defSection, /ensures ensures_2: \(xs\.all Pure\.checkedSmall → ∀ i : Nat, i < xs\.size → Pure\.checkedSmall xs\[i\]! : Prop\)/, defSection);
  // Executable body still lifts checkedSmall via the Velvet method (not Pure.checkedSmall).
  assert.match(defSection, /method checkSpec[\s\S]*do\n    let _t\d+ ← checkedSmall k\n    return _t\d+/, defSection);
});

test("Lean fails closed when monadic precondition-bearing callbacks appear in while conditions or unsupported HOFs (#491)", () => {
  const whileBare = `${BASE_HELPERS}
export function loopBare(xs: number[]): number {
  let k = 0;
  while (k < 3 && xs.some(checkedSmall)) {
    //@ invariant k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(() => compile(whileBare, "lean"), /cannot use monadic \.some\(\) callback in this expression context/);

  const whileLambda = `${BASE_HELPERS}
export function loopLambda(xs: number[]): number {
  let k = 0;
  while (k < 3 && xs.some(x => checkedSmall(x))) {
    //@ invariant k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(() => compile(whileLambda, "lean"), /cannot use monadic \.some\(\) callback in this expression context/);

  const findBare = `${BASE_HELPERS}
export function findChecked(xs: number[]): number | undefined {
  return xs.find(checkedSmall);
}
`;
  assert.throws(() => compile(findBare, "lean"), /monadic callback is not supported in \.find\(\)/);

  const findLambda = `${BASE_HELPERS}
export function findCheckedLambda(xs: number[]): number | undefined {
  return xs.find(x => checkedSmall(x));
}
`;
  assert.throws(() => compile(findLambda, "lean"), /monadic callback is not supported in \.find\(\)/);
});

test("Lean does not mistake a shadowing local function parameter for a same-file method (#491)", () => {
  const src = `${BASE_HELPERS}
export function runWithCheckedParam(checkedSmall: (x: number) => boolean, xs: number[]): boolean {
  return xs.some(checkedSmall);
}

export function runWithPureParam(small: (x: number) => boolean, xs: number[]): boolean {
  return xs.some(small);
}
`;
  const lean = compile(src, "lean");
  const typesSection = lean.split("end Pure")[0] ?? "";
  assert.match(typesSection, /def runWithCheckedParam[\s\S]*xs\.any checkedSmall/, typesSection);
  assert.doesNotMatch(lean, /xs\.anyM/, lean);
  assert.match(typesSection, /def runWithPureParam[\s\S]*xs\.any small/, typesSection);
  assert.doesNotMatch(typesSection, /def runWithPureParam[\s\S]*Pure\.small/, typesSection);
});
