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
  const sf = project.createSourceFile("/wloop.ts", tsText, { overwrite: true });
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

test("Lean emits Pure mirror for same-file pure calls in while conditions (#465)", () => {
  const src = `
//@ pure
export function small(k: number): boolean {
  return k < 3;
}

export function count(): number {
  let k = 0;
  while (small(k)) {
    //@ invariant k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  const lean = compile(src, "lean");
  assert.match(lean, /while Pure\.small k/, lean);
  assert.doesNotMatch(lean, /while small k/, lean);

  const dafny = compile(src, "dafny");
  assert.match(dafny, /while small\(k\)/, dafny);
});

test("Lean emits Pure mirror inside compound while conditions (#465)", () => {
  const src = `
export function isA(ch: string): boolean {
  return ch === "a";
}

export function scanA(s: string): number {
  let e = 0;
  while (e < s.length && isA(s.slice(e, e + 1))) {
    //@ invariant 0 <= e && e <= s.length
    //@ decreases s.length - e
    e = e + 1;
  }
  return e;
}
`;
  const lean = compile(src, "lean");
  assert.match(lean, /while e < s\.length && Pure\.isA \(JSString\.slice s e \(e \+ 1\)\)/, lean);
});

test("Lean falls through to ordinary lowering for non-pure calls in while conditions (#465)", () => {
  const src = `
export function hasPositive(xs: number[]): boolean {
  let i = 0;
  let found = false;
  while (i < xs.length) {
    //@ invariant 0 <= i && i <= xs.length
    //@ decreases xs.length - i
    if (xs[i] > 0) found = true;
    i = i + 1;
  }
  return found;
}

export function spin(xs: number[]): number {
  let k = 0;
  while (k < 1 && hasPositive(xs)) {
    //@ invariant k <= 1
    //@ decreases 1 - k
    k = k + 1;
  }
  return k;
}
`;
  const lean = compile(src, "lean");
  assert.match(lean, /while k < 1 && hasPositive xs/, lean);
  assert.doesNotMatch(lean, /Pure\.hasPositive/, lean);
});

test("Lean does not rewrite pure while-condition calls with preconditions (#465)", () => {
  const src = `
//@ pure
export function checkedSmall(k: number): boolean {
  //@ requires k >= 0
  return k < 3;
}

export function checkWrapper(k: number): boolean {
  return checkedSmall(k);
}

export function directCall(): number {
  let k = 0;
  while (checkedSmall(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

export function transitiveCall(): number {
  let k = 0;
  while (checkWrapper(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  const lean = compile(src, "lean");
  assert.match(lean, /while checkedSmall k/, lean);
  assert.doesNotMatch(lean, /while Pure\.checkedSmall/, lean);
  assert.match(lean, /while checkWrapper k/, lean);
  assert.doesNotMatch(lean, /while Pure\.checkWrapper/, lean);
});
