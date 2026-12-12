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

test("Lean fails closed for non-pure same-file calls in while conditions (#465)", () => {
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
  assert.throws(() => compile(src, "lean"), /non-pure function 'hasPositive' in a while condition/);
});

test("Lean fails closed for pure while-condition calls with direct, transitive, or mixed-comparison preconditions (#465)", () => {
  const helpers = `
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
  const directSrc = `${helpers}
export function directCall(): number {
  let k = 0;
  while (checkedSmall(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(() => compile(directSrc, "lean"), /function 'checkedSmall' with preconditions in a while condition/);

  const transitiveSrc = `${helpers}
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
  assert.throws(() => compile(transitiveSrc, "lean"), /function 'checkWrapper' with preconditions in a while condition/);

  // Regression: comparing two unlifted Velvet method calls (`Option Bool = Option Bool`)
  // typechecks in Lean via DecidableEq and bypasses preconditions if allowed to fall through.
  const mixedCmpSrc = `${helpers}
export function mixedComparison(): number {
  let k = -5;
  while (small(k) && checkedSmall(k) === checkedSmall(k + 1)) {
    //@ invariant k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(() => compile(mixedCmpSrc, "lean"), /function 'checkedSmall' with preconditions in a while condition/);
});
