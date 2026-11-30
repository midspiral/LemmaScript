import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compile(tsText: string, backend: "dafny" | "lean"): string {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  const sf = project.createSourceFile("/generic_nullish.ts", tsText, { overwrite: true });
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

test("unconstrained generic type parameter null/undefined comparisons fail closed on both backends (#435)", () => {
  const undefCmp = `//@ verify
export function isUndef<T>(x: T): boolean {
  return x === undefined;
}`;
  const nullCmp = `//@ verify
export function isNotNull<T>(x: T): boolean {
  return x !== null;
}`;
  const nullishCoalesce = `//@ verify
export function fallback<T>(x: T, d: T): T {
  return x ?? d;
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(undefCmp, backend), /Cannot compare unconstrained type parameter 'T' against undefined/);
    assert.throws(() => compile(nullCmp, backend), /Cannot compare unconstrained type parameter 'T' against null/);
    assert.throws(() => compile(nullishCoalesce, backend), /nullish reached transform/);
  }
});

test("explicitly optional generic T | undefined still lowers cleanly (#435)", () => {
  const src = `//@ verify
export function unwrapOr<T>(x: T | undefined, d: T): T {
  return x === undefined ? d : x;
}`;
  const dafny = compile(src, "dafny");
  assert.match(dafny, /case Some\(/, dafny);
  const lean = compile(src, "lean");
  assert.match(lean, /\| \.some /, lean);
});

test("unconstrained generic array indexing through ?? and optional binding fails closed instead of verifying a false claim (#422, #435)", () => {
  const pickIndex = `//@ verify
//@ requires xs.length === 1
//@ ensures \\result === xs[0]
export function pick<T>(xs: T[], fallback: T): T {
  return xs[0] ?? fallback;
}`;
  const pickViaBinding = `//@ verify
//@ requires xs.length === 1
//@ ensures \\result === xs[0]
export function pickBound<T>(xs: T[], fallback: T): T {
  const first: T | undefined = xs[0];
  return first ?? fallback;
}`;
  for (const backend of ["dafny", "lean"] as const) {
    assert.throws(() => compile(pickIndex, backend), /nullish reached transform/);
    assert.throws(() => compile(pickViaBinding, backend), /unconstrained generic element/);
  }
});
