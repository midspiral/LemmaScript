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

function parseSource(tsText: string, fileName: string) {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  return narrowModule(resolveModule(extractModule(sf)));
}

function compileLean(tsText: string, fileName: string): string {
  const mod = parseSource(tsText, fileName);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(mod);
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function compileDafny(tsText: string, fileName: string): string {
  const mod = parseSource(tsText, fileName);
  const { typesFile, defFile } = transformModuleDafny(mod);
  const optTypes = typesFile ? peepholeModule(typesFile, "dafny") : null;
  const optDef = peepholeModule(defFile, "dafny");
  const combined = {
    ...optDef,
    decls: [...(optTypes?.decls ?? []), ...optDef.decls],
  };
  return emitDafnyFile(combined, fileName);
}

test("Lean uses Pure.<fn> for simple and compound && while guards without requires", () => {
  const src = `
export function small(k: number): boolean {
  return k < 3;
}

export function countSmall(): number {
  //@ ensures \\result === 3
  let k = 0;
  while (small(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}

export function countBounded(n: number): number {
  //@ requires n >= 0
  //@ ensures \\result >= 0 && \\result <= n && (\\result === n || !small(\\result))
  let k = 0;
  while (k < n && small(k)) {
    //@ invariant 0 <= k && k <= n
    //@ decreases n - k
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "while_pure.ts");
  assert.match(lean, /while Pure\.small k\b/, lean);
  assert.match(lean, /while k < n && Pure\.small k\b/, lean);

  const dafny = compileDafny(src, "while_pure.ts");
  assert.match(dafny, /while small\(k\)/, dafny);
  assert.match(dafny, /while \(\(k < n\) && small\(k\)\)/, dafny);
});

test("Lean keeps shadowed aliased callback parameter instead of rewriting to Pure.<fn>", () => {
  const src = `
export type Predicate = (k: number) => boolean;

export function small(k: number): boolean {
  return k < 3;
}

export function countDirect(small: Predicate): number {
  let k = 0;
  while (small(k)) {
    k = k + 1;
  }
  return k;
}

export function countBounded(small: Predicate): number {
  //@ ensures \\result >= 0 && \\result <= 3 && (\\result === 3 || !small(\\result))
  let k = 0;
  while (k < 3 && small(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  const lean = compileLean(src, "while_shadowed_callback.ts");
  assert.match(lean, /while small k\b/, lean);
  assert.match(lean, /while k < 3 && small k\b/, lean);
  assert.doesNotMatch(lean, /while .*Pure\.small/, lean);
});

test("Lean rejects same-file helper with //@ requires in while condition with actionable workaround", () => {
  const src = `
export function smallChecked(k: number): boolean {
  //@ requires k >= 0
  return k < 3;
}

export function countChecked(): number {
  let k = 0;
  while (smallChecked(k)) {
    //@ invariant 0 <= k && k <= 3
    //@ decreases 3 - k
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(
    () => compileLean(src, "while_pure_requires.ts"),
    (err: unknown) => {
      assert.ok(err instanceof Error);
      assert.match(err.message, /cannot call 'smallChecked' directly in a while condition/);
      assert.match(err.message, /declares \/\/@ requires/);
      assert.match(err.message, /while \(true\)/);
      assert.match(err.message, /\/\/@ done_with/);
      assert.match(err.message, /short-circuit/);
      return true;
    },
  );
});

test("Lean rejects same-file helper without a Pure mirror in while condition", () => {
  const impureSrc = `
export function stepGuard(k: number): boolean {
  let i = 0;
  while (i < 1) {
    //@ invariant 0 <= i && i <= 1
    //@ decreases 1 - i
    i = i + 1;
  }
  return k < 3;
}

export function run(): number {
  let k = 0;
  while (stepGuard(k)) {
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(
    () => compileLean(impureSrc, "while_impure.ts"),
    /cannot call 'stepGuard' directly in a while condition because it has no Lean Pure mirror/,
  );

  // A helper containing //@ assert is marked isPure internally but does not emit a Pure mirror.
  const assertPureSrc = `
export function keep(k: number): boolean {
  //@ assert k >= 0
  return k < 3;
}

export function run(): number {
  let k = 0;
  while (keep(k)) {
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(
    () => compileLean(assertPureSrc, "while_assert_pure.ts"),
    /cannot call 'keep' directly in a while condition because it has no Lean Pure mirror/,
  );
});

test("diagnostic is scoped to resolved same-file calls (built-ins and pure externs stay allowed)", () => {
  const src = `
//@ extern extGuard
declare function extGuard(k: number): boolean;

export function run(n: bigint): number {
  let i = 0;
  while (i < Number(n) && extGuard(i)) {
    i = i + 1;
  }
  return i;
}
`;
  const lean = compileLean(src, "while_builtin_extern.ts");
  assert.match(lean, /while i < .* && extGuard i/, lean);
});

test("Lean rejects truthiness-folded same-file call with //@ requires before asCondition erases it", () => {
  const src = `
export function small(k: number): boolean {
  return k < 3;
}

export function onlyPositive(k: number): number[] {
  //@ requires k > 0
  return [k];
}

export function run(): number {
  let k = 0;
  while (small(k) && onlyPositive(k)) {
    k = k + 1;
  }
  return k;
}
`;
  assert.throws(
    () => compileLean(src, "while_truthiness_folded_requires.ts"),
    /cannot call 'onlyPositive' directly in a while condition because it declares \/\/@ requires/,
  );
});
