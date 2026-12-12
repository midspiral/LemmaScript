import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function resolve(source: string, dependencies: Record<string, string> = {}) {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    moduleResolution: ModuleResolutionKind.NodeJs,
  } });
  for (const [name, contents] of Object.entries(dependencies)) project.createSourceFile(`/${name}`, contents);
  return resolveModule(extractModule(project.createSourceFile("/main.ts", source)));
}

for (const kind of ["requires", "ensures"] as const) {
  for (const imported of [false, true]) {
    test(`malformed ${kind} on ${imported ? "an imported" : "an explicit"} extern aborts resolution`, () => {
      const declaration = `
//@ ${kind} n >
export function read(n: number): number { return n; }`;
      const source = imported
        ? 'import { read } from "./library";\nexport function caller(): number { return read(1); }'
        : `//@ extern${declaration}`;
      assert.throws(() => resolve(source, imported ? { "library.ts": declaration } : {}),
        new RegExp(`extern read: //@ ${kind} n >: Unexpected end of expression`));
    });
  }
}

test("an extern precondition cannot silently lose an invalid result reference", () => {
  assert.throws(() => resolve(String.raw`
//@ extern
//@ requires \result > 0
declare function read(n: number): number;
`), /extern read: \/\/@ requires \\result > 0: \\result is only valid in ensures/);
});

test("an extern postcondition cannot silently lose a call to an impure extern", () => {
  assert.throws(() => resolve(`
//@ extern
//@ impure
declare function sample(): number;
//@ extern
//@ ensures sample() > 0
declare function read(n: number): number;
`), /extern read: \/\/@ ensures sample\(\) > 0: impure extern sample cannot be called from a specification/);
});

for (const impure of [false, true]) {
  test(`${impure ? "impure" : "pure"} externs preserve every valid clause, including proof helpers`, () => {
    const mod = resolve(`
//@ extern
${impure ? "//@ impure" : ""}
//@ requires n >= 0
//@ requires allowed(n)
//@ ensures \\result >= n
//@ ensures good(\\result)
declare function read(n: number): number;
`);
    const { typesFile, defFile } = transformModuleDafny(narrowModule(mod));
    const dafny = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
    assert.match(dafny, /requires \(n >= 0\)/);
    assert.match(dafny, /requires allowed\(n\)/);
    const result = impure ? "res" : "read(n)";
    assert.ok(dafny.includes(`ensures (${result} >= n)`));
    assert.ok(dafny.includes(`ensures good(${result})`));
  });
}

const cli = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));
const loader = createRequire(import.meta.url).resolve("tsx");

test("failed extern resolution creates no artifacts and preserves existing proofs", () => {
  const dir = mkdtempSync(join(tmpdir(), "lsc-extern-contracts-"));
  try {
    writeFileSync(join(dir, "source.ts"), `
//@ extern
//@ requires n >
declare function read(n: number): number;
export function caller(): number { return read(1); }
`);
    const gen = join(dir, "source.dfy.gen");
    const proof = join(dir, "source.dfy");
    for (const existing of [false, true]) {
      if (existing) {
        writeFileSync(gen, "previous generated content\n");
        writeFileSync(proof, "previous proof additions\n");
      }
      const result = spawnSync(process.execPath, ["--import", loader, cli, "gen", "--backend=dafny", "source.ts"], {
        cwd: dir, encoding: "utf8", timeout: 30_000,
      });
      assert.ifError(result.error);
      assert.notEqual(result.status, 0);
      assert.match(result.stderr, /extern read: \/\/@ requires n >: Unexpected end of expression/);
      if (existing) {
        assert.equal(readFileSync(gen, "utf8"), "previous generated content\n");
        assert.equal(readFileSync(proof, "utf8"), "previous proof additions\n");
      } else {
        assert.equal(existsSync(gen), false);
        assert.equal(existsSync(proof), false);
      }
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

function compileBackends(source: string, dependencies: Record<string, string> = {}) {
  const mod = narrowModule(resolve(source, dependencies));
  const dafnyOut = transformModuleDafny(mod);
  const dafny = emitDafnyFile({ ...dafnyOut.defFile, decls: [...(dafnyOut.typesFile?.decls ?? []), ...dafnyOut.defFile.decls] });
  resetLeanModule();
  const leanOut = transformModuleLean(mod);
  const lean = [leanOut.typesFile ? emitLeanFile(leanOut.typesFile) : "", emitLeanFile(leanOut.defFile)].filter(Boolean).join("\n\n");
  return { dafny, lean };
}

function verifyDafnyText(dafny: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-extern-verify-"));
  try {
    const file = join(dir, "main.dfy");
    writeFileSync(file, dafny);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=15", file], {
      encoding: "utf8", timeout: 120_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("cross-file //@ type nat parameters and return overrides stay nat in Lean and Dafny (#469)", () => {
  const dep = `
export function natId(n: number): number {
  //@ type n nat
  //@ type \\result nat
  //@ ensures \\result === n && \\result >= 0
  return n;
}
`;
  const caller = `
import { natId } from "./natid";

//@ ensures \\result === 0
export function useIt(): number {
  return natId(0);
}
`;
  const { dafny, lean } = compileBackends(caller, { "natid.ts": dep });
  assert.match(lean, /opaque natId \(n : Nat\) : Nat/, lean);
  assert.match(lean, /@\[grind\] axiom natId_spec \(n : Nat\) :/, lean);
  assert.match(dafny, /function \{:axiom\} natId\(n: nat\): nat/, dafny);
  const ok = verifyDafnyText(dafny);
  assert.equal(ok.status, 0, ok.output);
});

test("cross-file //@ type nat type aliases stay nat in extern signatures and reject unguarded int callers (#469)", () => {
  const dep = `
//@ type nat
export type Count = number;
export type Count2 = Count;

//@ ensures \\result === n && \\result >= 0
export function natId(n: Count): number {
  return n;
}

//@ ensures \\result >= 0
export function countChain(n: Count2, xs: Count[], opt: Count | undefined): Count {
  return n;
}
`;
  const badCaller = `
import { natId } from "./cnt";

//@ ensures \\result >= 0
export function spot(k: number): number {
  return natId(k);
}
`;
  const bad = compileBackends(badCaller, { "cnt.ts": dep });
  assert.match(bad.lean, /opaque natId \(n : Nat\) : Int/, bad.lean);
  assert.match(bad.lean, /@\[grind\] axiom natId_spec \(n : Nat\) :/, bad.lean);
  assert.match(bad.dafny, /function \{:axiom\} natId\(n: nat\): int/, bad.dafny);
  const res = verifyDafnyText(bad.dafny);
  assert.notEqual(res.status, 0, res.output);
  assert.match(res.output, /subset constraints of 'nat'/, res.output);

  const compoundCaller = `
import { countChain } from "./cnt";

//@ type k nat
//@ ensures \\result >= 0
export function useChain(k: number): number {
  return countChain(k, [], undefined);
}
`;
  const compound = compileBackends(compoundCaller, { "cnt.ts": dep });
  assert.match(compound.lean, /opaque countChain \(n : Nat\) \(xs : Array Nat\) \(opt : Option Nat\) : Nat/, compound.lean);
  assert.match(compound.dafny, /function \{:axiom\} countChain\(n: nat, xs: seq<nat>, opt: Option<nat>\): nat/, compound.dafny);

  // Mixed compound types (unannotated alias + annotated alias, readonly tuple,
  // optional parameter) delegate to extract-types.ts's lowerTypeNode.
  const depMixed = `
type LocalKey = string;
//@ type nat
export type Count = number;
export type Count2 = Count;

//@ ensures \\result >= 0
export function mixed(m: Map<LocalKey, Count>, pair: readonly [Count, string], opt?: Count2): Count2 {
  return pair[0];
}
`;
  const mixedCaller = `
import { mixed } from "./mixed";

//@ type k nat
//@ ensures \\result >= 0
export function useMixed(m: Map<string, number>, k: number): number {
  //@ type m Map<string,nat>
  return mixed(m, [k, "a"]);
}
`;
  const mixedOut = compileBackends(mixedCaller, { "mixed.ts": depMixed });
  assert.match(mixedOut.lean, /opaque mixed \(m : Std\.HashMap String Nat\) \(pair : Nat × String\) \(opt : Option Nat\) : Nat/, mixedOut.lean);
  assert.match(mixedOut.dafny, /function \{:axiom\} mixed\(m: map<string, nat>, pair: \(nat, string\), opt: Option<nat>\): nat/, mixedOut.dafny);
});

test("same-file //@ extern preserves //@ type overrides and //@ type aliases (#469)", () => {
  const source = `
//@ type nat
export type Count = number;

//@ extern
//@ type n nat
//@ ensures \\result >= 0
export function extNat(n: number): number {
  return n;
}

//@ extern
//@ ensures \\result >= 0
export function extCount(n: Count): number {
  return n;
}

//@ type k nat
//@ ensures \\result >= 0
export function useBoth(k: number): number {
  return extNat(k) + extCount(k);
}
`;
  const { dafny, lean } = compileBackends(source);
  assert.match(lean, /opaque extNat \(n : Nat\) : Int/, lean);
  assert.match(lean, /opaque extCount \(n : Nat\) : Int/, lean);
  assert.match(dafny, /function \{:axiom\} extNat\(n: nat\): int/, dafny);
  assert.match(dafny, /function \{:axiom\} extCount\(n: nat\): int/, dafny);
});

test("cross-file const arrow never imports another function's contract via typeof or value alias (#469)", () => {
  const dep = `
//@ ensures \\result >= 0
function zero(n: number): number { return 0; }

export const f: typeof zero = (n: number): number => n;
export const g = zero;
`;
  for (const name of ["f", "g"]) {
    const caller = `
import { ${name} } from "./dep";

//@ ensures \\result >= 0
export function bad(): number {
  return ${name}(-1);
}
`;
    const { dafny, lean } = compileBackends(caller, { "dep.ts": dep });
    assert.match(dafny, new RegExp(`function \\{:axiom\\} ${name}\\(n: int\\): int`), dafny);
    assert.doesNotMatch(dafny, new RegExp(`ensures.*${name}\\(`), dafny);
    assert.doesNotMatch(lean, new RegExp(`axiom ${name}_spec`), lean);
    const res = verifyDafnyText(dafny);
    assert.notEqual(res.status, 0, `${name}(-1) >= 0 must fail verification:\n${res.output}`);
  }
});

test("cross-file const arrow preserves //@ type overrides and aliases across parameter renaming (#469)", () => {
  const dep = `
//@ type nat
export type Count = number;

//@ type n nat
//@ ensures \\result >= 0
export const f: (x: number) => number = (n: number): number => n;

export const fb: (x: number) => number = (n: number): number => {
  //@ type n nat
  //@ ensures \\result === n && \\result >= 0
  return n;
};

//@ ensures \\result >= 0
export const fc: (x: number) => number = (n: Count): number => n;
`;
  for (const name of ["f", "fb", "fc"]) {
    const badCaller = `
import { ${name} } from "./dep";

//@ ensures \\result >= 0
export function bad(): number {
  return ${name}(-1);
}
`;
    const bad = compileBackends(badCaller, { "dep.ts": dep });
    assert.match(bad.dafny, new RegExp(`function \\{:axiom\\} ${name}\\(n: nat\\): int`), bad.dafny);
    assert.match(bad.lean, new RegExp(`opaque ${name} \\(n : Nat\\) : Int`), bad.lean);
    assert.match(bad.lean, new RegExp(`@\\[grind\\] axiom ${name}_spec \\(n : Nat\\) :`), bad.lean);
    const badRes = verifyDafnyText(bad.dafny);
    assert.notEqual(badRes.status, 0, `${name}(-1) must fail verification:\n${badRes.output}`);
    assert.match(badRes.output, /subset constraints of 'nat'/, badRes.output);

    const goodCaller = `
import { ${name} } from "./dep";

//@ ensures \\result >= 0
export function ok(): number {
  return ${name}(0);
}
`;
    const good = compileBackends(goodCaller, { "dep.ts": dep });
    const goodRes = verifyDafnyText(good.dafny);
    assert.equal(goodRes.status, 0, goodRes.output);
  }
});

test("cross-file block-body arrow ignores unread outer variable-statement contract (#469)", () => {
  const dep = `
//@ ensures \\result >= 0
export const f = (n: number): number => {
  return n;
};
`;
  const caller = `
import { f } from "./dep";

//@ ensures \\result >= 0
export function bad(): number {
  return f(-1);
}
`;
  const { dafny, lean } = compileBackends(caller, { "dep.ts": dep });
  assert.doesNotMatch(dafny, /ensures.*f\(/, dafny);
  assert.doesNotMatch(lean, /axiom f_spec/, lean);
  const res = verifyDafnyText(dafny);
  assert.notEqual(res.status, 0, res.output);
});

test("cross-file extern fails closed when contracted implementation does not correspond to call signature (#469)", () => {
  const cases: [string, string, string][] = [
    [
      "arity mismatch on typed arrow",
      `
//@ type n nat
//@ ensures \\result >= 0
export const f: (a: number, b: number) => number = (n: number): number => n;
`,
      `import { f } from "./dep"; export function c(): number { return f(-1, 0); }`,
    ],
    [
      "mutable let arrow with contract",
      `
//@ ensures \\result >= 0
export let f = (n: number): number => 0;
`,
      `import { f } from "./dep"; export function c(): number { return f(-1); }`,
    ],
    [
      "overloaded function with contract",
      `
export function f(n: number): number;
export function f(n: string): string;
//@ type n nat
//@ ensures \\result >= 0
export function f(n: number | string): number | string { return 0; }
`,
      `import { f } from "./dep"; export function c(): number { return f(-1); }`,
    ],
  ];
  for (const [label, dep, caller] of cases) {
    assert.throws(
      () => compileBackends(caller, { "dep.ts": dep }),
      /cannot establish 1-to-1 correspondence/,
      label,
    );
  }

  // Unannotated overloaded or mismatched-arity callees still degrade to
  // unconstrained externs without lifting any contract.
  const plainDep = `
export const f: (a: number, b: number) => number = (n: number): number => n;
`;
  const plainCaller = `
import { f } from "./dep";
export function c(x: number): number { return f(x, 0); }
`;
  const { dafny } = compileBackends(plainCaller, { "dep.ts": plainDep });
  assert.match(dafny, /function \{:axiom\} f\(a: int, b: int\): int/, dafny);
});

test("cross-file extern falls back cleanly when //@ type alias appears in non-modeled union, generic, or inline object (#469)", () => {
  const dep = `
//@ type nat
export type Count = number;
export type Box<T> = { value: T };

export function unionWithCount(x: Count | number): number { return x; }
export function genericWithCount(b: Box<Count>): number { return b.value; }
export function inlineObjWithCount(o: { n: Count }): number { return o.n; }
`;
  const caller = `
import { unionWithCount, genericWithCount, inlineObjWithCount, type Box } from "./dep";

export function useUnion(x: number): number { return unionWithCount(x); }
export function useBox(b: Box<number>): number { return genericWithCount(b); }
export function useObj(o: { n: number }): number { return inlineObjWithCount(o); }
`;
  const { dafny, lean } = compileBackends(caller, { "dep.ts": dep });
  assert.match(dafny, /function \{:axiom\} unionWithCount\(x: int\): int/, dafny);
  assert.match(lean, /opaque unionWithCount \(x : Int\) : Int/, lean);
  assert.match(dafny, /function \{:axiom\} genericWithCount\(b: Box<number>\): int/, dafny);
  assert.match(dafny, /function \{:axiom\} inlineObjWithCount\(o: i__type\): int/, dafny);
  assert.doesNotMatch(dafny, /\{ n: Count \}/, dafny);
});
