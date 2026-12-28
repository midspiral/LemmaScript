import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { ModuleKind, ModuleResolutionKind, Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileLean(source: string, fileName: string, extraFiles: Record<string, string> = {}): { types: string; def: string } {
  const project = new Project({
    compilerOptions: {
      strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
      module: ModuleKind.NodeNext, moduleResolution: ModuleResolutionKind.NodeNext,
    },
    useInMemoryFileSystem: true,
  });
  for (const [f, content] of Object.entries(extraFiles)) {
    project.createSourceFile(f.startsWith("/") ? f : `/${f}`, content, { overwrite: true });
  }
  const sf = project.createSourceFile(fileName.startsWith("/") ? fileName : `/${fileName}`, source, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  const { typesFile, defFile } = transformModuleLean(mod);
  resetLeanModule();
  const types = typesFile ? emitLeanFile(peepholeModule(typesFile, "lean")) : "";
  const def = emitLeanFile(peepholeModule(defFile, "lean"));
  return { types, def };
}

test("#561: wraps Lean .types.lean and .def.lean in LS.<mod> and isolates Prelude-colliding decls", () => {
  const src = `
//@ pure
//@ ensures \\result === x
export function id(x: string): string {
  return x;
}

//@ pure
//@ ensures \\result <= a && \\result <= b
export function min(a: number, b: number): number {
  return a <= b ? a : b;
}

//@ pure
//@ ensures \\result >= a && \\result >= b
export function max(a: number, b: number): number {
  return a >= b ? a : b;
}

//@ pure
//@ ensures \\result === x
export function pure(x: number): number {
  return x;
}

//@ pure
//@ ensures \\result === x
export function get(x: number): number {
  return x;
}

export function voidWithPure(): void {
  if (true) {
  }
}
`;
  const { types, def } = compileLean(src, "prelude-collision.ts");
  assert.match(types, /^namespace LS\.«prelude-collision»$/m, types);
  assert.match(types, /^end LS\.«prelude-collision»$/m, types);
  assert.match(def, /^namespace LS\.«prelude-collision»$/m, def);
  assert.match(def, /^end LS\.«prelude-collision»$/m, def);
  assert.match(def, /method id \(x : String\)/, def);
  assert.match(def, /method min \(a : Int\) \(b : Int\)/, def);
  assert.match(def, /method pure \(x : Int\)/, def);
  assert.match(def, /_root_\.Pure\.pure \(\)/, def);

  // Module namespace formatting: plain ident vs keyword vs dotted.
  const plain = compileLean("export function f(x: number): number { return x; }\n", "clamp.ts");
  assert.match(plain.types, /^namespace LS\.clamp$/m, plain.types);
  assert.match(plain.def, /^namespace LS\.clamp$/m, plain.def);
  const kw = compileLean("export function f(x: number): number { return x; }\n", "match.ts");
  assert.match(kw.types, /^namespace LS\.«match»$/m, kw.types);
  const dotted = compileLean("export function f(x: number): number { return x; }\n", "a.b.ts");
  assert.match(dotted.types, /^namespace LS\.«a\.b»$/m, dotted.types);

  // Cross-file imported externs named `id` and `min` also live inside LS.<mod>.
  const cross = compileLean(
    `
import { id, min } from "./dep";
//@ pure
//@ ensures \\result <= a && \\result <= b
export function useMin(a: number, b: number): number { return min(a, b); }
//@ pure
//@ ensures \\result === s
export function useId(s: string): string { return id(s); }
`,
    "caller.ts",
    {
      "dep.ts": `
//@ pure
//@ ensures \\result === x
export function id(x: string): string { return x; }
//@ pure
//@ ensures \\result <= a && \\result <= b
export function min(a: number, b: number): number { return a <= b ? a : b; }
`,
    },
  );
  assert.match(cross.types, /^namespace LS\.caller$/m, cross.types);
  assert.match(cross.types, /opaque id \(x : String\) : String/, cross.types);
  assert.match(cross.types, /opaque min \(a : Int\) \(b : Int\) : Int/, cross.types);

  // User types/functions colliding with Lean built-in type names (`Option`, `Int`, `default`)
  // qualify built-in positions with `_root_.` while keeping user types unambiguous.
  const builtinTypes = compileLean(
    `
export interface Option { tag: number }
export interface Inhabited { tag: number }
//@ pure
export function wrap(o: Option, x?: number): number {
  return x !== undefined ? o.tag + x : o.tag;
}
`,
    "opt_clash.ts",
  );
  assert.match(builtinTypes.types, /structure Option where/, builtinTypes.types);
  assert.match(builtinTypes.types, /deriving Repr, _root_\.Inhabited, DecidableEq/, builtinTypes.types);
  assert.match(builtinTypes.types, /def wrap \(o : Option\) \(x : _root_\.Option Int\) : Int/, builtinTypes.types);

  // Module stems colliding with Lean intrinsic namespaces (`Min.ts`, `Option.ts`, `Pure.ts`)
  // and parameters named `Pure` must not hijack `Min.min`, `Option.some`, or `Pure.<fn>`.
  const minMod = compileLean(
    `
//@ pure
export function min(a: number, b: number): number { return 0; }
//@ pure
export function realMin(a: number, b: number): number { return Math.min(a, b); }
`,
    "Min.ts",
  );
  assert.match(minMod.types, /_root_\.Min\.min a b/, minMod.types);

  const optMod = compileLean(
    `
//@ pure
export function some(x: number): number { return 99; }
//@ pure
export function optVal(flag: boolean): number | undefined { return flag ? 1 : undefined; }
`,
    "Option.ts",
  );
  assert.match(optMod.types, /_root_\.Option\.some 1/, optMod.types);

  const pureMod = compileLean(
    `
//@ pure
export function foo(x: number): number { return x + 1; }
`,
    "Pure.ts",
  );
  assert.match(pureMod.def, /return _root_\.LS\.Pure\.Pure\.foo x/, pureMod.def);

  const pureParam = compileLean(
    `
//@ pure
export function helper(x: number): number { return x + 1; }
export function usePure(Pure: number): number {
  //@ ensures \\result === helper(Pure)
  return helper(Pure);
}
`,
    "param_pure.ts",
  );
  assert.match(pureParam.def, /_root_\.LS\.param_pure\.Pure\.helper Pure/, pureParam.def);

  // Verify emitted Lean directly with `lean` when available.
  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const dir = mkdtempSync(join(tmpdir(), "lsc-561-ns-"));
    try {
      const f1 = join(dir, "PreludeCollision.lean");
      writeFileSync(f1, [
        types.replace(/import LemmaScript\n/g, ""),
        "namespace LS.«prelude-collision»",
        'example : Pure.id "hi" = "hi" := rfl',
        "example (a b : Int) : Pure.min a b ≤ a ∧ Pure.min a b ≤ b := by unfold Pure.min; grind",
        "example (a b : Int) : Pure.max a b ≥ a ∧ Pure.max a b ≥ b := by unfold Pure.max; grind",
        "example (x : Int) : Pure.pure x = x := rfl",
        "example (x : Int) : Pure.get x = x := rfl",
        "end LS.«prelude-collision»",
      ].join("\n"));
      const r1 = spawnSync("lean", [f1], { encoding: "utf8", timeout: 60_000 });
      assert.equal(r1.status, 0, r1.stdout + r1.stderr);

      const f2 = join(dir, "CrossExtern.lean");
      writeFileSync(f2, [
        cross.types.replace(/import LemmaScript\n/g, ""),
        "namespace LS.caller",
        "example (a b : Int) : Pure.useMin a b ≤ a ∧ Pure.useMin a b ≤ b := by unfold Pure.useMin; exact min_spec a b",
        'example (s : String) : Pure.useId s = s := by unfold Pure.useId; grind',
        "end LS.caller",
      ].join("\n"));
      const r2 = spawnSync("lean", [f2], { encoding: "utf8", timeout: 60_000 });
      assert.equal(r2.status, 0, r2.stdout + r2.stderr);

      const f3 = join(dir, "OptClash.lean");
      writeFileSync(f3, [
        builtinTypes.types.replace(/import LemmaScript\n/g, ""),
        "namespace LS.opt_clash",
        "example : Pure.wrap { tag := 2 } (_root_.Option.some 3) = 5 := rfl",
        "end LS.opt_clash",
      ].join("\n"));
      const r3 = spawnSync("lean", [f3], { encoding: "utf8", timeout: 60_000 });
      assert.equal(r3.status, 0, r3.stdout + r3.stderr);

      const f4 = join(dir, "MinMod.lean");
      writeFileSync(f4, [
        minMod.types.replace(/import LemmaScript\n/g, ""),
        "namespace LS.Min",
        "example : Pure.realMin 5 3 = 3 := rfl",
        "example : Pure.min 5 3 = 0 := rfl",
        "end LS.Min",
      ].join("\n"));
      const r4 = spawnSync("lean", [f4], { encoding: "utf8", timeout: 60_000 });
      assert.equal(r4.status, 0, r4.stdout + r4.stderr);

      const f5 = join(dir, "OptionMod.lean");
      writeFileSync(f5, [
        optMod.types.replace(/import LemmaScript\n/g, ""),
        "namespace LS.Option",
        "example : Pure.optVal true = _root_.Option.some 1 := rfl",
        "example : Pure.some 1 = 99 := rfl",
        "end LS.Option",
      ].join("\n"));
      const r5 = spawnSync("lean", [f5], { encoding: "utf8", timeout: 60_000 });
      assert.equal(r5.status, 0, r5.stdout + r5.stderr);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});
