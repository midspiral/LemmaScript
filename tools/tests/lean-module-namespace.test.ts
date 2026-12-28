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

test("#561 P1 invariants: forward/cyclic user calls, _root_.assertGadget, sibling LS.Int.tmod, and _root_ binder hygiene", () => {
  // 1a. Acyclic forward call to user method `pure` orders `pure` before `caller`.
  const fwd = compileLean(
    `
export function caller(): number {
  let r = 0;
  r = pure(4);
  return r;
}
export function pure(x: number): number {
  let y = x + 1;
  return y;
}
`,
    "fwd_pure.ts",
  );
  assert.ok(fwd.def.indexOf("method pure ") < fwd.def.indexOf("method caller "), fwd.def);

  // 1b. Cyclic mutual recursion involving `pure` (methods) and `id` (Pure defs)
  // qualifies the not-yet-emitted callee so Lean rejects it instead of falling back to Prelude.
  const cycMethods = compileLean(
    `
export function pure(x: number): number {
  let r = x + 1;
  if (x > 10) r = caller(x - 1);
  return r;
}
export function caller(x: number): number {
  let r = 0;
  if (x > 0) r = pure(x);
  return r;
}
`,
    "cyc_pure.ts",
  );
  assert.match(cycMethods.def, /_root_\.LS\.cyc_pure\.pure/, cycMethods.def);

  const cycPure = compileLean(
    `
//@ pure
export function id(x: number): number {
  return x > 10 ? caller(x - 1) : x + 1;
}
//@ pure
export function caller(x: number): number {
  return x > 0 ? id(x) : 0;
}
`,
    "cyc_id.ts",
  );
  assert.match(cycPure.types, /_root_\.LS\.cyc_id\.Pure\.id/, cycPure.types);

  // 2. User method named `assertGadget` cannot capture compiler assertions.
  const assertClash = compileLean(
    `
export function assertGadget(p: boolean): void {}
export function boom(): number {
  //@ assert false
  return 0;
}
`,
    "assert_clash.ts",
  );
  assert.match(assertClash.def, /_root_\.assertGadget/, assertClash.def);

  // 3. Dotted intrinsics (Int.tmod, etc.) are unconditionally `_root_.`-qualified so
  // an imported sibling module `LS.Int` declaring `tmod` cannot capture them.
  const intSibling = compileLean(
    `
//@ pure
export function tmod(a: number, b: number): number { return 0; }
`,
    "Int.ts",
  );
  const remClient = compileLean(
    `
//@ pure
export function rem(a: number, b: number): number { return a % b; }
`,
    "rem_client.ts",
  );
  assert.match(remClient.types, /_root_\.Int\.tmod a b/, remClient.types);

  // 4. Source binders, declarations, and module names named `_root_` are shifted
  // bijectively (`_root_'`) so they can never capture `_root_.<intrinsic>`.
  const rootBinder = compileLean(
    `
export interface OptLike { none: number }
export interface Box { Option: OptLike }
//@ pure
export function okNone(_root_: Box, none: number): number | undefined {
  return undefined;
}
//@ pure
export function readRoot(_root_: Box): number {
  return _root_.Option.none;
}
`,
    "_root_.ts",
  );
  assert.match(rootBinder.types, /^namespace LS\._root_'$/m, rootBinder.types);
  assert.match(rootBinder.types, /def okNone \(_root_' : Box\) \(none : Int\) : Option Int :=\n  _root_\.Option\.none/, rootBinder.types);
  assert.match(rootBinder.types, /def readRoot \(_root_' : Box\) : Int :=\n  \(_root_'\.Option\)\.none/, rootBinder.types);

  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const dir = mkdtempSync(join(tmpdir(), "lsc-561-p1-"));
    try {
      // Cyclic `id ↔ caller` fails compilation instead of resolving to `_root_.id`.
      const fCyc = join(dir, "CycId.lean");
      writeFileSync(fCyc, cycPure.types.replace(/import LemmaScript\n/g, ""));
      const rCyc = spawnSync("lean", [fCyc], { encoding: "utf8", timeout: 60_000 });
      assert.notEqual(rCyc.status, 0, `cyclic Pure id must fail compilation:\n${cycPure.types}`);
      assert.match(rCyc.stdout + rCyc.stderr, /Unknown identifier.*_root_\.LS\.cyc_id\.Pure\.id/);

      // Sibling `LS.Int.tmod` in scope cannot capture `_root_.Int.tmod` in `rem_client`.
      const fSib = join(dir, "SibInt.lean");
      writeFileSync(fSib, [
        intSibling.types.replace(/import LemmaScript\n/g, ""),
        remClient.types.replace(/import LemmaScript\n/g, ""),
        "namespace LS.rem_client",
        "example : Pure.rem 5 2 = 1 := rfl",
        "example : Pure.rem (-5) 2 = -1 := rfl",
        "end LS.rem_client",
      ].join("\n"));
      const rSib = spawnSync("lean", [fSib], { encoding: "utf8", timeout: 60_000 });
      assert.equal(rSib.status, 0, rSib.stdout + rSib.stderr);

      // Parameter & module named `_root_` cannot capture `_root_.Option.none`.
      const fRoot = join(dir, "RootBinder.lean");
      writeFileSync(fRoot, [
        rootBinder.types.replace(/import LemmaScript\n/g, ""),
        "namespace LS._root_'",
        "example : Pure.okNone { Option := { none := 7 } } 99 = _root_.Option.none := rfl",
        "example : Pure.readRoot { Option := { none := 7 } } = 7 := rfl",
        "end LS._root_'",
      ].join("\n"));
      const rRoot = spawnSync("lean", [fRoot], { encoding: "utf8", timeout: 60_000 });
      assert.equal(rRoot.status, 0, rRoot.stdout + rRoot.stderr);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});
