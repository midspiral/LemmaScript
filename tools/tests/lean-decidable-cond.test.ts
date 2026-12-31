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

function compileLean(source: string, fileName = "repro.ts"): { types: string; def: string } {
  const project = new Project({
    compilerOptions: {
      strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
      module: ModuleKind.NodeNext, moduleResolution: ModuleResolutionKind.NodeNext,
    },
    useInMemoryFileSystem: true,
  });
  const path = fileName.startsWith("/") ? fileName : `/${fileName}`;
  const sf = project.createSourceFile(path, source, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  const { typesFile, defFile } = transformModuleLean(mod);
  resetLeanModule();
  const types = typesFile ? emitLeanFile(peepholeModule(typesFile, "lean")) : "";
  const def = emitLeanFile(peepholeModule(defFile, "lean"));
  return { types, def };
}

test("Lean emits Decidable conditions for compound Option/discriminator narrowing in specs and pure defs (#560)", () => {
  const src = `
type Mode = { kind: "a"; enabled: boolean } | { kind: "b" };
type Flagged = { kind: "x"; enabled: boolean } | { kind: "y"; enabled: boolean };

//@ pure
//@ ensures \\result <==> (a !== undefined && b !== undefined && a === b)
export function bothEqual(a: string | undefined, b: string | undefined): boolean {
  if (a === undefined || b === undefined) return false;
  return a === b;
}

//@ ensures exists(k: nat, k < arr.length && x !== undefined && x === arr[k]) ==> \\result
export function hasMatch(arr: number[], x: number | undefined): boolean {
  if (x === undefined) return false;
  let i = 0;
  while (i < arr.length) {
    //@ invariant 0 <= i && i <= arr.length
    //@ decreases arr.length - i
    if (arr[i] === x) return true;
    i = i + 1;
  }
  return false;
}

//@ ensures \\result >= 0
export function loopInvCompound(n: number, a: string | undefined, b: string | undefined): number {
  let i = 0;
  while (i < n) {
    //@ invariant 0 <= i
    //@ invariant i >= 0 || (a !== undefined && b !== undefined && a === b)
    //@ decreases n - i
    i = i + 1;
  }
  return i;
}

//@ pure
//@ ensures \\result <==> (m.kind === "a" && x !== undefined && x > 0)
export function modePositive(m: Mode, x: number | undefined): boolean {
  return m.kind === "a" && x !== undefined && x > 0;
}

//@ pure
//@ ensures \\result === ((m.kind === "a" && m.enabled && k > 0) ? 1 : 0)
export function unionBoolField(m: Mode, k: number): number {
  return (m.kind === "a" && m.enabled && k > 0) ? 1 : 0;
}

//@ pure
//@ ensures \\result === ((f.enabled && k > 0) ? 1 : 0)
export function unionBoolFieldOnly(f: Flagged, k: number): number {
  return (f.enabled && k > 0) ? 1 : 0;
}

//@ pure
//@ ensures \\result <==> ((flag ? a !== undefined : n > 0) && b !== undefined && b.length > 1)
export function allowed(flag: boolean, a: string | undefined, b: string | undefined, n: number): boolean {
  return (flag ? a !== undefined : n > 0) && b !== undefined && b.length > 1;
}

//@ pure
//@ ensures \\result <==> (a === undefined || b === undefined || a === b)
export function sameIfBoth(a: string | undefined, b: string | undefined): boolean {
  if (a === undefined || b === undefined) return true;
  return a === b;
}

//@ pure
//@ ensures \\result <==> (!(a === undefined) && a === "ok")
export function isOk(a: string | undefined): boolean {
  return !(a === undefined) && a === "ok";
}

//@ pure
//@ ensures \\result <==> ((a !== undefined ? a.length > 0 : false) && b !== undefined && a === b)
export function nonEmptyBoth(a: string | undefined, b: string | undefined): boolean {
  return (a !== undefined ? a.length > 0 : false) && b !== undefined && a === b;
}

//@ pure
//@ ensures \\result <==> ((flag ? a !== undefined : b !== undefined) && a !== undefined && a === "ok")
export function ifAtomBoth(flag: boolean, a: string | undefined, b: string | undefined): boolean {
  return (flag ? a !== undefined : b !== undefined) && a !== undefined && a === "ok";
}

//@ pure
//@ ensures \\result === ((flag ? a !== undefined : n > 0) ? 1 : 0)
export function bareMixedTernary(flag: boolean, a: string | undefined, n: number): number {
  return (flag ? a !== undefined : n > 0) ? 1 : 0;
}

//@ pure
//@ ensures \\result === ((a !== undefined ? a.length > 0 : false) ? 1 : 0)
export function barePropMatch(a: string | undefined): number {
  return (a !== undefined ? a.length > 0 : false) ? 1 : 0;
}

//@ pure
//@ ensures \\result <==> (a !== undefined && a.length > 0 && b !== undefined && a === b)
export function chainedBoth(a: string | undefined, b: string | undefined): boolean {
  return a !== undefined && a.length > 0 && b !== undefined && a === b;
}

//@ pure
//@ ensures \\result === ((k >= 0 && k < arr.length && x !== undefined) ? x : 0)
export function pickMixed(k: number, arr: number[], x: number | undefined): number {
  return (k >= 0 && k < arr.length && x !== undefined) ? x : 0;
}

//@ pure
//@ ensures \\result === ((k >= 0 && k < arr.length && x !== undefined) ? 1 : 0)
export function flagMixed(k: number, arr: number[], x: number | undefined): number {
  return (k >= 0 && k < arr.length && x !== undefined) ? 1 : 0;
}

//@ pure
//@ ensures \\result <==> (((a !== undefined && k > 0) <==> (b !== undefined && n > 0)) && a !== undefined && a === "ok")
export function iffCompound(k: number, n: number, a: string | undefined, b: string | undefined): boolean {
  return ((a !== undefined && k > 0) === (b !== undefined && n > 0)) && a !== undefined && a === "ok";
}

//@ pure
//@ ensures \\result <==> (a !== undefined && a !== null && b !== undefined && a === b)
export function nullishAndOpt(a: string | null | undefined, b: string | undefined): boolean {
  return a !== undefined && a !== null && b !== undefined && a === b;
}
`;

  const { types, def } = compileLean(src, "decidable-cond.ts");

  assert.match(
    def,
    /method bothEqual[\s\S]*?if _h\d+ : \(match a with \| \.some _ => true \| \.none => false\) && \(match b with \| \.some _ => true \| \.none => false\) then/,
    def,
  );
  assert.match(
    def,
    /method hasMatch[\s\S]*?∃ k : Nat, \(if _h\d+ : k < arr\.size && \(match x with \| \.some _ => true \| \.none => false\) then/,
    def,
  );
  assert.match(
    def,
    /method loopInvCompound[\s\S]*?invariant invariant_2: \(\(if _h\d+ : i ≥ 0 then True else \(\(if _h\d+ : \(match a with \| \.some _ => true \| \.none => false\) && \(match b with \| \.some _ => true \| \.none => false\) then/,
    def,
  );
  assert.match(
    def,
    /method iffCompound[\s\S]*?\(\(\(match a with \| \.some _ => true \| \.none => false\) && k > 0\) == \(\(match b with \| \.some _ => true \| \.none => false\) && n > 0\)\) && \(match a with \| \.some _ => true \| \.none => false\)/,
    def,
  );
  assert.match(
    types,
    /def unionBoolField[\s\S]*?if \(match m with \| \.a \.\. => true \| _ => false\) && \(match m with \| \.a _v => _v \| _ => \(_root_\.Inhabited\.default : Bool\)\) && k > 0 then/,
    types,
  );
  assert.match(
    types,
    /def allowed[\s\S]*?if _h\d+ : \(if flag then \(match a with \| \.some _ => true \| \.none => false\) else n > 0\) && \(match b with \| \.some _ => true \| \.none => false\) then/,
    types,
  );

  // When `decide` is shadowed by a user declaration, emitted conditions must not emit bare `decide`.
  const shadowed = compileLean(`
//@ pure
export function decide(x: number): number { return x; }

//@ pure
//@ ensures \\result <==> ((a !== undefined ? a.length > 0 : false) && b !== undefined && a === b)
export function nonEmptyShadow(a: string | undefined, b: string | undefined): boolean {
  return (a !== undefined ? a.length > 0 : false) && b !== undefined && a === b;
}
`, "decide-shadow.ts");
  assert.match(shadowed.def, /method nonEmptyShadow[\s\S]*?ensures ensures_1: \(res ↔ \(if _h0 : \(match a with \| \.some _a_val => _a_val\.length > 0 \| \.none => false\) && \(match b with \| \.some _ => true \| \.none => false\) then/, shadowed.def);

  // When a parameter is named `Bool`, emitIfCond's `: Bool` ascription qualifies `_root_.Bool`.
  const boolShadowed = compileLean(`
//@ pure
export function pick(a: number | undefined, x: number | undefined, Bool: boolean): number {
  return (a !== undefined ? !(x === undefined) : Bool) ? 1 : 0;
}
`, "bool-shadow.ts");
  assert.match(boolShadowed.types, /: _root_\.Bool\)/, boolShadowed.types);

  // When Lean is available, typecheck and prove all emitted definitions and contracts directly.
  const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
  if (leanProbe.status === 0) {
    const dir = mkdtempSync(join(tmpdir(), "lsc-decidable-560-"));
    try {
      const stripped = types.replace(/import LemmaScript(?:\.\w+)?\n/g, "");
      const nullishDef = `
inductive Nullish (α : Type) where
  | undefined : Nullish α
  | null : Nullish α
  | value (val : α) : Nullish α
  deriving Repr, DecidableEq
namespace Nullish
def isUndefined {α : Type} : Nullish α → Bool | .undefined => true | _ => false
def isNull {α : Type} : Nullish α → Bool | .null => true | _ => false
def isValue {α : Type} : Nullish α → Bool | .value _ => true | _ => false
def get {α : Type} : (x : Nullish α) → (x.isValue = true) → α | .value v, _ => v
@[grind] theorem isValue_of_not_null_undef {α : Type} (x : Nullish α) :
    (!x.isUndefined) = true → (!x.isNull) = true → x.isValue = true := by cases x <;> simp [isUndefined, isNull, isValue]
@[grind] theorem isValue_iff {α : Type} (x : Nullish α) :
    x.isValue = true ↔ (x ≠ .undefined ∧ x ≠ .null) := by cases x <;> simp [isValue]
end Nullish
`;
      const ensuresMatches = [...def.matchAll(/method (\w+) (.*?) returns \(res : (.*?)\)\n  ensures ensures_1: \((.*) : Prop\)/g)];
      assert.ok(ensuresMatches.length >= 16, `expected >= 16 methods, got ${ensuresMatches.length}`);
      const examples = ensuresMatches.map(([, name, params, ret, prop]) => {
        if (name === "hasMatch" || name === "loopInvCompound") {
          return `example ${params} (res : ${ret}) : (${prop}) → True := fun _ => trivial`;
        }
        const args = [...params.matchAll(/\((\w+) :/g)].map(m => m[1]).join(" ");
        const bound = prop.replace(/\bres\b/g, `(Pure.${name} ${args})`);
        return `example ${params} : ${bound} := by unfold Pure.${name}; grind`;
      });
      const invMatch = def.match(/method loopInvCompound[\s\S]*?invariant invariant_2: \((.*) : Prop\)/);
      assert.ok(invMatch, `expected loopInvCompound invariant_2 in:\n${def}`);
      examples.push(`example (i : Int) (a b : Option String) : (${invMatch[1]}) → True := fun _ => trivial`);

      const checkFile = join(dir, "Check560.lean");
      writeFileSync(checkFile, `${nullishDef}\n${stripped}\nnamespace LS.«decidable-cond»\n${examples.join("\n")}\nend LS.«decidable-cond»\n`);
      const res = spawnSync("lean", [checkFile], { encoding: "utf8", timeout: 60_000 });
      assert.equal(res.status, 0, res.stdout + res.stderr);

      const shadowFile = join(dir, "Check560Shadow.lean");
      const shadowEns = shadowed.def.match(/method nonEmptyShadow (.*?) returns \(res : Bool\)\n  ensures ensures_1: \((.*) : Prop\)/);
      assert.ok(shadowEns, shadowed.def);
      writeFileSync(
        shadowFile,
        `${shadowed.types.replace(/import LemmaScript\n/g, "")}\nnamespace LS.«decide-shadow»\nexample ${shadowEns[1]} : ${shadowEns[2].replace(/\bres\b/g, "(Pure.nonEmptyShadow a b)")} := by unfold Pure.nonEmptyShadow; grind\nend LS.«decide-shadow»\n`,
      );
      const shadowRes = spawnSync("lean", [shadowFile], { encoding: "utf8", timeout: 60_000 });
      assert.equal(shadowRes.status, 0, shadowRes.stdout + shadowRes.stderr);

      const boolShadowFile = join(dir, "Check560BoolShadow.lean");
      writeFileSync(boolShadowFile, boolShadowed.types.replace(/import LemmaScript\n/g, ""));
      const boolShadowRes = spawnSync("lean", [boolShadowFile], { encoding: "utf8", timeout: 60_000 });
      assert.equal(boolShadowRes.status, 0, boolShadowRes.stdout + boolShadowRes.stderr);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});
