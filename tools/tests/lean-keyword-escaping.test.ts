import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileLean(tsText: string, fileName: string): { types: string; def: string } {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(narrowModule(resolveModule(extractModule(sf))));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return {
    types: optTypes ? emitLeanFile(optTypes) : "",
    def: emitLeanFile(optDef),
  };
}

// All Lean 4 keywords reported in #482 (plus previously-listed ones whose
// pure-def `let` binding was unescaped, and additional Mathlib/Lean tokens).
const ISSUE_482_KEYWORDS = [
  "prefix", "infix", "infixl", "infixr", "postfix", "notation", "matches",
  "abbrev", "opaque", "universe", "mutual", "attribute", "local", "scoped",
  "calc", "suffices", "nomatch", "decreasing", "termination_by", "decreasing_by",
  "omit", "include", "initialize", "elab", "macro_rules",
  "nofun", "Type", "Sort", "Prop",
  // Previously in LEAN_KEYWORDS but unescaped in pure-def `let` binders:
  "at", "instance", "deriving",
  // Additional active tokens under `import LemmaScript`:
  "alias", "assert", "rec", "using", "seal", "stacks", "sorry",
];

test("pure-def let bindings and references escape all #482 Lean keywords", () => {
  const fns = ISSUE_482_KEYWORDS.map((kw, i) => `
export function fn_${i}(x: number): number {
  const ${kw} = x + 1;
  return ${kw};
}
`).join("\n");

  const { types, def } = compileLean(fns, "kw-pure-let.ts");
  for (const kw of ISSUE_482_KEYWORDS) {
    assert.match(
      types,
      new RegExp(`let «${kw}» := x \\+ 1\\s+«${kw}»`),
      `pure def should escape both let binder and use of '${kw}'`,
    );
  }
  assert.ok(def.includes("method fn_0"), "def file should emit methods");
});

test("method let-bind, lambda params, quantifiers, decl names, fields, and union ctors escape Lean keywords", () => {
  const { types, def } = compileLean(`
export interface Box {
  prefix: number;
  at: number;
}

export type KwTag = "private" | "until" | "prefix";

export function impureStep(x: number): number {
  //@ verify
  let acc = x;
  acc = acc + 1;
  return acc;
}

export function prefix(at: number, xs: number[]): number {
  //@ verify
  //@ ensures forall(infix: nat, infix < xs.length ==> xs[infix] === xs[infix])
  const ys = xs.map(matches => matches + at);
  const opaque = impureStep(at);
  const b: Box = { prefix: opaque, at: ys.length };
  return b.prefix + b.at;
}

export function callPrefix(xs: number[]): number {
  //@ verify
  return prefix(1, xs);
}

export function tagValue(t: KwTag): number {
  //@ verify
  return t === "private" ? 1 : t === "until" ? 2 : 3;
}
`, "kw-all-positions.ts");

  // Pure/types file: structure fields and decl-modifier ctor escaped; non-modifier ctors stay clean
  assert.ok(types.includes("«prefix» : Int"), `structure field 'prefix' should be escaped:\n${types}`);
  assert.ok(types.includes("«at» : Int"), `structure field 'at' should be escaped:\n${types}`);
  assert.ok(types.includes("| «private» : KwTag"), `decl-modifier ctor 'private' should be escaped:\n${types}`);
  assert.ok(types.includes("| until : KwTag"), `non-modifier ctor 'until' should stay bare:\n${types}`);
  assert.ok(types.includes("| prefix : KwTag"), `non-modifier ctor 'prefix' should stay bare:\n${types}`);

  // Def file: method name, params, quantifier binder, lambda param, let-bind, call site
  assert.ok(def.includes("method «prefix» («at» : Int)"), `method name and param should be escaped:\n${def}`);
  assert.ok(def.includes("∀ «infix» : Nat,"), `quantifier binder should be escaped:\n${def}`);
  assert.ok(def.includes("(fun «matches» => «matches» + «at»)"), `lambda param should be escaped:\n${def}`);
  assert.ok(def.includes("let «opaque» := _t0"), `method local should be escaped:\n${def}`);
  assert.ok(def.includes("«prefix» 1 xs"), `call to keyword-named method should be escaped:\n${def}`);
});

test("extern axiom name, extern type params, and constructor type names escape Lean keywords", () => {
  const { types } = compileLean(`
//@ extern
//@ pure
//@ ensures \\result >= 0
declare function prefix(x: number): number;

//@ extern
//@ pure
declare function identity<prefix>(x: prefix): prefix;

export type alias = "red" | "blue";

export function useExt(x: number, c: alias): number {
  //@ verify
  const y = identity<number>(x);
  return c === "red" ? prefix(y) : 0;
}
`, "kw-extern.ts");

  assert.ok(types.includes("opaque «prefix» (x : Int) : Int"), `extern name should be escaped:\n${types}`);
  assert.ok(types.includes("axiom prefix_spec "), `extern axiom name should be valid Lean ident:\n${types}`);
  assert.ok(!types.includes("«prefix»_spec"), `must not emit invalid «prefix»_spec:\n${types}`);
  assert.ok(types.includes("opaque identity {«prefix» : Type} (x : «prefix») : «prefix»"), `extern type param should be escaped:\n${types}`);
  assert.ok(types.includes("inductive «alias» where"), `keyword-named union type should be escaped:\n${types}`);
  assert.ok(types.includes("«alias».red"), `constructor enclosing type name should be escaped:\n${types}`);
});
