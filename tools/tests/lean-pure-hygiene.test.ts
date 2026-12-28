import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { setUserNames } from "../src/names.ts";
import type { Module } from "../src/ir.ts";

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

test("#582: qualifies toString, some, and none when shadowed by Pure defs or user names", () => {
  const { types } = compileLean(`
type Wrapped = { value?: number };

//@ pure
export function toString(x: number): string {
  return x === 0 ? "a" : "b";
}

//@ pure
export function render(n: number): string {
  return \`\${n}\`;
}

//@ pure
export function some(x: number): number | undefined {
  return x === 0 ? undefined : x + 1;
}

//@ pure
export function wrap(n: number): Wrapped {
  return { value: n };
}

//@ pure
export function none(): number | undefined {
  return 1;
}

//@ pure
export function emptyWrap(): Wrapped {
  return { value: undefined };
}

//@ pure
export function lookupUndef(m: Map<string, number | undefined>, k: string): number | undefined {
  return m.get(k);
}

//@ pure
export function lookupNull(m: Map<string, number | null>, k: string): number | null | undefined {
  return m.get(k);
}

//@ pure
export function lookupNullish(m: Map<string, number | null | undefined>, k: string): number | null | undefined {
  return m.get(k);
}
`, "intrinsic-capture.ts");

  assert.match(types, /def render \(n : Int\) : String :=\n  "" \+\+ _root_\.ToString\.toString n/, types);
  assert.match(types, /def some \(x : Int\) : Option Int :=\n  if x = 0 then\n    (?:_root_\.)?Option\.none\n  else\n    (?:_root_\.)?Option\.some \(x \+ 1\)/, types);
  assert.match(types, /def wrap \(n : Int\) : Wrapped :=\n  \{ value := _root_\.Option\.some n \}/, types);
  assert.match(types, /def none\s+: Option Int :=\n  _root_\.Option\.some 1/, types);
  assert.match(types, /def emptyWrap\s+: Wrapped :=\n  \{ value := _root_\.Option\.none \}/, types);
  assert.ok(types.includes("| _root_.Option.some _mv => _mv | _root_.Option.none => _root_.Option.none"), types);
  assert.ok(types.includes("| _root_.Option.some (_root_.Option.some _mv) => _root_.Nullish.value _mv | _root_.Option.some _root_.Option.none => _root_.Nullish.null | _root_.Option.none => _root_.Nullish.undefined"), types);
  assert.ok(types.includes("| _root_.Option.some _mv => _mv | _root_.Option.none => _root_.Nullish.undefined"), types);
});

test("#582: qualifies decide when shadowed by a Pure def", () => {
  const { types } = compileLean(`
//@ pure
export function decide(x: number): boolean {
  return x > 0;
}

//@ pure
export function hasPositive(x: number | undefined): boolean {
  return x !== undefined && x > 0;
}
`, "decide-capture.ts");

  assert.match(types, /_root_\.Decidable\.decide/, types);
});

test("#582: leaves generated Lean unchanged when no user name collides with intrinsics", () => {
  const { types } = compileLean(`
type Wrapped = { value?: number };

//@ pure
export function render(n: number): string {
  return \`\${n}\`;
}

//@ pure
export function wrap(n: number): Wrapped {
  return { value: n };
}

//@ pure
export function emptyWrap(): Wrapped {
  return { value: undefined };
}
`, "no-intrinsic-collision.ts");

  assert.doesNotMatch(types, /_root_\.ToString\.toString/, types);
  assert.doesNotMatch(types, /_root_\.Option\.(some|none)/, types);
  assert.match(types, /toString n/, types);
  assert.match(types, /value := some n/, types);
  assert.match(types, /value := none/, types);
});

test("#583: parameter, local const, and lambda binders do not create fake Pure dependency cycles", () => {
  const { types } = compileLean(`
//@ pure
export function bonus(score: number): number {
  return score + 1;
}

//@ pure
export function score(n: number): number {
  return bonus(n);
}

//@ pure
export function viaLocal(n: number): number {
  const total = n + 1;
  return total;
}

//@ pure
export function total(n: number): number {
  return viaLocal(n);
}

//@ pure
export function viaLambda(xs: number[]): number[] {
  return xs.map(doubleAll => doubleAll + 1);
}

//@ pure
export function doubleAll(xs: number[]): number[] {
  return viaLambda(xs);
}
`, "pure-dep-binders.ts");

  assert.ok(types.indexOf("def bonus ") < types.indexOf("def score "), `bonus must precede score:\n${types}`);
  assert.ok(types.indexOf("def viaLocal ") < types.indexOf("def total "), `viaLocal must precede total:\n${types}`);
  assert.ok(types.indexOf("def viaLambda ") < types.indexOf("def doubleAll "), `viaLambda must precede doubleAll:\n${types}`);
});

test("#583: reversed source order still orders callee before caller when callee binds caller's name", () => {
  const { types } = compileLean(`
//@ pure
export function score(n: number): number {
  return bonus(n);
}

//@ pure
export function bonus(score: number): number {
  return score + 1;
}
`, "pure-dep-reversed.ts");

  assert.ok(types.indexOf("def bonus ") < types.indexOf("def score "), `bonus must precede score:\n${types}`);
});

test("#583: IR-level declFreeRefs handles Pure.x with shadowed param, ctorOf, match/forall/let RHS, and unemitted def specs", () => {
  setUserNames(new Set());
  resetLeanModule();
  const mod: Module = {
    comment: "",
    imports: [],
    options: [],
    decls: [
      {
        kind: "inductive",
        name: "Box",
        constructors: [{ name: "make", fields: [{ name: "v", type: { kind: "int" } }] }],
        deriving: ["Repr", "Inhabited", "DecidableEq"],
      },
      {
        kind: "namespace",
        name: "Pure",
        decls: [
          // 1. Caller declared before `s`, has param `s`, calls qualified `Pure.s`:
          //    `s` must still precede `caller`!
          {
            kind: "def",
            name: "caller",
            typeParams: [],
            params: [{ name: "s", type: { kind: "int" } }],
            returnType: { kind: "int" },
            requires: [],
            ensures: [],
            decreases: null,
            body: { kind: "app", fn: "Pure.s", args: [{ kind: "var", name: "s" }] },
          },
          {
            kind: "def",
            name: "s",
            typeParams: [],
            params: [{ name: "x", type: { kind: "int" } }],
            returnType: { kind: "int" },
            requires: [],
            ensures: [],
            decreases: null,
            body: { kind: "var", name: "x" },
          },
          // 2. `wrapBox` constructs `Box.make` (ctorOf: "Box") and has unemitted
          //    ensures mentioning `make`; `make` calls `wrapBox`. Neither should
          //    create a fake cycle — `wrapBox` must precede `make`.
          {
            kind: "def",
            name: "make",
            typeParams: [],
            params: [{ name: "n", type: { kind: "int" } }],
            returnType: { kind: "user", name: "Box" },
            requires: [],
            ensures: [],
            decreases: null,
            body: { kind: "app", fn: "wrapBox", args: [{ kind: "var", name: "n" }] },
          },
          {
            kind: "def",
            name: "wrapBox",
            typeParams: [],
            params: [{ name: "n", type: { kind: "int" } }],
            returnType: { kind: "user", name: "Box" },
            requires: [],
            ensures: [{ kind: "binop", op: "=", left: { kind: "var", name: "\\result" }, right: { kind: "app", fn: "make", args: [{ kind: "var", name: "n" }] } }],
            decreases: null,
            body: { kind: "app", fn: "make", ctorOf: "Box", args: [{ kind: "var", name: "n" }] },
          },
          // 3. `letVal` binds `let target := target n; target` — RHS references
          //    sibling `target` before the binder shadows it, so `target` must precede `letVal`.
          {
            kind: "def",
            name: "letVal",
            typeParams: [],
            params: [{ name: "n", type: { kind: "int" } }],
            returnType: { kind: "int" },
            requires: [],
            ensures: [],
            decreases: null,
            body: {
              kind: "let",
              name: "target",
              value: { kind: "app", fn: "target", args: [{ kind: "var", name: "n" }] },
              body: { kind: "var", name: "target" },
            },
          },
          {
            kind: "def",
            name: "target",
            typeParams: [],
            params: [{ name: "n", type: { kind: "int" } }],
            returnType: { kind: "int" },
            requires: [],
            ensures: [],
            decreases: null,
            body: {
              kind: "match",
              scrutinee: { kind: "app", fn: "Some", args: [{ kind: "var", name: "n" }], intrinsic: true },
              arms: [
                { pattern: { kind: "ctor", ctor: "some", binders: ["letVal"] }, body: { kind: "var", name: "letVal" } },
                { pattern: { kind: "ctor", ctor: "none", binders: [] }, body: { kind: "num", value: 0 } },
              ],
            },
          },
          // 4. Standalone emitLeanFile without extractModule still protects `Pure.some`
          {
            kind: "def",
            name: "some",
            typeParams: [],
            params: [{ name: "x", type: { kind: "int" } }],
            returnType: { kind: "optional", inner: { kind: "int" } },
            requires: [],
            ensures: [],
            decreases: null,
            body: { kind: "app", fn: "Some", args: [{ kind: "var", name: "x" }], intrinsic: true },
          },
        ],
      },
      // 5. Extern ordering ignores forall/exists binders matching sibling extern names
      {
        kind: "extern",
        name: "extB",
        typeParams: [],
        params: [{ name: "n", type: { kind: "int" } }],
        returnType: { kind: "int" },
        requires: [],
        ensures: [{ kind: "binop", op: "=", left: { kind: "app", fn: "extB", args: [{ kind: "var", name: "n" }] }, right: { kind: "app", fn: "extA", args: [{ kind: "var", name: "n" }] } }],
        impure: false,
      },
      {
        kind: "extern",
        name: "extA",
        typeParams: [],
        params: [{ name: "n", type: { kind: "int" } }],
        returnType: { kind: "int" },
        requires: [{ kind: "forall", var: "extB", type: { kind: "int" }, body: { kind: "binop", op: "=", left: { kind: "var", name: "extB" }, right: { kind: "var", name: "extB" } } }],
        ensures: [],
        impure: false,
      },
    ],
  };

  const out = emitLeanFile(mod);
  assert.ok(out.indexOf("def s ") < out.indexOf("def caller "), `s must precede caller:\n${out}`);
  assert.ok(out.indexOf("def wrapBox ") < out.indexOf("def make "), `wrapBox must precede make:\n${out}`);
  assert.ok(out.indexOf("def target ") < out.indexOf("def letVal "), `target must precede letVal:\n${out}`);
  assert.ok(out.indexOf("opaque extA ") < out.indexOf("opaque extB "), `extA must precede extB:\n${out}`);
  assert.match(out, /def some \(x : Int\) : Option Int :=\n  _root_\.Option\.some x/, out);
});

test("non-binding member names (arr.some, record fields, union tags) do not force _root_.Option.some qualification", () => {
  const { types, def } = compileLean(`
type Mode = "none" | "some";
type Info = { none: number; toString: string };

//@ pure
export function hasPos(xs: number[]): boolean {
  return xs.some(x => x > 0);
}

//@ pure
export function wrapInfo(m: Mode, info: Info, n: number): { value?: number; label: string } {
  return { value: m === "none" ? undefined : info.none, label: \`\${n}\` };
}

export function firstPos(xs: number[]): number {
  let i = 0;
  while (i < xs.length) {
    //@ done_with true
    if (xs[i] > 0) return xs[i];
    i = i + 1;
  }
  return -1;
}
`, "no-false-positive-some.ts");

  assert.doesNotMatch(types, /_root_\.ToString\.toString/, types);
  assert.doesNotMatch(def, /_root_\.Option\.some/, def);
  assert.match(def, /_loopRet := some xs\[i\.toNat\]!/, def);
});

test("user callbacks and functions named ToString or Some are not hijacked as Lean intrinsics", () => {
  const { types } = compileLean(`
type Wrapped = { value?: number };

//@ pure
export function go(toString: (n: number) => string): string {
  const ToString = toString;
  return ToString(4) + \`\${4}\`;
}

//@ pure
export function Some(n: number): number {
  const w = wrap(n);
  return w.value === undefined ? 0 : w.value;
}

//@ pure
export function wrap(n: number): Wrapped {
  return { value: n };
}

//@ pure
export function callSome(n: number): number {
  return Some(n);
}
`, "user-intrinsic-names.ts");

  // User callback `ToString(4)` stays `ToString 4`, while template `${4}` qualifies `_root_.ToString.toString 4`
  assert.match(types, /ToString 4 \+\+ "" \+\+ _root_\.ToString\.toString 4/, types);
  // Synthetic `Some` inside `wrap` (`{ value := some n }`) does not create a fake dependency cycle with user `def Some`
  assert.match(types, /def wrap \(n : Int\) : Wrapped :=\n  \{ value := some n \}/, types);
  assert.ok(types.indexOf("def wrap ") < types.indexOf("def Some "), `wrap must precede Some:\n${types}`);
  assert.ok(types.indexOf("def Some ") < types.indexOf("def callSome "), `Some must precede callSome:\n${types}`);
  assert.match(types, /def callSome \(n : Int\) : Int :=\n  Some n/, types);
});

test("deferred extern axioms referencing Pure.* do not constrain pre-Pure opaque ordering", () => {
  for (const reversed of [false, true]) {
    const extA = `
//@ extern
//@ pure
//@ ensures \\result === p(x) + b(x)
declare function a(x: number): number;`;
    const extB = `
//@ extern
//@ pure
//@ ensures \\result === a(x)
declare function b(x: number): number;`;
    const { types } = compileLean(`
${reversed ? extB + "\n" + extA : extA + "\n" + extB}

//@ pure
export function p(x: number): number {
  return x + 1;
}

export function useBoth(x: number): number {
  return a(x) + b(x);
}
`, `deferred-extern-order-${reversed}.ts`);

    assert.ok(types.indexOf("opaque a ") < types.indexOf("axiom b_spec "), `opaque a must precede b_spec:\n${types}`);
    assert.ok(types.indexOf("end Pure") < types.indexOf("axiom a_spec "), `a_spec must be deferred after end Pure:\n${types}`);
  }
});

test("annotation-only quantifier binders named False or True trigger _root_.False / _root_.True qualification", () => {
  const { def } = compileLean(`
//@ ensures forall(False: boolean, (opt !== undefined && opt > 0) || !False)
//@ ensures forall(True: boolean, (opt === undefined || (opt > 0 && opt < 10)) && True)
export function check(opt: number | undefined): number {
  return 0;
}
`, "quantifier-false-true.ts");

  assert.match(def, /else _root_\.False/, def);
  assert.match(def, /then _root_\.True else/, def);
});

test("checked-reads does not erase user function calls named Some on narrowed optionals", () => {
  const { types } = compileLean(`
//@ pure
export function Some(n: number): number | undefined {
  return n + 1;
}

//@ pure
export function go(x: number | undefined): boolean {
  return x !== undefined && Some(x) === Some(1);
}
`, "checked-reads-user-some.ts");

  // Both calls must invoke user `Some`, never erasing `Some(x)` to `x`
  assert.match(types, /Some \(\(x\)\.get \(by grind\)\) = Some 1/, types);
});

test("non-deferred generic extern axiom binds type parameters explicitly when a top-level decl shares the name", () => {
  const { types } = compileLean(`
//@ extern
//@ pure
//@ ensures \\result === p(x)
declare function T(x: number): number;

//@ extern
//@ pure
//@ ensures \\result >= 0
declare function weight<T>(x: T): number;

//@ pure
export function p(x: number): number {
  return x + 1;
}

export function useAll(x: number): number {
  return T(x) + weight<number>(x);
}
`, "generic-extern-axiom-capture.ts");

  assert.match(types, /@\[grind\] axiom weight_spec \{T : Type\} \(x : T\) :/, types);
});
