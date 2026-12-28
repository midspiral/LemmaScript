import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget, ModuleKind, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compileLean(tsText: string, fileName: string): string {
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
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

test("switch on second string union sharing a variant name uses scrutinee union, not first matching decl", () => {
  const lean = compileLean(`
type A = "skip" | "keep";
type B = "skip" | "stop";

export function useA(a: A): number {
  //@ verify
  return a === "skip" ? 0 : 1;
}

export function switchOnB(t: B): number {
  //@ verify
  //@ ensures t === "skip" ==> \\result === 1
  //@ ensures t === "stop" ==> \\result === 2
  let x = 0;
  switch (t) {
    case "skip":
      x = 1;
      break;
    case "stop":
      x = 2;
      break;
  }
  return x;
}

export function switchOnBWithEmptyArm(t: B): number {
  //@ verify
  //@ ensures t === "skip" ==> \\result === 0
  //@ ensures t === "stop" ==> \\result === 2
  let x = 0;
  switch (t) {
    case "skip":
      break;
    case "stop":
      x = 2;
      break;
  }
  return x;
}
`, "shared_string_union.ts");

  const startB = lean.indexOf("method switchOnB ");
  assert.notEqual(startB, -1, lean);
  const bodyB = lean.slice(startB);
  assert.match(bodyB, /if t = B\.skip then\n\s+x := 1\n\s+else\n\s+x := 2/, bodyB);
  assert.match(bodyB, /if t = B\.skip then\n\s+_root_\.Pure\.pure \(\)\n\s+else\n\s+x := 2/, bodyB);
  assert.doesNotMatch(bodyB, /A\.skip/, bodyB);
});

test("switch on second discriminated union sharing variant names uses scrutinee union", () => {
  const lean = compileLean(`
type UA = { kind: "ok"; v: number } | { kind: "err" };
type UB = { kind: "ok"; w: number } | { kind: "err" };

export function useUA(u: UA): number {
  //@ verify
  return u.kind === "ok" ? u.v : 0;
}

export function switchOnUB(u: UB): number {
  //@ verify
  let x = 0;
  switch (u.kind) {
    case "ok":
      x = u.w;
      break;
    case "err":
      x = -1;
      break;
  }
  return x;
}
`, "shared_discriminated_union.ts");

  const startUB = lean.indexOf("method switchOnUB ");
  assert.notEqual(startUB, -1, lean);
  const bodyUB = lean.slice(startUB);
  assert.doesNotMatch(bodyUB, /UA\./, bodyUB);
  assert.match(bodyUB, /match u with \| \.ok/, bodyUB);
});

test("Option match is not hijacked by a user string union with 'some' / 'none' variants", () => {
  const lean = compileLean(`
type Mode = "some" | "none";

export function useMode(m: Mode): number {
  //@ verify
  return m === "some" ? 1 : 0;
}

export function incOptional(x?: number): number {
  //@ verify
  let n = 0;
  if (x !== undefined) {
    n = x + 1;
  }
  return n;
}
`, "mode_option_collision.ts");

  const startOpt = lean.indexOf("method incOptional ");
  assert.notEqual(startOpt, -1, lean);
  const bodyOpt = lean.slice(startOpt);
  assert.match(bodyOpt, /\(x\)\.isSome = true/, bodyOpt);
  assert.match(bodyOpt, /let _x_val := \(x\)\.get/, bodyOpt);
  assert.doesNotMatch(bodyOpt, /Mode\.some/, bodyOpt);
});

test("Lean emits transitively referenced imported types before the union that uses them (#470)", () => {
  const project = new Project({
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
      module: ModuleKind.NodeNext,
      moduleResolution: ModuleResolutionKind.NodeNext,
    },
    useInMemoryFileSystem: true,
  });
  project.createSourceFile("/topics.ts", `
export type Topic = "pool" | "help";

export type Request =
  | { command: "help"; topic: Topic | undefined }
  | { command: "version" };

export function route(word: string): Request {
  if (word === "help") return { command: "help", topic: "pool" };
  return { command: "version" };
}
`);
  const caller = project.createSourceFile("/topics.test.ts", `
import { route, type Request } from "./topics";

//@ ensures \\result === 1
export function check(): number {
  const r: Request = route("version");
  return 1;
}
`);
  resetLeanModule();
  const { typesFile } = transformModuleLean(narrowModule(resolveModule(extractModule(caller))));
  assert.ok(typesFile);
  const lean = emitLeanFile(peepholeModule(typesFile, "lean"));
  const topicIdx = lean.indexOf("inductive Topic where");
  const reqIdx = lean.indexOf("inductive Request where");
  assert.notEqual(topicIdx, -1, lean);
  assert.notEqual(reqIdx, -1, lean);
  assert.ok(topicIdx < reqIdx, `Expected Topic before Request:\n${lean}`);
});

test("Lean orders type aliases and nullish references before dependent types (#470)", () => {
  resetLeanModule();
  const lean = emitLeanFile({
    comment: "",
    imports: [],
    options: [],
    decls: [
      { kind: "structure", name: "Wrapper", fields: [{ name: "item", type: { kind: "nullish", inner: { kind: "user", name: "Alias" } } }], deriving: ["Repr"] },
      { kind: "type-alias", name: "Alias", target: { kind: "user", name: "Leaf" } },
      { kind: "opaque-type", name: "Leaf" },
    ],
  });
  const leafIdx = lean.indexOf("opaque Leaf : Type");
  const aliasIdx = lean.indexOf("abbrev Alias := Leaf");
  const wrapperIdx = lean.indexOf("structure Wrapper where");
  assert.ok(leafIdx !== -1 && aliasIdx !== -1 && wrapperIdx !== -1, lean);
  assert.ok(leafIdx < aliasIdx && aliasIdx < wrapperIdx, `Expected Leaf < Alias < Wrapper:\n${lean}`);
  assert.doesNotMatch(lean, /deriving Repr/, lean);
});

test("Lean emitter preserves duplicate type declaration names instead of dropping them", () => {
  resetLeanModule();
  const lean = emitLeanFile({
    comment: "",
    imports: [],
    options: [],
    decls: [
      { kind: "opaque-type", name: "Dup" },
      { kind: "type-alias", name: "Dup", target: { kind: "nat" } },
    ],
  });
  assert.match(lean, /opaque Dup : Type/, lean);
  assert.match(lean, /abbrev Dup := Nat/, lean);
});

test("Lean matches fieldless discriminated-union tests, coerces asserts to Prop, and keeps string-union equality (#471)", () => {
  const lean = compileLean(`
type Shape = { kind: "circle"; radius: number } | { kind: "empty" };
type Color = "red" | "blue";

export function isNotEmpty(s: Shape): boolean {
  //@ verify
  return s.kind !== "empty";
}

export function isEmptyOrFlag(s: Shape, flag: boolean): boolean {
  //@ verify
  return s.kind === "empty" || flag;
}

export function assertVariants(s: Shape): number {
  //@ verify
  if (s.kind === "empty") {
    //@ assert s.kind === "empty"
    return 0;
  }
  //@ assert s.kind === "circle"
  return s.radius;
}

export function isRed(c: Color): boolean {
  //@ verify
  return c === "red";
}
`, "fieldless_variant_unit.ts");

  assert.match(lean, /def isNotEmpty \(s : Shape\) : Bool :=\n  \(match s with \| \.empty => false \| _ => true\)/, lean);
  assert.match(lean, /def isEmptyOrFlag \(s : Shape\) \(flag : Bool\) : Bool :=\n  \(match s with \| \.empty => true \| _ => false\) \|\| flag/, lean);
  assert.match(lean, /assertGadget \(\(\(match s with \| \.empty => true \| _ => false\)\) = true\)/, lean);
  assert.match(lean, /assertGadget \(\(\(match s with \| \.circle \.\. => true \| _ => false\)\) = true\)/, lean);
  assert.match(lean, /def isRed \(c : Color\) : Bool :=\n  c = Color\.red/, lean);
});

test("Lean matchDiscriminator handles opaque-tainted inductives, generic type names, and skips applied constructors (#471)", () => {
  resetLeanModule();
  const lean = emitLeanFile({
    comment: "",
    imports: [],
    options: [],
    decls: [
      { kind: "opaque-type", name: "Blob" },
      {
        kind: "inductive",
        name: "Box",
        constructors: [
          { name: "full", fields: [{ name: "blob", type: { kind: "user", name: "Blob" } }] },
          { name: "empty", fields: [] },
        ],
        deriving: ["Repr", "Inhabited", "DecidableEq"],
      },
      {
        kind: "def",
        name: "isEmptyGeneric",
        typeParams: [],
        params: [{ name: "b", type: { kind: "user", name: "Box" } }],
        returnType: { kind: "bool" },
        requires: [],
        ensures: [],
        decreases: null,
        body: {
          kind: "binop",
          op: "=",
          left: { kind: "var", name: "b" },
          right: { kind: "constructor", name: "empty", type: "Box<Blob>", args: [] },
        },
      },
      {
        kind: "def",
        name: "eqApplied",
        typeParams: [],
        params: [{ name: "b", type: { kind: "user", name: "Box" } }, { name: "x", type: { kind: "user", name: "Blob" } }],
        returnType: { kind: "bool" },
        requires: [],
        ensures: [],
        decreases: null,
        body: {
          kind: "binop",
          op: "=",
          left: { kind: "var", name: "b" },
          right: { kind: "constructor", name: "full", type: "Box", args: [{ kind: "var", name: "x" }] },
        },
      },
    ],
  });
  assert.match(lean, /inductive Box where[\s\S]*deriving Inhabited\n/, lean);
  assert.match(lean, /def isEmptyGeneric \(b : Box\) : Bool :=\n  \(match b with \| \.empty => true \| _ => false\)/, lean);
  assert.match(lean, /def eqApplied \(b : Box\) \(x : Blob\) : Bool :=\n  b = Box\.full x/, lean);
});
