import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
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

test("empty switch case before non-empty default emits pure () instead of falling into default", () => {
  const lean = compileLean(`
type Tag = "a" | "b" | "c";

export function switchEmptyWithDefault(t: Tag): number {
  //@ verify
  //@ ensures t === "a" ==> \\result === 0
  //@ ensures t !== "a" ==> \\result === 1
  let x = 0;
  switch (t) {
    case "a":
      break;
    default:
      x = 1;
      break;
  }
  return x;
}
`, "switch_empty_default.ts");

  assert.match(lean, /if t = Tag\.a then\n\s+_root_\.Pure\.pure \(\)\n\s+else\n\s+x := 1/, lean);
});

test("exhaustive switch keeps empty arm before non-empty final arm", () => {
  const lean = compileLean(`
type Tag = "a" | "b" | "c";

export function switchMiddleEmpty(t: Tag): number {
  //@ verify
  //@ ensures t === "a" ==> \\result === 1
  //@ ensures t === "b" ==> \\result === 0
  //@ ensures t === "c" ==> \\result === 2
  let x = 0;
  switch (t) {
    case "a":
      x = 1;
      break;
    case "b":
      break;
    case "c":
      x = 2;
      break;
  }
  return x;
}
`, "switch_middle_empty.ts");

  assert.match(lean, /if t = Tag\.a then\n\s+x := 1\n\s+else if t = Tag\.b then\n\s+_root_\.Pure\.pure \(\)\n\s+else\n\s+x := 2/, lean);
});

test("discriminated union switch keeps empty arm before non-empty payload arm", () => {
  const lean = compileLean(`
type Shape = { kind: "empty" } | { kind: "box"; w: number };

export function shapeWidth(s: Shape): number {
  //@ verify
  let x = 0;
  switch (s.kind) {
    case "empty":
      break;
    case "box":
      x = s.w;
      break;
  }
  return x;
}
`, "switch_union_empty.ts");

  assert.match(lean, /if \(?match s with \| \.empty => true \| _ => false\)? then\n\s+_root_\.Pure\.pure \(\)\n\s+else/, lean);
});

test("trailing empty arm with no default is still omitted cleanly", () => {
  const lean = compileLean(`
type Tag = "a" | "b";

export function switchTrailingEmpty(t: Tag): number {
  //@ verify
  let x = 0;
  switch (t) {
    case "a":
      x = 1;
      break;
    case "b":
      break;
  }
  return x;
}
`, "switch_trailing_empty.ts");

  assert.match(lean, /if t = Tag\.a then\n\s+x := 1\n\s+return x/, lean);
  assert.doesNotMatch(lean, /pure \(\)/, lean);
});

test("Lean evaluates a checked switch scrutinee once even when every case just breaks", () => {
  const lean = compileLean(`
type Shape = { kind: "a" } | { kind: "b" };

export function validate(v: Shape | undefined): number {
  switch (v!.kind) {
    case "a": break;
    case "b": break;
  }
  return 0;
}
`, "empty_switch.ts");
  // validate(undefined) throws before entering either case.
  assert.equal(lean.match(/\(v\)\.get \(by grind\)/g)?.length, 1, lean);
});

test("Lean runs the switch scrutinee's method even when every case just breaks", () => {
  const lean = compileLean(`
type Shape = { kind: "a" } | { kind: "b" };

export function check(v: Shape): Shape {
  //@ requires v.kind === "a"
  return v;
}

export function validate(v: Shape): number {
  switch (check(v).kind) {
    case "a": break;
    case "b": break;
  }
  return 0;
}
`, "switch_call.ts");
  assert.equal(lean.match(/← check v/g)?.length, 1, lean);
});

test("Lean terminates trailing let/let-bind from empty switches in void methods, if branches, and loops", () => {
  const lean = compileLean(`
type Shape = { kind: "a" } | { kind: "b" };

export function check(v: Shape): Shape {
  //@ requires v.kind === "a"
  return v;
}

export function voidUnwrap(v: Shape | undefined): void {
  switch (v!.kind) {
    case "a": break;
    case "b": break;
  }
}

export function voidCall(v: Shape): void {
  switch (check(v).kind) {
    case "a": break;
    case "b": break;
  }
}

export function branchSwitches(b: boolean, v: Shape | undefined, s: Shape): number {
  if (b) {
    switch (v!.kind) {
      case "a": break;
      case "b": break;
    }
  } else {
    switch (check(s).kind) {
      case "a": break;
      case "b": break;
    }
  }
  return 0;
}

export function loopSwitch(v: Shape | undefined): number {
  let i = 0;
  while (i < 1) {
    //@ invariant 0 <= i && i <= 1
    //@ decreases 1 - i
    i = i + 1;
    switch (v!.kind) {
      case "a": break;
      case "b": break;
    }
  }
  return i;
}

export function earlyExitVoid(b: boolean, v: Shape | undefined): void {
  if (b) return;
  switch (v!.kind) {
    case "a": break;
    case "b": break;
  }
}
`, "trailing_empty_switch.ts");

  assert.match(lean, /method voidUnwrap[\s\S]*?do\n    let _ := \(\(v\)\.get \(by grind\)\)\n    _root_\.Pure\.pure \(\)/, lean);
  assert.match(lean, /method voidCall[\s\S]*?do\n    let _t\d+ ← check v\n    _root_\.Pure\.pure \(\)/, lean);
  assert.match(lean, /if _h\d+ : \(b\) = true then\n      let _ := \(\(v\)\.get \(by grind\)\)\n      _root_\.Pure\.pure \(\)\n    else\n      let _t\d+ ← check s\n      _root_\.Pure\.pure \(\)\n    return 0/, lean);
  assert.match(lean, /i := i \+ 1\n      let _ := \(\(v\)\.get \(by grind\)\)\n      _root_\.Pure\.pure \(\)\n    return i/, lean);
  assert.match(lean, /method earlyExitVoid[\s\S]*?else\n      let _ := \(\(v\)\.get \(by grind\)\)\n      _root_\.Pure\.pure \(\)\n\nend LS\.trailing_empty_switch\n$/, lean);
});

test("Lean omits redundant default on exhaustive switch while still evaluating a checked scrutinee once", () => {
  const lean = compileLean(`
type Shape = { kind: "a"; n: number } | { kind: "b"; m: number };

export function exhaustiveWithDefault(s: Shape): number {
  let t = 0;
  switch (s.kind) {
    case "a": t = s.n; break;
    case "b": t = s.m; break;
    default:
      //@ assert false
  }
  return t;
}

export function exhaustiveEmptyWithDefault(v: Shape | undefined): number {
  switch (v!.kind) {
    case "a": break;
    case "b": break;
    default:
      //@ assert false
  }
  return 0;
}
`, "exhaustive_default.ts");

  assert.doesNotMatch(lean, /assertGadget/, lean);
  assert.equal(lean.match(/\(v\)\.get \(by grind\)/g)?.length, 1, lean);
});
