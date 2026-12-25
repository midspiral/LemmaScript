import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join as pathJoin } from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import type { TModule } from "../src/typedir.ts";

function resolveTs(tsText: string, fileName: string): TModule {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  return resolveModule(extractModule(sf));
}

function compileDafny(tsText: string, fileName: string): string {
  const resolved = resolveTs(tsText, fileName);
  const { typesFile, defFile } = transformModuleDafny(narrowModule(resolved));
  const optTypes = typesFile ? peepholeModule(typesFile, "dafny") : null;
  const optDef = peepholeModule(defFile, "dafny");
  return emitDafnyFile({ ...optDef, decls: [...(optTypes?.decls ?? []), ...optDef.decls] }, fileName);
}

function compileLean(tsText: string, fileName: string): string {
  const resolved = resolveTs(tsText, fileName);
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(narrowModule(resolved));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function verifyDafny(dfyText: string): { status: number | null; output: string } {
  const dir = mkdtempSync(pathJoin(tmpdir(), "lsc-pred-hof-"));
  try {
    const file = pathJoin(dir, "repro.dfy");
    writeFileSync(file, dfyText);
    const res = spawnSync("dafny", ["verify", "--standard-libraries", "--verification-time-limit:15", file], {
      encoding: "utf8",
      timeout: 60_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: `${res.stdout ?? ""}\n${res.stderr ?? ""}` };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("predicate HOF callbacks coerce non-boolean and optional/|| return values via ToBoolean in Dafny", () => {
  const verified: [string, string][] = [
    ["every with bool || arr[i + 1]?.startsWith (jsdiff isWin pattern)", String.raw`
    export function allWinLines(lines: string[]): boolean {
      return lines.every((line, i) =>
        line.startsWith("\\") || line.endsWith("\r") || lines[i + 1]?.startsWith("\\")
      );
    }
    //@ ensures \result === true
    export function checkTrue(): boolean {
      return allWinLines(["a\r", "b", "\\ No newline"]);
    }`],
    ["some, filter, find, findLast, findIndex, findLastIndex with truthy/optional returns", String.raw`
    type Item = { flag: boolean; optBool?: boolean; label?: string };
    //@ requires xs.length === 2 && !xs[0].flag && xs[0].optBool === false && !xs[1].flag && xs[1].optBool === true
    //@ ensures \result === true
    export function testSome(xs: Item[]): boolean {
      return xs.some(x => x.flag || x.optBool);
    }
    //@ requires xs.length === 2 && xs[0] === "" && xs[1] === "b"
    //@ ensures \result.length <= 2
    export function testFilter(xs: string[]): string[] {
      return xs.filter(s => s);
    }
    //@ requires xs.length === 2 && xs[0].label === "" && xs[1].label === "hi"
    //@ ensures \result !== undefined
    export function testFind(xs: Item[]): Item | undefined {
      return xs.find(x => x.label);
    }
    //@ requires xs.length === 2 && xs[0].label === "hi" && xs[1].label === undefined
    //@ ensures \result !== undefined
    export function testFindLast(xs: Item[]): Item | undefined {
      return xs.findLast(x => x.label);
    }
    //@ ensures \result === 2
    export function testFindIndex(): number {
      const xs: (number | undefined)[] = [undefined, 0, 7];
      return xs.findIndex(x => x);
    }
    //@ ensures \result === 0
    export function testFindLastIndex(): number {
      const xs: (number | undefined)[] = [5, undefined];
      return xs.findLastIndex(x => x);
    }`],
    ["multi-statement predicate callback coerces every return branch", String.raw`
    type Row = { skip: boolean; name?: string };
    //@ ensures \result === true
    export function testMultiStmt(): boolean {
      const rows: Row[] = [{ skip: true }, { skip: false, name: "ok" }];
      return rows.every(r => {
        if (r.skip) return true;
        return r.name;
      });
    }`],
    ["predicate HOF with nested map leaves inner non-predicate map uncoerced", String.raw`
    type Box = { xs: (number | undefined)[] };
    //@ ensures \result === true
    export function testNestedMap(): boolean {
      const bs: Box[] = [{ xs: [1, undefined] }];
      return bs.every(b => b.xs.map(x => x).length === 2);
    }`],
    ["predicate HOF with opt && opt > 0 coerces LHS optional truthiness", String.raw`
    //@ ensures \result === true
    export function testOptAndInEvery(): boolean {
      const xs: (number | undefined)[] = [1, 2];
      return xs.every(x => x && x > 0);
    }`],
    ["findIndex checks both arms after Array.isArray narrowing and nullish coalescing", String.raw`
    //@ ensures \result === 1
    export function taggedIndex(): number {
      const xs: (number[] | string)[] = ["", [1]];
      return xs.findIndex(x => Array.isArray(x) ? [1] : false);
    }
    //@ ensures \result === 2
    export function fallbackIndex(): number {
      const xs: (number[] | null | undefined)[] = [null, undefined, [1]];
      return xs.findIndex(x => x ?? false);
    }`],
    ["ternary with mixed array/bool arms coerces arms independently", String.raw`
    //@ ensures \result === true
    export function testMixedArmsTrue(): boolean {
      return [1].every(x => x ? [x] : false);
    }`],
  ];

  for (const [label, src] of verified) {
    const dfy = compileDafny(src, "pred_hof.ts");
    const res = verifyDafny(dfy);
    assert.equal(res.status, 0, `${label} should verify:\n${dfy}\n${res.output}`);
  }
});

test("asCondition distributes over && and || even when the outer connective has type bool", () => {
  const verified: [string, string][] = [
    ["if (opt && flag) on Option<record>, Option<number>, Nullish<number>, string, number", String.raw`
    type Rec = { v: number };
    //@ ensures \result === 1
    export function recOptAnd(r: Rec | undefined, flag: boolean): number {
      //@ requires r !== undefined && flag
      if (r && flag) return 1;
      return 0;
    }
    //@ ensures \result === 0
    export function numOptZeroAnd(flag: boolean): number {
      const n: number | undefined = 0;
      if (n && flag) return 1;
      return 0;
    }
    //@ ensures \result === 0
    export function nullishZeroAnd(flag: boolean): number {
      const n: number | null | undefined = 0;
      if (n && flag) return 1;
      return 0;
    }
    //@ ensures \result === 0
    export function strEmptyAnd(flag: boolean): number {
      const s = "";
      if (s && flag) return 1;
      return 0;
    }`],
    ["while (opt && flag) and ternary (opt && flag ? 1 : 0)", String.raw`
    //@ requires x === undefined
    //@ ensures \result === 0
    export function ternaryOptAnd(x: number | undefined, flag: boolean): number {
      return (x && flag) ? 1 : 0;
    }
    //@ ensures \result === 2
    export function whileNumAnd(flag: boolean): number {
      //@ requires flag
      let n = 2;
      let count = 0;
      while (n && flag) {
        //@ invariant 0 <= n && n <= 2 && count === 2 - n
        //@ decreases n
        n = n - 1;
        count = count + 1;
      }
      return count;
    }`],
    ["optBool || flag in if condition", String.raw`
    //@ ensures \result === 1
    export function optBoolOrFlag(b: boolean | undefined, flag: boolean): number {
      //@ requires flag
      if (b || flag) return 1;
      return 0;
    }`],
  ];

  for (const [label, src] of verified) {
    const dfy = compileDafny(src, "cond_truthiness.ts");
    const res = verifyDafny(dfy);
    assert.equal(res.status, 0, `${label} should verify:\n${dfy}\n${res.output}`);
  }
});

test("soundness: falsy values inside predicate HOFs and &&/|| conditions reject false postconditions", () => {
  const rejected: [string, string][] = [
    ["Some(0) is falsy in every", String.raw`
    //@ ensures \result === true
    export function f(): boolean {
      const xs: (number | undefined)[] = [0];
      return xs.every(x => x);
    }`],
    ["empty string is falsy in some", String.raw`
    //@ ensures \result === true
    export function f(): boolean {
      const xs: string[] = [""];
      return xs.some(s => s);
    }`],
    ["Some(false) is falsy in every", String.raw`
    //@ ensures \result === true
    export function f(): boolean {
      const xs: (boolean | undefined)[] = [false];
      return xs.every(b => b);
    }`],
    ["OOB optional chain in every evaluates to falsy", String.raw`
    //@ ensures \result === true
    export function f(): boolean {
      const lines: string[] = ["a", "b"];
      return lines.every((line, i) =>
        line.startsWith("\\") || line.endsWith("\r") || lines[i + 1]?.startsWith("\\")
      );
    }`],
    ["Option<number> containing 0 is falsy in if (n && flag)", String.raw`
    //@ ensures \result === 1
    export function f(flag: boolean): number {
      //@ requires flag
      const n: number | undefined = 0;
      if (n && flag) return 1;
      return 0;
    }`],
    ["opt && opt > 0 rejects 0 in every", String.raw`
    //@ ensures \result === true
    export function f(): boolean {
      const xs: (number | undefined)[] = [1, 0, 2];
      return xs.every(x => x && x > 0);
    }`],
    ["OOB array index rows[i + 1] in every must not fold to true", String.raw`
    //@ ensures \result === true
    export function nextRow(): boolean {
      const rows: number[][] = [[1]];
      return rows.every((_, i) => rows[i + 1]);
    }`],
    ["OOB array index rows[1] in && guard must not fold to true", String.raw`
    //@ ensures \result === true
    export function guardedRow(): boolean {
      const rows: number[][] = [[1]];
      const flag = true;
      if (rows[1] && flag) return true;
      return false;
    }`],
    ["mixed-arm ternary x ? [x] : false must not fold to true", String.raw`
    //@ ensures \result === true
    export function mixedArms(): boolean {
      return [0].every(x => x ? [x] : false);
    }`],
    ["mixed-arm someMatch x !== undefined ? [x] : false must not fold to true", String.raw`
    //@ ensures \result === true
    export function mixedSomeMatch(): boolean {
      const xs: (number | undefined)[] = [undefined];
      return xs.every(x => x !== undefined ? [x] : false);
    }`],
    ["Array.isArray ternary tagMatch must not fold to true", String.raw`
    //@ ensures \result === true
    export function taggedFalse(): boolean {
      const xs: (number[] | string)[] = [""];
      return xs.every(x => Array.isArray(x) ? [1] : false);
    }`],
    ["Nullish<array> ?? false must not fold to true", String.raw`
    //@ ensures \result === true
    export function nullishFalse(): boolean {
      const xs: (number[] | null | undefined)[] = [null];
      return xs.every(x => x ?? false);
    }`],
  ];

  for (const [label, src] of rejected) {
    const dfy = compileDafny(src, "soundness.ts");
    const res = verifyDafny(dfy);
    assert.notEqual(res.status, 0, `${label} must fail verification:\n${dfy}\n${res.output}`);
  }
});

test("Lean backend emits Bool-typed predicate HOF callbacks and &&/|| conditions", () => {
  const src = String.raw`
  type Item = { flag: boolean; opt?: boolean };
  export function allOk(items: Item[]): boolean {
    return items.every((item, i) =>
      item.flag || items[i + 1]?.flag
    );
  }
  export function optAndFlag(x: number | undefined, flag: boolean): number {
    if (x && flag) return 1;
    return 0;
  }`;
  const lean = compileLean(src, "lean_pred_hof.ts");
  assert.match(lean, /match[\s\S]*\|\s*\.some\b[\s\S]*\|\s*\.none\s*=>\s*false/, `expected Option truthiness match in Lean:\n${lean}`);
  assert.doesNotMatch(lean, /\|\|\s*\(if\b[^)]*Option\.some/, `Option must not appear bare on || RHS in Lean:\n${lean}`);
});
