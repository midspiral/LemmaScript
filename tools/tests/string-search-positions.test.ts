import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { Project, ScriptTarget } from "ts-morph";
import { includesAt, startsAt, endsAt, positionedPredicates,
  clampedPredicates, emptyNeedlePastEnd } from "../fixtures/string-search-positions.ts";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";
import { resolveOptions } from "../src/config.ts";

function sourceModule(text?: string) {
  const project = new Project({ compilerOptions: { strict: true,
    target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true } });
  const source = text === undefined
    ? project.addSourceFileAtPath(fileURLToPath(new URL("../fixtures/string-search-positions.ts", import.meta.url)))
    : project.createSourceFile("search.ts", text);
  assert.deepEqual(project.getPreEmitDiagnostics(), [], "regressions must be valid TypeScript");
  return narrowModule(resolveModule(extractModule(source)));
}

test("source search predicates distinguish positions and clamp integer bounds", () => {
  assert.equal(positionedPredicates(), true);
  assert.equal(clampedPredicates(), true);
  assert.equal(emptyNeedlePastEnd(), 3);
  for (const text of ["", "abc", "aba"]) {
    for (const needle of ["", "a", "b", "abc", "abcd"]) {
      for (const position of [-10, -1, 0, 1, 2, 3, 10]) {
        assert.equal(includesAt(text, needle, position), text.indexOf(needle, position) >= 0);
        const bound = Math.max(0, Math.min(position, text.length));
        assert.equal(startsAt(text, needle, position), text.slice(bound).startsWith(needle));
        assert.equal(endsAt(text, needle, position), text.slice(0, bound).endsWith(needle));
      }
    }
  }
});

for (const profile of ["legacy-scalar", "javascript-utf16"] as const) {
  test(`Dafny preserves each string search position in ${profile} mode`, () => {
    const { typesFile, defFile } = transformModuleDafny(sourceModule());
    const output = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] },
      "search.ts", resolveOptions({ "string-semantics": profile, "dafny-library": "local" }, "test"));
    assert.match(output, /StringIndexOfFrom\(text, needle, StringSearchPosition\(text, position\)\)/);
    assert.match(output, /StringStartsWithAt\(text, needle, position\)/);
    assert.match(output, /StringEndsWithAt\(text, needle, position\)/);
    assert.match(output, /StringIndexOfFrom\("abc", "", StringSearchPosition\("abc", 10\)\)/);
  });
}

test("Lean emits indexOf with position through JSString (#480)", () => {
  const mod = sourceModule(`
    export function nextAt(s: string, c: string, from: number): number {
      return s.indexOf(c, from);
    }
    export function nextNeg(s: string): number {
      return s.indexOf("a", -1);
    }
    export function optScan(s: string | undefined, c: string, from: number): number | undefined {
      return s?.indexOf(c, from);
    }
  `);
  // Builtin registry resolves return type as int (not unknown) through optional chains too.
  const optScanRet = mod.functions.find(f => f.name === "optScan")!.body[0];
  assert.equal(optScanRet.kind, "return");
  if (optScanRet.kind === "return") assert.deepEqual(optScanRet.value.ty, { kind: "optional", inner: { kind: "int" } });

  const { typesFile, defFile } = transformModuleLean(mod);
  resetLeanModule();
  const typesOut = typesFile ? emitLeanFile(typesFile) : "";
  const defOut = emitLeanFile(defFile);
  assert.match(typesOut, /import LemmaScript\.JSString/, typesOut);
  assert.match(typesOut, /JSString\.indexOfFrom s c «from»/, typesOut);
  assert.match(typesOut, /JSString\.indexOfFrom s "a" \(-1\)/, typesOut);
  assert.doesNotMatch(typesOut, /Unknown/, typesOut);
  assert.match(defOut, /Pure\.nextAt s c «from»/, defOut);
});

test("Lean emits charCodeAt through JSString and resolves optional-chain typing (#480)", () => {
  const mod = sourceModule(`
    export function codeAt(s: string, i: number): number {
      return s.charCodeAt(i);
    }
    export function codeNeg(s: string): number {
      return s.charCodeAt(-1);
    }
    export function optCode(s: string | undefined, i: number): number | undefined {
      return s?.charCodeAt(i);
    }
    export function shadowed(JSString: number, s: string, i: number): number {
      return JSString + s.charCodeAt(i);
    }
  `);
  const optCodeRet = mod.functions.find(f => f.name === "optCode")!.body[0];
  assert.equal(optCodeRet.kind, "return");
  if (optCodeRet.kind === "return") assert.deepEqual(optCodeRet.value.ty, { kind: "optional", inner: { kind: "int" } });

  const { typesFile, defFile } = transformModuleLean(mod);
  resetLeanModule();
  const typesOut = typesFile ? emitLeanFile(typesFile) : "";
  const defOut = emitLeanFile(defFile);
  assert.match(typesOut, /import LemmaScript\.JSString/, typesOut);
  assert.match(typesOut, /JSString\.charCodeAt s i/, typesOut);
  assert.match(typesOut, /JSString\.charCodeAt s \(-1\)/, typesOut);
  assert.match(typesOut, /_root_\.JSString\.charCodeAt s i/, typesOut);
  assert.doesNotMatch(typesOut, /Unknown/, typesOut);
  assert.match(defOut, /Pure\.codeAt s i/, defOut);

  // Wrong-arity charCodeAt in specs is rejected cleanly.
  for (const spec of ["s.charCodeAt() === 0", "s.charCodeAt(0, 1) === 0"]) {
    const bad = sourceModule(`
      //@ ensures ${spec}
      export function bad(s: string): boolean { return true; }
    `);
    const { typesFile: bt, defFile: bd } = transformModuleLean(bad);
    resetLeanModule();
    assert.throws(() => emitLeanFile({ ...bd, decls: [...(bt?.decls ?? []), ...bd.decls] }),
      /Lean string\.charCodeAt expects 1 argument/);
  }
});

test("Lean still refuses unsupported string search methods", () => {
  for (const snippet of [
    'export function f(s: string, p: number): boolean { return s.includes("a", p); }',
    'export function f(s: string, p: number): boolean { return s.startsWith("a", p); }',
    'export function f(s: string, p: number): number { return s.lastIndexOf("a", p); }',
  ]) {
    const { typesFile, defFile } = transformModuleLean(sourceModule(snippet));
    resetLeanModule();
    assert.throws(() => emitLeanFile({ ...defFile,
      decls: [...(typesFile?.decls ?? []), ...defFile.decls] }), /Unsupported Lean method call/);
  }
});

const leanProbe = spawnSync("lean", ["--version"], { encoding: "utf8", timeout: 10_000 });
test("Lean JSString.indexOfFrom and charCodeAt match JS and keep out-of-bounds opaque (#480)",
  { skip: leanProbe.status !== 0 }, () => {
  const mod = sourceModule(`
    export function nextAt(s: string, c: string, from: number): number {
      return s.indexOf(c, from);
    }
    export function optScan(s: string | undefined, c: string, from: number): number | undefined {
      return s?.indexOf(c, from);
    }
    export function codeAt(s: string, i: number): number {
      return s.charCodeAt(i);
    }
    export function codeAtNat(s: string, i: number): number {
      //@ type i nat
      return s.charCodeAt(i);
    }
    export function optCode(s: string | undefined, i: number): number | undefined {
      return s?.charCodeAt(i);
    }
    export function shadowed(JSString: number, s: string, i: number): number {
      return JSString + s.charCodeAt(i);
    }
  `);
  const { typesFile, defFile } = transformModuleLean(mod);
  resetLeanModule();
  const pureOut = emitLeanFile({ comment: "", imports: [], options: [],
    decls: [...(typesFile?.decls ?? []), ...defFile.decls].filter(d => d.kind === "namespace") });

  const indexOfCases: string[] = [];
  for (const text of ["", "abc", "aba", "aabb"]) {
    for (const needle of ["", "a", "b", "ab", "abc", "abcd"]) {
      for (const position of [-10, -1, 0, 1, 2, 3, 4, 10]) {
        const expected = text.indexOf(needle, position);
        const posLit = position < 0 ? `(${position})` : `${position}`;
        const expLit = expected < 0 ? `(${expected})` : `${expected}`;
        indexOfCases.push(
          `example : Pure.nextAt ${JSON.stringify(text)} ${JSON.stringify(needle)} ${posLit} = ${expLit} := by decide`,
        );
      }
    }
  }

  const charCodeCases: string[] = [];
  for (const text of ["a", "abc", "AZ09", "\n\t\\\"", "é"]) {
    for (let i = 0; i < text.length; i++) {
      const expected = text.charCodeAt(i);
      charCodeCases.push(
        `example : Pure.codeAt ${JSON.stringify(text)} ${i} = ${expected} := by decide`,
        `example : Pure.codeAtNat ${JSON.stringify(text)} ${i} = ${expected} := by decide`,
      );
    }
  }

  const dir = mkdtempSync(join(tmpdir(), "lsc-string-search-lean-"));
  try {
    mkdirSync(join(dir, "LemmaScript"));
    writeFileSync(join(dir, "LemmaScript", "JSString.lean"),
      readFileSync(new URL("../../LemmaScript/JSString.lean", import.meta.url)));
    const env = { ...process.env, LEAN_PATH: dir };
    const helper = spawnSync("lean", ["--root", dir, "-o", join(dir, "LemmaScript", "JSString.olean"),
      join(dir, "LemmaScript", "JSString.lean")], { env, encoding: "utf8", timeout: 30_000 });
    assert.ifError(helper.error);
    assert.equal(helper.status, 0, helper.stdout + helper.stderr);
    const path = join(dir, "Search.lean");
    writeFileSync(path, pureOut + "\n" + indexOfCases.join("\n") + "\n" + charCodeCases.join("\n") + `
example : Pure.nextAt "😀a😀" "😀" 1 = 2 := by decide
example : Pure.optScan none "a" 0 = none := by decide
example : Pure.optScan (some "aba") "a" 1 = some 2 := by decide
example : Pure.codeAt "😀a" 0 = 128512 := by decide
example : Pure.codeAt "😀a" 1 = 97 := by decide
example : Pure.optCode none 0 = none := by decide
example : Pure.optCode (some "abc") 1 = some 98 := by decide
example : Pure.shadowed 10 "a" 0 = 107 := by decide
`);
    const result = spawnSync("lean", ["--root", dir, path], { env, encoding: "utf8", timeout: 30_000 });
    assert.ifError(result.error);
    assert.equal(result.status, 0, result.stdout + result.stderr);

    // Soundness: out-of-bounds charCodeAt is opaque, so Lean must NOT prove
    // default Char ('A' = 65), 0, negative-index clamping, nonnegativity, or
    // equality across distinct out-of-bounds reads.
    for (const [label, prop] of [
      ["empty string = 65 (default Char)", 'Pure.codeAt "" 0 = 65'],
      ["empty string = 0", 'Pure.codeAt "" 0 = 0'],
      ["empty string >= 0", '0 ≤ Pure.codeAt "" 0'],
      ["negative index clamps to 0", 'Pure.codeAt "abc" (-1) = 97'],
      ["distinct out-of-bounds calls equate", 'Pure.codeAt "" 0 = Pure.codeAt "abc" 5'],
    ] as const) {
      const negPath = join(dir, "Neg.lean");
      writeFileSync(negPath, pureOut + `\nexample : ${prop} := by first | rfl | decide | omega | grind\n`);
      const neg = spawnSync("lean", ["--root", dir, negPath], { env, encoding: "utf8", timeout: 30_000 });
      assert.ifError(neg.error);
      assert.notEqual(neg.status, 0, `Lean unexpectedly proved out-of-bounds property (${label}): ${prop}`);
    }
  } finally { rmSync(dir, { recursive: true, force: true }); }
});

test("default-position searches do not add positional helpers", () => {
  const { typesFile, defFile } = transformModuleDafny(sourceModule(`
    export function ordinary(s: string): boolean {
      return s.startsWith("a") && s.endsWith("b") && s.includes("a");
    }`));
  const output = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] });
  assert.doesNotMatch(output, /StringSearchPosition|StringStartsWithAt|StringEndsWithAt/);
});

test("comparison narrowing and sentinel folding preserve evaluation of charCodeAt and non-null reads (#480)", () => {
  const verifyDafny = (src: string) => {
    const { typesFile, defFile } = transformModuleDafny(sourceModule(src));
    const dfy = emitDafnyFile({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "cmp.ts");
    const dir = mkdtempSync(join(tmpdir(), "lsc-charcode-cmp-dfy-"));
    try {
      const dfyPath = join(dir, "cmp.dfy");
      writeFileSync(dfyPath, dfy);
      const res = spawnSync("dafny", ["verify", "--verification-time-limit=10", "--unicode-char:true", dfyPath],
        { encoding: "utf8", timeout: 60_000 });
      assert.ifError(res.error);
      return { status: res.status, output: res.stdout + res.stderr, dfy };
    } finally { rmSync(dir, { recursive: true, force: true }); }
  };

  const cases = [
    ["opt-chain early return with s!.charCodeAt(0)", `
      //@ requires s === undefined || s.length > 0
      //@ ensures s === undefined ==> \\result === -1
      export function early(s: string | undefined): number {
        if (s?.length !== s!.charCodeAt(0)) return -1;
        return 0;
      }
    `],
    ["opt-chain early return with s!.charCodeAt(0) || flag", `
      //@ requires s === undefined || s.length > 0
      //@ ensures s === undefined ==> \\result === -1
      export function earlyOr(s: string | undefined, flag: boolean): number {
        if (s?.length !== s!.charCodeAt(0) || flag) return -1;
        return 0;
      }
    `],
    ["opt-chain early return with nested optional charCodeAt call in RHS", `
      //@ ensures s === undefined ==> \\result === -1
      export function earlyNested(s: string | undefined, t: string | undefined): number {
        if (s?.length !== (t?.charCodeAt(0) ?? 0)) return -1;
        return 0;
      }
    `],
    ["left precondition before || s === undefined", `
      //@ requires s === undefined || s.length > 0
      //@ ensures s === undefined ==> \\result === -1
      export function orLeftPrecond(s: string | undefined): number {
        if (s!.charCodeAt(0) === 0 || s === undefined) return -1;
        return 0;
      }
    `],
    ["precondition-bearing optChain detector before || b === undefined", `
      //@ ensures b === undefined ==> \\result === -1
      export function orOptChainThenUndef(a: string | undefined, b: string | undefined): number {
        if (a?.charCodeAt(0) !== 97 || b === undefined) return -1;
        return 0;
      }
    `],
    ["opt-chain early return with s!.length", `
      //@ requires s === undefined || s.length > 0
      //@ ensures s === undefined ==> \\result === -1
      export function earlyLen(s: string | undefined): number {
        if (s?.length !== s!.length) return -1;
        return 0;
      }
    `],
    ["non-null charCodeAt !== undefined constant folding", `
      //@ ensures \\result === true
      export function deadUnwrap(s: string | undefined): boolean {
        return s!.charCodeAt(0) !== undefined;
      }
    `],
    ["optional charCodeAt !== null strict other-sentinel folding", `
      //@ ensures \\result === true
      export function otherSentinel(s: string | undefined): boolean {
        return s?.charCodeAt(0) !== null;
      }
    `],
  ] as const;

  for (const [label, src] of cases) {
    const res = verifyDafny(src);
    assert.notEqual(res.status, 0, `Dafny unexpectedly verified ${label}:\n${res.dfy}\n${res.output}`);
  }

  // Positive counterparts: pure literal comparisons, guarded charCodeAt, and
  // discriminated-union narrowing after precondition-bearing || disjuncts still verify.
  const ok = verifyDafny(`
    type Shape = { kind: "a"; n: number } | { kind: "b"; s: string };
    function isBad(x: number): boolean { return x < 0; }
    //@ ensures s !== undefined && s.length === 3 ==> \\result >= 0
    export function okEarly(s: string | undefined): number {
      if (s?.length !== 3) return -1;
      return s!.charCodeAt(0);
    }
    //@ requires s !== undefined && s.length > 0
    //@ ensures \\result === true
    export function okSentinel(s: string | undefined): boolean {
      return s!.charCodeAt(0) !== undefined;
    }
    //@ ensures sh !== undefined && sh.kind === "a" && x >= 0 ==> \\result === sh.n
    export function okShapeAfterCall(x: number, sh: Shape | undefined): number {
      if (isBad(x) || sh === undefined || sh.kind !== "a") return -1;
      return sh.n;
    }
    //@ requires a === undefined || a.length > 0
    //@ ensures a !== undefined && a.charCodeAt(0) === 97 && sh !== undefined && sh.kind === "a" ==> \\result === sh.n
    export function okShapeAfterOptCall(a: string | undefined, sh: Shape | undefined): number {
      if (a?.charCodeAt(0) !== 97 || sh?.kind !== "a") return -1;
      return sh.n;
    }
    //@ ensures !flag && sh !== undefined && sh.kind === "a" ==> \\result === sh.n
    export function okShapeOptOrFlag(sh: Shape | undefined, flag: boolean): number {
      if (sh?.kind !== "a" || flag) return -1;
      return sh.n;
    }
    //@ ensures sh !== undefined && sh.kind === "a" && x >= 0 ==> \\result === sh.n
    export function okShapeMiddleCall(x: number, sh: Shape | undefined): number {
      if (sh === undefined || isBad(x) || sh.kind !== "a") return -1;
      return sh.n;
    }
    //@ ensures s !== null && s !== undefined && s.kind === "a" && !bad ==> \\result === s.n
    export function okNullishShapeOrFlag(s: Shape | null | undefined, bad: boolean): number {
      if (s == null) return 0;
      if (s.kind !== "a" || bad) return -1;
      return s.n;
    }
    //@ ensures s !== null && s !== undefined && s.kind === "a" && x !== undefined && !bad ==> \\result === s.n + x
    export function okNullishOrder1(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
      if (s == null) return 0;
      if (s.kind !== "a" || x === undefined || bad) return -1;
      return s.n + x;
    }
    //@ ensures s !== null && s !== undefined && s.kind === "a" && x !== undefined && !bad ==> \\result === s.n + x
    export function okNullishOrder2(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
      if (s == null) return 0;
      if (s.kind !== "a" || bad || x === undefined) return -1;
      return s.n + x;
    }
    //@ ensures s !== null && s !== undefined && s.kind === "a" && x !== undefined && !bad ==> \\result === s.n + x
    export function okNullishOrder3(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
      if (s == null) return 0;
      if (x === undefined || s.kind !== "a" || bad) return -1;
      return s.n + x;
    }
    //@ ensures s !== null && s !== undefined && s.kind === "a" && x !== undefined && !bad ==> \\result === s.n + x
    export function okNullishOrder4(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
      if (s == null) return 0;
      if (x === undefined || bad || s.kind !== "a") return -1;
      return s.n + x;
    }
    //@ ensures s !== null && s !== undefined && s.kind === "a" && x !== undefined && !bad ==> \\result === s.n + x
    export function okNullishOrder5(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
      if (s == null) return 0;
      if (bad || s.kind !== "a" || x === undefined) return -1;
      return s.n + x;
    }
    //@ ensures s !== null && s !== undefined && s.kind === "a" && x !== undefined && !bad ==> \\result === s.n + x
    export function okNullishOrder6(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
      if (s == null) return 0;
      if (bad || x === undefined || s.kind !== "a") return -1;
      return s.n + x;
    }
  `);
  assert.equal(ok.status, 0, `Dafny rejected valid guarded comparisons:\n${ok.dfy}\n${ok.output}`);

  // Lean checks: unsafe unwraps in both comparison shapes must fail to elaborate,
  // while guarded comparisons compile cleanly.
  if (leanProbe.status === 0) {
    const dir = mkdtempSync(join(tmpdir(), "lsc-charcode-cmp-lean-"));
    try {
      mkdirSync(join(dir, "LemmaScript"));
      const env = { ...process.env, LEAN_PATH: dir };
      for (const mod of ["JSString", "Nullish"]) {
        writeFileSync(join(dir, "LemmaScript", `${mod}.lean`),
          readFileSync(new URL(`../../LemmaScript/${mod}.lean`, import.meta.url)));
        const helper = spawnSync("lean", ["--root", dir, "-o", join(dir, "LemmaScript", `${mod}.olean`),
          join(dir, "LemmaScript", `${mod}.lean`)], { env, encoding: "utf8", timeout: 30_000 });
        assert.ifError(helper.error);
        assert.equal(helper.status, 0, helper.stdout + helper.stderr);
      }

      const compilePureLean = (src: string, name: string) => {
        const { typesFile, defFile } = transformModuleLean(sourceModule(src));
        resetLeanModule();
        const pureOut = emitLeanFile({ comment: "", imports: [], options: [],
          decls: [...(typesFile?.decls ?? []), ...defFile.decls].filter(d => d.kind !== "method") });
        const p = join(dir, `${name}.lean`);
        writeFileSync(p, pureOut);
        const r = spawnSync("lean", ["--root", dir, p], { env, encoding: "utf8", timeout: 30_000 });
        assert.ifError(r.error);
        return { status: r.status, output: r.stdout + r.stderr, pureOut };
      };

      for (const [name, src] of [
        ["Early", cases[0][1]],
        ["EarlyOr", cases[1][1]],
        ["OrLeftPrecond", cases[3][1]],
        ["EarlyLen", cases[5][1]],
        ["DeadUnwrap", cases[6][1]],
      ] as const) {
        const r = compilePureLean(src, name);
        assert.notEqual(r.status, 0, `Lean unexpectedly accepted unsafe unwrap in ${name}:\n${r.pureOut}`);
      }

      const okLean = compilePureLean(`
        type Shape = { kind: "a"; n: number } | { kind: "b"; s: string };
        function isBad(x: number): boolean { return x < 0; }
        //@ requires s !== undefined && s.length > 0
        export function okGuarded(s: string | undefined): boolean {
          return s !== undefined && s.charCodeAt(0) !== undefined;
        }
        export function okEarly(s: string | undefined): number {
          if (s?.length !== 3) return -1;
          return s!.charCodeAt(0);
        }
        export function okShapeAfterCall(x: number, sh: Shape | undefined): number {
          if (isBad(x) || sh === undefined || sh.kind !== "a") return -1;
          return sh.n;
        }
        export function okShapeAfterOptCall(a: string | undefined, sh: Shape | undefined): number {
          if (a?.charCodeAt(0) !== 97 || sh?.kind !== "a") return -1;
          return sh.n;
        }
        export function okShapeOptOrFlag(sh: Shape | undefined, flag: boolean): number {
          if (sh?.kind !== "a" || flag) return -1;
          return sh.n;
        }
        export function okShapeMiddleCall(x: number, sh: Shape | undefined): number {
          if (sh === undefined || isBad(x) || sh.kind !== "a") return -1;
          return sh.n;
        }
        export function okNullishShapeOrFlag(s: Shape | null | undefined, bad: boolean): number {
          if (s == null) return 0;
          if (s.kind !== "a" || bad) return -1;
          return s.n;
        }
        export function okNullishOrder1(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
          if (s == null) return 0;
          if (s.kind !== "a" || x === undefined || bad) return -1;
          return s.n + x;
        }
        export function okNullishOrder2(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
          if (s == null) return 0;
          if (s.kind !== "a" || bad || x === undefined) return -1;
          return s.n + x;
        }
        export function okNullishOrder3(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
          if (s == null) return 0;
          if (x === undefined || s.kind !== "a" || bad) return -1;
          return s.n + x;
        }
        export function okNullishOrder4(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
          if (s == null) return 0;
          if (x === undefined || bad || s.kind !== "a") return -1;
          return s.n + x;
        }
        export function okNullishOrder5(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
          if (s == null) return 0;
          if (bad || s.kind !== "a" || x === undefined) return -1;
          return s.n + x;
        }
        export function okNullishOrder6(s: Shape | null | undefined, x: number | undefined, bad: boolean): number {
          if (s == null) return 0;
          if (bad || x === undefined || s.kind !== "a") return -1;
          return s.n + x;
        }
      `, "Ok");
      assert.equal(okLean.status, 0, `Lean rejected valid guarded comparisons:\n${okLean.pureOut}\n${okLean.output}`);
    } finally { rmSync(dir, { recursive: true, force: true }); }
  }
});
