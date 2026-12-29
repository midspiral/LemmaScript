import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createRequire } from "node:module";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  DAFNY_PREAMBLE_KEYS,
  resolveDafnyPreambles,
  resolveOptions,
  validateOptions,
} from "../src/config.ts";
import { activePreambleKeys, emitDafnyFile } from "../src/dafny-emit.ts";
import { dafnyVerifyArgs, parseDafnyIncludes, readDafnyPreambleIncludes } from "../src/dafny-commands.ts";
import { readRecords } from "../src/run-log.ts";
import type { Decl, Module } from "../src/ir.ts";

const LSC = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));
const TSX_LOADER = createRequire(import.meta.url).resolve("tsx");
const REPO_ROOT = fileURLToPath(new URL("../..", import.meta.url));

function moduleWith(...decls: Decl[]): Module {
  return { comment: "", imports: [], options: [], decls };
}

function splitModule(): Module {
  return moduleWith({
    kind: "const",
    name: "parts",
    type: { kind: "array", elem: { kind: "string" } },
    value: {
      kind: "methodCall",
      obj: { kind: "str", value: "a:b" },
      objTy: { kind: "string" },
      method: "split",
      args: [{ kind: "str", value: ":" }],
      monadic: false,
    },
  });
}

function splitAndCaseModule(): Module {
  return moduleWith(
    ...splitModule().decls,
    {
      kind: "const",
      name: "up",
      type: { kind: "string" },
      value: {
        kind: "methodCall",
        obj: { kind: "str", value: "abc" },
        objTy: { kind: "string" },
        method: "toUpperCase",
        args: [],
        monadic: false,
      },
    },
    {
      kind: "const",
      name: "low",
      type: { kind: "string" },
      value: {
        kind: "methodCall",
        obj: { kind: "str", value: "ABC" },
        objTy: { kind: "string" },
        method: "toLowerCase",
        args: [],
        monadic: false,
      },
    },
  );
}

function withTempProject(run: (root: string) => void): void {
  const root = realpathSync(mkdtempSync(path.join(tmpdir(), "lsc-preambles-")));
  try {
    run(root);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

function runLsc(args: string[], cwd: string, envOverrides: Record<string, string> = {}) {
  return spawnSync(process.execPath, ["--import", TSX_LOADER, LSC, ...args], {
    cwd,
    env: { ...process.env, ...envOverrides },
    encoding: "utf8",
  });
}

// ── Config validation & path resolution ──────────────────────

test("dafny-preambles validates include, inline (string & array), and combined entries", () => {
  const explicit = validateOptions({
    "dafny-preambles": {
      StringSplit: { include: "dafny/./string-split.dfy" },
      StringToUpper: { inline: "function StringToUpper(s: string): string { AsciiToUpper(s) }" },
      StringToLower: {
        include: "dafny/strings.dfy",
        inline: [
          "function StringToLower(s: string): string {",
          "  MyStrings.ToLower(s)",
          "}",
        ],
      },
    },
  }, "lemmascript.json");

  assert.deepEqual(explicit["dafny-preambles"], {
    StringSplit: { include: path.normalize("dafny/string-split.dfy") },
    StringToUpper: { inline: "function StringToUpper(s: string): string { AsciiToUpper(s) }" },
    StringToLower: {
      include: path.normalize("dafny/strings.dfy"),
      inline: "function StringToLower(s: string): string {\n  MyStrings.ToLower(s)\n}",
    },
  });
});

test("dafny-preambles rejects invalid shapes, unknown keys, unknown fields, and bad paths", () => {
  for (const [bad, pattern] of [
    [null, /must map preamble identifiers/],
    [[], /must map preamble identifiers/],
    ["split.dfy", /must map preamble identifiers/],
    [{ NotAPreamble: { inline: "function X(): int { 0 }" } }, /unknown preamble 'NotAPreamble'/],
    [{ StringSplit: "split.dfy" }, /must be an object with 'include' and\/or 'inline'/],
    [{ StringSplit: {} }, /must specify 'include' and\/or 'inline'/],
    [{ StringSplit: { include: "a.dfy", extra: true } }, /unknown field 'extra'/],
    [{ StringSplit: { include: "/abs/split.dfy" } }, /must be relative to lemmascript\.json/],
    [{ StringSplit: { include: "split.ts" } }, /expected a \.dfy file/],
    [{ StringSplit: { include: "" } }, /must be a non-empty relative path/],
    [{ StringSplit: { inline: "" } }, /must be a non-empty string or array of strings/],
    [{ StringSplit: { inline: "   " } }, /must be a non-empty string or array of strings/],
    [{ StringSplit: { inline: [] } }, /must be a non-empty string or array of strings/],
    [{ StringSplit: { inline: ["  ", ""] } }, /must be a non-empty string or array of strings/],
    [{ StringSplit: { inline: [123] } }, /must be a non-empty string or array of strings/],
  ] as const) {
    assert.throws(
      () => validateOptions({ "dafny-preambles": bad }, "lemmascript.json"),
      pattern,
    );
  }
});

test("resolveDafnyPreambles computes POSIX relative paths for nested dirs and proof-dir", () => {
  const options = resolveOptions(validateOptions({
    "dafny-preambles": {
      StringSplit: { include: "dafny/string-split.dfy" },
      StringToUpper: { inline: "function StringToUpper(s: string): string { AsciiToUpper(s) }" },
    },
  }, "lemmascript.json"), "lemmascript.json");

  const configFile = path.join(REPO_ROOT, "fake-proj", "lemmascript.json");
  const artifactDir = path.join(REPO_ROOT, "fake-proj", "proofs", "src", "nested");
  const resolved = resolveDafnyPreambles(configFile, artifactDir, options);

  assert.equal(resolved.StringSplit?.include, "../../../dafny/string-split.dfy");
  assert.equal(resolved.StringSplit?.includeAbs, path.join(REPO_ROOT, "fake-proj", "dafny", "string-split.dfy"));
  assert.equal(resolved.StringToUpper?.include, undefined);
  assert.equal(resolved.StringToUpper?.inline, "function StringToUpper(s: string): string { AsciiToUpper(s) }");
});

// ── Emission behavior ────────────────────────────────────────

test("include-only override replaces default preamble and emits include at top", () => {
  const options = resolveOptions(validateOptions({
    "dafny-preambles": { StringSplit: { include: "dafny/string-split.dfy" } },
  }, "lemmascript.json"), "lemmascript.json");

  const out = emitDafnyFile(splitModule(), "parse.ts", options);
  assert.match(out, /^\/\/ Generated by lsc from parse\.ts\n\ninclude "dafny\/string-split\.dfy"\n\nconst parts/);
  assert.doesNotMatch(out, /function \{:axiom\} StringSplit/);
  assert.ok(activePreambleKeys().has("StringSplit"));
});

test("multiple overridden preambles sharing one include file emit a single deduplicated include", () => {
  const options = resolveOptions(validateOptions({
    "dafny-preambles": {
      StringSplit: { include: "dafny/strings.dfy" },
      StringToUpper: { include: "dafny/strings.dfy" },
      StringToLower: { include: "dafny/strings.dfy" },
    },
  }, "lemmascript.json"), "lemmascript.json");

  const out = emitDafnyFile(splitAndCaseModule(), "text.ts", options);
  const matches = [...out.matchAll(/^include "dafny\/strings\.dfy"$/gm)];
  assert.equal(matches.length, 1);
  assert.doesNotMatch(out, /function \{:axiom\} StringSplit/);
  assert.doesNotMatch(out, /function \{:axiom\} StringToUpper/);
  assert.doesNotMatch(out, /function \{:axiom\} StringToLower/);
  // Coupled StringIsAscii stays emitted by the existing emitter logic.
  assert.match(out, /predicate StringIsAscii/);
});

test("inline-only and combined include+inline overrides emit in their respective sections", () => {
  const options = resolveOptions(validateOptions({
    "dafny-preambles": {
      StringSplit: {
        include: "dafny/split-mod.dfy",
        inline: [
          "function StringSplit(s: string, d: string): seq<string> {",
          "  SplitMod.Split(s, d)",
          "}",
        ],
      },
      StringToUpper: {
        inline: "function StringToUpper(s: string): string { AsciiToUpper(s) }",
      },
    },
  }, "lemmascript.json"), "lemmascript.json");

  const out = emitDafnyFile(splitAndCaseModule(), "text.ts", options);
  const incIdx = out.indexOf('include "dafny/split-mod.dfy"');
  const splitIdx = out.indexOf("function StringSplit(s: string, d: string): seq<string>");
  const upperIdx = out.indexOf("function StringToUpper(s: string): string { AsciiToUpper(s) }");
  const declIdx = out.indexOf("const parts");
  assert.ok(incIdx > 0 && incIdx < splitIdx && splitIdx < upperIdx && upperIdx < declIdx);
  assert.doesNotMatch(out, /function \{:axiom\} StringSplit/);
  assert.doesNotMatch(out, /function \{:axiom\} StringToUpper/);
  // Unoverridden StringToLower retains default definition.
  assert.match(out, /function \{:axiom\} StringToLower/);
});

test("unused preamble overrides emit neither include nor inline", () => {
  const options = resolveOptions(validateOptions({
    "dafny-preambles": {
      StringSplit: { include: "dafny/string-split.dfy" },
      StringToUpper: { inline: "function StringToUpper(s: string): string { s }" },
    },
  }, "lemmascript.json"), "lemmascript.json");

  const numbers = moduleWith({ kind: "const", name: "n", type: { kind: "int" }, value: { kind: "num", value: 1 } });
  const out = emitDafnyFile(numbers, "numbers.ts", options);
  assert.doesNotMatch(out, /include /);
  assert.doesNotMatch(out, /StringToUpper/);
  assert.equal(activePreambleKeys().size, 0);
});

test("dafnyVerifyArgs adds --verify-included-files when requested without duplicating it", () => {
  const withFlag = dafnyVerifyArgs("method M() {}\n", undefined, undefined, true);
  assert.equal(withFlag.error, undefined);
  assert.ok(withFlag.args.includes("--verify-included-files"));

  const dedup = dafnyVerifyArgs("method M() {}\n", undefined, "--verify-included-files", true);
  assert.equal(dedup.args.filter(a => a === "--verify-included-files").length, 1);
});

test("parseDafnyIncludes handles comments, newlines, verbatim strings, and ignores non-top-level text", () => {
  const src = [
    '// include "commented.dfy"',
    '/* include "block.dfy" */',
    'include /* model definitions */ "core.dfy"',
    "include /* outer /* nested */ */",
    '  "multiline.dfy"',
    'include // trailing comment',
    '  @"verbatim.dfy"',
    'const s := "include \\"in-string.dfy\\"";',
    "module M {",
    '  const x := "not top-level";',
    "}",
    'include "after-module.dfy"',
  ].join("\n");
  assert.deepEqual(parseDafnyIncludes(src), ["core.dfy", "multiline.dfy", "verbatim.dfy", "after-module.dfy"]);
});

test("readDafnyPreambleIncludes follows transitive local includes across comments/newlines without cycling", () => {
  withTempProject(root => {
    mkdirSync(path.join(root, "dafny"));
    writeFileSync(path.join(root, "dafny", "a.dfy"), 'include /* model defs */ "b.dfy"\ninclude\n  "c.dfy"\nfunction A(): int { 1 }\n');
    writeFileSync(path.join(root, "dafny", "b.dfy"), 'include "a.dfy"\nfunction B(): int { 2 }\n');
    writeFileSync(path.join(root, "dafny", "c.dfy"), "function C(): int { 3 }\n");
    const files = readDafnyPreambleIncludes([path.join(root, "dafny", "a.dfy")]);
    assert.deepEqual(files.map(f => path.basename(f.file)).sort(), ["a.dfy", "b.dfy", "c.dfy"]);
  });
});

test("readDafnyPreambleIncludes throws when a transitive include does not exist", () => {
  withTempProject(root => {
    mkdirSync(path.join(root, "dafny"));
    const aPath = path.join(root, "dafny", "a.dfy");
    writeFileSync(aPath, 'include "missing-core.dfy"\nfunction A(): int { 1 }\n');
    assert.throws(
      () => readDafnyPreambleIncludes([aPath]),
      /included Dafny file not found: missing-core\.dfy/,
    );
  });
});

// ── End-to-end CLI + Dafny verification ──────────────────────

test("end-to-end: verified include override with proof-dir, transitive include, and run-log dfyHash", () => {
  withTempProject(root => {
    mkdirSync(path.join(root, "dafny"));
    mkdirSync(path.join(root, "src", "sub"), { recursive: true });
    writeFileSync(path.join(root, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "proof-dir": "proofs",
      "dafny-preambles": {
        StringSplit: { include: "dafny/string-split.dfy" },
      },
    }));

    // Transitive include: string-split.dfy includes split-core.dfy
    writeFileSync(path.join(root, "dafny", "split-core.dfy"), [
      "module SplitCore {",
      "  function Single(s: string): seq<string>",
      "    ensures |Single(s)| == 1",
      "    ensures Single(s)[0] == s",
      "  { [s] }",
      "  export provides Single",
      "}",
      "",
    ].join("\n"));
    writeFileSync(path.join(root, "dafny", "string-split.dfy"), [
      'include "split-core.dfy"',
      "function StringSplit(s: string, d: string): seq<string>",
      "  requires |d| > 0",
      "  ensures |StringSplit(s, d)| == 1",
      "  ensures StringSplit(s, d)[0] == s",
      "{",
      "  SplitCore.Single(s)",
      "}",
      "",
    ].join("\n"));

    // Postcondition `s.split(':').length == 1` is unprovable under the default StringSplit axiom!
    const tsPath = path.join(root, "src", "sub", "demo.ts");
    writeFileSync(tsPath, [
      "//@ backend dafny",
      "export function onlyOne(s: string): number {",
      "  //@ verify",
      "  //@ ensures \\result === 1",
      "  return s.split(':').length;",
      "}",
      "",
    ].join("\n"));

    const check = runLsc(["check", "--backend=dafny", tsPath], root, { LSC_RUN_LOG: "true" });
    assert.equal(check.status, 0, check.stdout + check.stderr);

    const genDfy = readFileSync(path.join(root, "proofs", "src", "sub", "demo.dfy.gen"), "utf8");
    assert.ok(genDfy.includes('include "../../../dafny/string-split.dfy"'), genDfy);
    assert.doesNotMatch(genDfy, /\{:axiom\}/);

    const firstHash = readRecords(root).at(-1)?.dfyHash;
    assert.ok(firstHash);

    // Editing the transitive include file changes dfyHash in the run log.
    writeFileSync(path.join(root, "dafny", "split-core.dfy"), [
      "module SplitCore {",
      "  // touched comment",
      "  function Single(s: string): seq<string>",
      "    ensures |Single(s)| == 1",
      "    ensures Single(s)[0] == s",
      "  { [s] }",
      "  export provides Single",
      "}",
      "",
    ].join("\n"));
    const check2 = runLsc(["check", "--backend=dafny", tsPath], root, { LSC_RUN_LOG: "true" });
    assert.equal(check2.status, 0, check2.stdout + check2.stderr);
    const secondHash = readRecords(root).at(-1)?.dfyHash;
    assert.notEqual(secondHash, firstHash);

    // Introducing a failing lemma in the transitive include fails `lsc check` (--verify-included-files).
    writeFileSync(path.join(root, "dafny", "split-core.dfy"), [
      "module SplitCore {",
      "  lemma Broken() ensures false {}",
      "  function Single(s: string): seq<string>",
      "    ensures |Single(s)| == 1",
      "    ensures Single(s)[0] == s",
      "  { [s] }",
      "  export provides Single",
      "}",
      "",
    ].join("\n"));
    const checkFail = runLsc(["check", "--backend=dafny", tsPath], root);
    assert.notEqual(checkFail.status, 0, "expected failing lemma in transitive include to fail lsc check");
    // `lsc regen` on an existing `.dfy` must also verify included preamble files.
    const regenFail = runLsc(["regen", "--backend=dafny", tsPath], root);
    assert.notEqual(regenFail.status, 0, "expected failing lemma in transitive include to fail lsc regen");
  });
});

test("end-to-end: preamble overrides may contain {:axiom}", () => {
  withTempProject(root => {
    writeFileSync(path.join(root, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "dafny-preambles": {
        StringSplit: {
          inline: [
            "function {:axiom} StringSplit(s: string, d: string): seq<string>",
            "  requires |d| > 0",
            "  ensures |StringSplit(s, d)| >= 2",
          ],
        },
      },
    }));
    const tsPath = path.join(root, "ax.ts");
    writeFileSync(tsPath, [
      "//@ backend dafny",
      "export function atLeastTwo(s: string): number {",
      "  //@ verify",
      "  //@ ensures \\result >= 2",
      "  return s.split(':').length;",
      "}",
      "",
    ].join("\n"));

    const check = runLsc(["check", "--backend=dafny", tsPath], root, { LSC_RUN_LOG: "true" });
    assert.equal(check.status, 0, check.stdout + check.stderr);
  });
});

test("end-to-end: active-only missing include check fails before writing artifacts and ignores unused overrides", () => {
  withTempProject(root => {
    writeFileSync(path.join(root, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "dafny-preambles": {
        StringSplit: { include: "dafny/missing.dfy" },
      },
    }));

    // File that does NOT use StringSplit succeeds even though missing.dfy does not exist.
    const unusedTs = path.join(root, "unused.ts");
    writeFileSync(unusedTs, [
      "//@ backend dafny",
      "export function inc(x: number): number {",
      "  //@ verify",
      "  //@ ensures \\result === x + 1",
      "  return x + 1;",
      "}",
      "",
    ].join("\n"));
    const unusedRes = runLsc(["check", "--backend=dafny", unusedTs], root);
    assert.equal(unusedRes.status, 0, unusedRes.stdout + unusedRes.stderr);

    // File that DOES use StringSplit fails cleanly in `gen` before creating .dfy.gen or .dfy.
    const usedTs = path.join(root, "used.ts");
    writeFileSync(usedTs, [
      "//@ backend dafny",
      "export function parts(s: string): number {",
      "  //@ verify",
      "  //@ ensures \\result >= 1",
      "  return s.split(':').length;",
      "}",
      "",
    ].join("\n"));
    const usedGen = runLsc(["gen", "--backend=dafny", usedTs], root);
    assert.notEqual(usedGen.status, 0);
    assert.match(usedGen.stderr, /dafny-preambles\['StringSplit'\]\.include not found: dafny\/missing\.dfy/);
    assert.equal(existsSync(path.join(root, "used.dfy.gen")), false);
    assert.equal(existsSync(path.join(root, "used.dfy")), false);

    // `lsc info --typed` stays in-memory and succeeds even when the include target does not exist.
    const infoRes = runLsc(["info", "--typed", usedTs], root);
    assert.equal(infoRes.status, 0, infoRes.stdout + infoRes.stderr);
  });
});

test("DAFNY_PREAMBLE_KEYS contains expected built-in identifiers", () => {
  for (const key of ["OptionType", "BitXor", "StringSplit", "StringToUpper", "SeqSort", "Perm"] as const) {
    assert.ok(DAFNY_PREAMBLE_KEYS.includes(key));
  }
});

test("bitwise XOR (^) lowers to total two's-complement BitXor and verifies in Dafny", () => {
  withTempProject((root) => {
    const xorTs = path.join(root, "xor.ts");
    writeFileSync(xorTs, [
      "//@ backend dafny",
      "export function xorIdentity(x: number): number {",
      "  //@ verify",
      "  //@ ensures \\result === x",
      "  return x ^ 0;",
      "}",
      "",
      "export function xorInvert(x: number): number {",
      "  //@ verify",
      "  //@ ensures \\result === -x - 1",
      "  return x ^ -1;",
      "}",
      "",
      "export function xorConcrete(): number {",
      "  //@ verify",
      "  //@ ensures \\result === 8",
      "  let a = 6 ^ 3;",
      "  let b = -2 ^ -3;",
      "  let c = 5 ^ -2;",
      "  let d = -5 ^ -2;",
      "  return a + b + c + d;",
      "}",
      "",
      "export function xorCompoundRoundTrip(x: number): number {",
      "  //@ verify",
      "  //@ ensures \\result === x",
      "  let v = x;",
      "  v ^= -1;",
      "  v ^= -1;",
      "  return v;",
      "}",
      "",
      "export function xorNegRem(x: number): number {",
      "  //@ verify",
      "  //@ requires x === 1",
      "  //@ ensures \\result === -2",
      "  return (x ^ -1) % 3;",
      "}",
      "",
      "export function xorBigIntNotSafe(): boolean {",
      "  //@ verify",
      "  //@ ensures \\result === false",
      "  return Number.isSafeInteger(1n ^ 0n);",
      "}",
      "",
      "export function xorBigIntNegRem(): bigint {",
      "  //@ verify",
      "  //@ ensures \\result === -2n",
      "  return (-1n ^ (1n & 1n)) % 3n;",
      "}",
      "",
      "export function xorBigIntBitAndNotSafe(): boolean {",
      "  //@ verify",
      "  //@ ensures \\result === false",
      "  return Number.isSafeInteger((1n & 1n) ^ (0n & 1n));",
      "}",
      "",
      "export function xorBigIntCompoundBitAndRem(): bigint {",
      "  //@ verify",
      "  //@ ensures \\result === -2n",
      "  let v = -1n;",
      "  v ^= (1n & 1n);",
      "  return v % 3n;",
      "}",
      "",
      "function id<T>(x: T): T {",
      "  //@ verify",
      "  //@ ensures \\result === x",
      "  return x;",
      "}",
      "",
      "export function bitAndThroughGenericId(x: number): number {",
      "  //@ verify",
      "  //@ ensures \\result === 0 || \\result === 1",
      "  return id(x) & 1;",
      "}",
      "",
      "export class BNode {",
      "  keys!: number[];",
      "  indexOf(key: number, failXor: number): number {",
      "    //@ verify",
      "    //@ requires failXor === 0 || failXor === -1",
      "    //@ ensures failXor === 0 ==> 0 <= \\result && \\result <= this.keys.length",
      "    //@ ensures (\\result >= 0 && \\result < this.keys.length && failXor === -1) ==> this.keys[\\result] === key",
      "    //@ ensures \\result < 0 ==> failXor === -1 && 0 <= -\\result - 1 && -\\result - 1 <= this.keys.length",
      "    const keys = this.keys;",
      "    let lo = 0;",
      "    let hi = keys.length;",
      "    let mid = hi >> 1;",
      "    while (lo < hi) {",
      "      //@ invariant 0 <= lo && lo <= hi && hi <= keys.length",
      "      //@ invariant lo <= mid && mid <= hi",
      "      //@ invariant lo < hi ==> mid < hi",
      "      //@ decreases hi - lo",
      "      if (keys[mid] < key) lo = mid + 1;",
      "      else if (keys[mid] > key) hi = mid;",
      "      else return mid;",
      "      mid = (lo + hi) >> 1;",
      "    }",
      "    return mid ^ failXor;",
      "  }",
      "}",
      "",
    ].join("\n"));

    const checkRes = runLsc(["check", "--backend=dafny", xorTs], root);
    assert.equal(checkRes.status, 0, checkRes.stdout + checkRes.stderr);
    const gen = readFileSync(path.join(root, "xor.dfy.gen"), "utf8");
    assert.match(gen, /function BitXor\(x: int, y: int\): int/);
    assert.match(gen, /return BitXor\(mid, failXor\);/);
  });
});

test("bitwise XOR soundness: refutes false bigint proofs and rejects untyped BitXor spec calls", () => {
  withTempProject((root) => {
    // 1. Recovered bigint XOR in Number.isSafeInteger must refute `true`.
    const bigIntSafeFalseTs = path.join(root, "bigint-safe-false.ts");
    writeFileSync(bigIntSafeFalseTs, [
      "//@ backend dafny",
      "export function g(): boolean {",
      "  //@ verify",
      "  //@ ensures \\result === true",
      "  return Number.isSafeInteger((1n & 1n) ^ (0n & 1n));",
      "}",
      "",
    ].join("\n"));
    const bigIntSafeFalseRes = runLsc(["check", "--backend=dafny", bigIntSafeFalseTs], root);
    assert.notEqual(bigIntSafeFalseRes.status, 0, "bigint XOR must not verify as safe integer");
    assert.match(bigIntSafeFalseRes.stdout + bigIntSafeFalseRes.stderr, /postcondition could not be proved/);

    // 2. Recovered bigint XOR before `%` uses JSRem (-2n) and must refute Euclidean 1n.
    const bigIntRemFalseTs = path.join(root, "bigint-rem-false.ts");
    writeFileSync(bigIntRemFalseTs, [
      "//@ backend dafny",
      "export function rem(): bigint {",
      "  //@ verify",
      "  //@ ensures \\result === 1n",
      "  return (-1n ^ (1n & 1n)) % 3n;",
      "}",
      "",
    ].join("\n"));
    const bigIntRemFalseRes = runLsc(["check", "--backend=dafny", bigIntRemFalseTs], root);
    assert.notEqual(bigIntRemFalseRes.status, 0, "(-1n ^ (1n & 1n)) % 3n must refute Euclidean 1n");
    assert.match(bigIntRemFalseRes.stdout + bigIntRemFalseRes.stderr, /postcondition could not be proved/);

    // 3. BitXor helper is not exposed as an untyped `BitXor(...)` spec function.
    const specHelperTs = path.join(root, "spec-helper.ts");
    writeFileSync(specHelperTs, [
      "//@ backend dafny",
      "export function h(): number {",
      "  //@ verify",
      "  //@ ensures \\result === BitXor(-2, 0) % 3",
      "  return 1;",
      "}",
      "",
    ].join("\n"));
    const specHelperRes = runLsc(["check", "--backend=dafny", specHelperTs], root);
    assert.notEqual(specHelperRes.status, 0, "untyped BitXor(...) in spec must be rejected");
    assert.match(specHelperRes.stdout + specHelperRes.stderr, /unresolved identifier: BitXor/);
  });
});

test("string.replace soundness: models non-literal $ substitutions and rejects non-string replacers", () => {
  withTempProject((root) => {
    // 1. Non-literal const "$&$&" must expand to "aa" and refute literal "$&$&".
    const constFalseTs = path.join(root, "replace-const-false.ts");
    writeFileSync(constFalseTs, [
      "//@ backend dafny",
      'const REP = "$&$&";',
      "export function dupConst(s: string): string {",
      "  //@ verify",
      '  //@ requires s === "a"',
      '  //@ ensures \\result === "$&$&"',
      '  return s.replace("a", REP);',
      "}",
      "",
    ].join("\n"));
    const constFalseRes = runLsc(["check", "--backend=dafny", constFalseTs], root);
    assert.notEqual(constFalseRes.status, 0, "const $&$& replacement must refute literal $&$&");
    assert.match(constFalseRes.stdout + constFalseRes.stderr, /postcondition could not be proved/);

    // 2. Parameter replacement with "$&$&" must also refute literal "$&$&".
    const paramFalseTs = path.join(root, "replace-param-false.ts");
    writeFileSync(paramFalseTs, [
      "//@ backend dafny",
      "export function dupParam(s: string, rep: string): string {",
      "  //@ verify",
      '  //@ requires s === "a" && rep === "$&$&"',
      '  //@ ensures \\result === "$&$&"',
      '  return s.replace("a", rep);',
      "}",
      "",
    ].join("\n"));
    const paramFalseRes = runLsc(["check", "--backend=dafny", paramFalseTs], root);
    assert.notEqual(paramFalseRes.status, 0, "param $&$& replacement must refute literal $&$&");
    assert.match(paramFalseRes.stdout + paramFalseRes.stderr, /postcondition could not be proved/);

    // 3. Named function passed as replacer must be rejected by lsc (not Dafny).
    const namedFnTs = path.join(root, "replace-named-fn.ts");
    writeFileSync(namedFnTs, [
      "//@ backend dafny",
      "function up(m: string): string { return m; }",
      "export function bad(s: string): string {",
      "  //@ verify",
      '  return s.replace("a", up);',
      "}",
      "",
    ].join("\n"));
    const namedFnRes = runLsc(["check", "--backend=dafny", namedFnTs], root);
    assert.notEqual(namedFnRes.status, 0, "named function replacer must be rejected");
    assert.match(namedFnRes.stdout + namedFnRes.stderr, /string\.replace\(\) requires two string arguments/);
  });
});
