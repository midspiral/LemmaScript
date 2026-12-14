import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import { createRequire } from "node:module";
import { mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { BUILTIN_PREAMBLE_AXIOMS, findAxiomTokens } from "../src/dafny-axioms.ts";
import { DAFNY_PREAMBLE_KEYS, renderPreamble } from "../src/dafny-preambles.ts";

const LSC = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));
const TSX_LOADER = createRequire(import.meta.url).resolve("tsx");

function withTempDir(run: (root: string) => void): void {
  const root = realpathSync(mkdtempSync(path.join(tmpdir(), "lsc-axioms-")));
  try {
    run(root);
  } finally {
    rmSync(root, { recursive: true, force: true });
  }
}

function runTypedInfo(tsPath: string, cwd: string, extraFlags: readonly string[] = ["--axioms"]): any {
  const res = spawnSync(process.execPath, ["--import", TSX_LOADER, LSC, "info", "--typed", ...extraFlags, tsPath], {
    cwd,
    encoding: "utf8",
  });
  assert.equal(res.status, 0, res.stdout + res.stderr);
  return JSON.parse(res.stdout);
}

// ── Static parity & token scanner tests ──────────────────────

test("BUILTIN_PREAMBLE_AXIOMS stays in exact parity (count, signatures, and requires) with PREAMBLE_CODE", () => {
  for (const key of DAFNY_PREAMBLE_KEYS) {
    const rendered = renderPreamble(key, false);
    const hits = findAxiomTokens(rendered);
    const meta = BUILTIN_PREAMBLE_AXIOMS[key] ?? [];
    assert.equal(
      meta.length,
      hits.length,
      `PREAMBLE_CODE.${key} has ${hits.length} axiom token(s) but BUILTIN_PREAMBLE_AXIOMS.${key} has ${meta.length}`,
    );
    for (const axiom of meta) {
      const tp = axiom.typeParams.length > 0 ? `<${axiom.typeParams.join(", ")}>` : "";
      const params = axiom.params.map(p => `${p.name}: ${p.type}`).join(", ");
      const sigLine = `${axiom.kind} {:axiom} ${axiom.name}${tp}(${params}): ${axiom.returnType}`;
      const expectedHeader = [sigLine, ...axiom.requires.map(r => `  requires ${r}`)].join("\n");
      const start = rendered.indexOf(expectedHeader);
      assert.notEqual(
        start,
        -1,
        `BUILTIN_PREAMBLE_AXIOMS.${key} header drifted from PREAMBLE_CODE.${key}:\nexpected:\n${expectedHeader}\nin:\n${rendered}`,
      );
      // Also confirm no extra `requires` clause immediately follows the declared ones.
      const tail = rendered.slice(start + expectedHeader.length).trimStart();
      assert.doesNotMatch(
        tail,
        /^requires\b/,
        `PREAMBLE_CODE.${key} has an extra requires clause missing from BUILTIN_PREAMBLE_AXIOMS.${key}`,
      );
    }
  }
});

test("findAxiomTokens catches {:axiom} and @Axiom inside classes/modules while ignoring comments and strings", () => {
  const text = [
    "// {:axiom} in line comment",
    '/* @Axiom in block comment */ const s := "{:axiom}";',
    "class C {",
    "  static function {:axiom} Bad(): int ensures false",
    "}",
    "module M {",
    "  type T = string",
    "  @Axiom",
    "  function F(x: T): int",
    "}",
  ].join("\n");
  assert.deepEqual(findAxiomTokens(text, { file: "override.dfy" }), [
    { line: 4, file: "override.dfy" },
    { line: 8, file: "override.dfy" },
  ]);
});

// ── End-to-end `lsc info --typed` tests ──────────────────────

test("lsc info --typed exposes externs (pure & impure), built-in preamble axioms, genHash, paths, and flags", () => {
  withTempDir(root => {
    writeFileSync(path.join(root, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
    const tsPath = path.join(root, "sample.ts");
    writeFileSync(tsPath, [
      "//@ backend dafny",
      "export function pureExt(n: number): string {",
      "  //@ extern",
      "  //@ requires n >= 0",
      "  //@ ensures \\result.length === 1",
      "  return String.fromCharCode(n);",
      "}",
      "export function impureExt(x: number): number {",
      "  //@ extern",
      "  //@ impure",
      "  //@ requires x > 0",
      "  //@ ensures \\result >= x",
      "  return x;",
      "}",
      "export function keepTwoSpaces(s: string): number {",
      "  //@ extern",
      '  //@ requires s === "a  b" && s !== "a b"',
      "  //@ ensures \\result === s.length",
      "  return s.length;",
      "}",
      "export function useAll(s: string, xs: number[]): number {",
      "  //@ verify",
      "  const parts = s.split(':');",
      "  const sorted = [...xs].sort((a, b) => a - b);",
      "  return parts.length + sorted.length + pureExt(65).length + impureExt(1) + keepTwoSpaces(s);",
      "}",
      "",
    ].join("\n"));

    const info = runTypedInfo(tsPath, root);
    assert.equal(info.dafny.error, undefined);
    assert.equal(info.dafny.genPath, path.join(root, "sample.dfy.gen"));
    assert.equal(info.dafny.dfyPath, path.join(root, "sample.dfy"));
    assert.match(info.dafny.genHash, /^[0-9a-f]{64}$/);
    assert.deepEqual(info.dafny.verifyFlags, ["--unicode-char:true"]);
    assert.deepEqual(info.dafny.unprobedAxioms, []);

    // Verify genHash matches the actual `.dfy.gen` produced by `lsc gen`.
    const gen = spawnSync(process.execPath, ["--import", TSX_LOADER, LSC, "gen", "--backend=dafny", tsPath], {
      cwd: root,
      encoding: "utf8",
    });
    assert.equal(gen.status, 0, gen.stdout + gen.stderr);
    const actualHash = createHash("sha256").update(readFileSync(info.dafny.genPath, "utf8")).digest("hex");
    assert.equal(info.dafny.genHash, actualHash);

    const byName = new Map<string, any>(info.dafny.axioms.map((a: any) => [a.name, a]));
    assert.deepEqual([...byName.keys()].sort(), ["SeqSortBy", "StringSplit", "impureExt", "keepTwoSpaces", "pureExt"]);

    assert.equal(byName.get("StringSplit").source, "preamble");
    assert.deepEqual(byName.get("StringSplit").requires, ["|d| > 0"]);

    assert.equal(byName.get("SeqSortBy").source, "preamble");
    assert.deepEqual(byName.get("SeqSortBy").typeParams, ["T(==,!new)"]);

    assert.equal(byName.get("pureExt").source, "extern");
    assert.equal(byName.get("pureExt").kind, "function");
    assert.deepEqual(byName.get("pureExt").params, [{ name: "n", type: "int" }]);

    assert.equal(byName.get("impureExt").source, "extern");
    assert.equal(byName.get("impureExt").kind, "method");
    assert.deepEqual(byName.get("impureExt").returns, [{ name: "res", type: "int" }]);

    // Multi-space string literals inside requires are preserved verbatim from IR emission.
    assert.deepEqual(byName.get("keepTwoSpaces").requires, ['((s == "a  b") && (s != "a b"))']);
  });
});

test("lsc info --typed reflects dafny-preambles: axiom-free removes axiom, override {:axiom} is flagged in unprobedAxioms", () => {
  withTempDir(root => {
    mkdirSync(path.join(root, "dafny"));
    mkdirSync(path.join(root, "src"));
    writeFileSync(path.join(root, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "proof-dir": "proofs",
      "dafny-preambles": {
        StringSplit: { include: "dafny/verified-split.dfy" },
      },
    }));

    // Case 1: axiom-free include eliminates StringSplit from both axioms and unprobedAxioms.
    writeFileSync(path.join(root, "dafny", "verified-split.dfy"), [
      "function StringSplit(s: string, d: string): seq<string>",
      "  requires |d| > 0",
      "{ [s] }",
      "",
    ].join("\n"));

    const tsPath = path.join(root, "src", "use.ts");
    writeFileSync(tsPath, [
      "//@ backend dafny",
      "export function count(s: string): number {",
      "  //@ verify",
      "  return s.split(':').length;",
      "}",
      "",
    ].join("\n"));

    const infoClean = runTypedInfo(tsPath, root);
    assert.equal(infoClean.dafny.error, undefined);
    assert.equal(infoClean.dafny.dfyPath, path.join(root, "proofs", "src", "use.dfy"));
    assert.deepEqual(infoClean.dafny.verifyFlags, ["--verify-included-files", "--unicode-char:true"]);
    assert.deepEqual(infoClean.dafny.axioms, []);
    assert.deepEqual(infoClean.dafny.unprobedAxioms, []);

    // Case 2: class-nested {:axiom} inside included override is caught in unprobedAxioms (never silently 0).
    writeFileSync(path.join(root, "dafny", "verified-split.dfy"), [
      "class Helper {",
      "  static function {:axiom} Bad(): seq<string> ensures false",
      "}",
      "function StringSplit(s: string, d: string): seq<string> requires |d| > 0 { Helper.Bad() }",
      "",
    ].join("\n"));

    const infoClass = runTypedInfo(tsPath, root);
    assert.deepEqual(infoClass.dafny.axioms, []);
    assert.deepEqual(infoClass.dafny.unprobedAxioms, [
      { line: 2, file: path.join(root, "dafny", "verified-split.dfy") },
    ]);
  });
});

test("lsc info --typed reports UTF-16 verifyFlags and degrades cleanly on missing preamble include", () => {
  withTempDir(root => {
    writeFileSync(path.join(root, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
    const utf16Ts = path.join(root, "utf16.ts");
    writeFileSync(utf16Ts, [
      "//@ backend dafny",
      "//@ option string-semantics javascript-utf16",
      "//@ option dafny-library local",
      "export function lone(): string {",
      "  //@ extern",
      "  //@ ensures \\result.length === 1",
      "  return String.fromCharCode(0xD800);",
      "}",
      "",
    ].join("\n"));

    const infoUtf16 = runTypedInfo(utf16Ts, root);
    assert.deepEqual(infoUtf16.dafny.verifyFlags, ["--unicode-char:false", "--allow-deprecation"]);
    assert.equal(infoUtf16.dafny.axioms.length, 1);
    assert.equal(infoUtf16.dafny.axioms[0].name, "lone");

    // Missing include degrades into dafny.error without failing `lsc info --typed`.
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "dafny-preambles": { StringSplit: { include: "dafny/nope.dfy" } },
    }));
    const missingTs = path.join(root, "missing.ts");
    writeFileSync(missingTs, [
      "//@ backend dafny",
      "export function f(s: string): number { return s.split(':').length; }",
      "",
    ].join("\n"));
    const infoMissing = runTypedInfo(missingTs, root);
    assert.match(infoMissing.dafny.error, /dafny-preambles\['StringSplit'\]\.include not found/);

    // Missing transitive include also degrades into dafny.error (never silent empty inventory).
    mkdirSync(path.join(root, "dafny"));
    writeFileSync(path.join(root, "dafny", "outer.dfy"), [
      'include "missing-core.dfy"',
      "function StringSplit(s: string, d: string): seq<string> requires |d| > 0 { [s] }",
      "",
    ].join("\n"));
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "dafny-preambles": { StringSplit: { include: "dafny/outer.dfy" } },
    }));
    const infoMissingTransitive = runTypedInfo(missingTs, root);
    assert.match(infoMissingTransitive.dafny.error, /included Dafny file not found: missing-core\.dfy/);

    // Without --axioms, plain `lsc info --typed` omits axiom/path/flag fields and does not read preamble includes from disk.
    const infoPlain = runTypedInfo(missingTs, root, []);
    assert.equal(infoPlain.dafny.error, undefined);
    assert.equal(typeof infoPlain.dafny.emittedNames, "object");
    assert.equal(infoPlain.dafny.axioms, undefined);
    assert.equal(infoPlain.dafny.unprobedAxioms, undefined);
    assert.equal(infoPlain.dafny.genPath, undefined);
    assert.equal(infoPlain.dafny.genHash, undefined);
    assert.equal(infoPlain.dafny.verifyFlags, undefined);

    // --axioms without --typed is rejected.
    const badRes = spawnSync(process.execPath, ["--import", TSX_LOADER, LSC, "info", "--axioms", missingTs], {
      cwd: root,
      encoding: "utf8",
    });
    assert.notEqual(badRes.status, 0);
    assert.match(badRes.stderr, /--axioms is only valid with `lsc info --typed`/);
  });
});

test("lsc info --typed --axioms reflects extern:<name> overrides (axiom-free, inline {:axiom}, and include {:axiom})", () => {
  withTempDir(root => {
    mkdirSync(path.join(root, "dafny"));
    writeFileSync(path.join(root, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
    const tsPath = path.join(root, "trig.ts");
    writeFileSync(tsPath, [
      "//@ backend dafny",
      "//@ extern Math.sin",
      "//@ type x real",
      "//@ type \\result real",
      "declare function mathSin(x: number): number;",
      "",
      "export function helper(x: number): number {",
      "  //@ extern",
      "  return x;",
      "}",
      "",
      "export function useBoth(x: number, n: number): number {",
      "  //@ verify",
      "  //@ type x real",
      "  //@ type \\result real",
      "  return Math.sin(x) + helper(n);",
      "}",
      "",
    ].join("\n"));

    // Case 1: axiom-free include for Math.sin + axiom-free inline for helper → 0 axioms, 0 unprobedAxioms.
    writeFileSync(path.join(root, "dafny", "trig.dfy"), "function Math_sin(x: real): real { 0.0 }\n");
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "dafny-preambles": {
        "extern:Math.sin": { include: "dafny/trig.dfy" },
        "extern:helper": { inline: "function helper(x: int): int { x }" },
      },
    }));
    const clean = runTypedInfo(tsPath, root);
    assert.equal(clean.dafny.error, undefined);
    assert.deepEqual(clean.dafny.verifyFlags, ["--verify-included-files", "--unicode-char:true"]);
    assert.deepEqual(clean.dafny.axioms, []);
    assert.deepEqual(clean.dafny.unprobedAxioms, []);

    // Case 2: {:axiom} in included extern file and inline extern override both land in unprobedAxioms.
    writeFileSync(path.join(root, "dafny", "trig.dfy"), [
      "function {:axiom} Math_sin(x: real): real",
      "  ensures -1.0 <= Math_sin(x) <= 1.0",
      "",
    ].join("\n"));
    writeFileSync(path.join(root, "lemmascript.json"), JSON.stringify({
      "dafny-preambles": {
        "extern:Math.sin": { include: "dafny/trig.dfy" },
        "extern:helper": { inline: "function {:axiom} helper(x: int): int" },
      },
    }));
    const withAxioms = runTypedInfo(tsPath, root);
    assert.equal(withAxioms.dafny.error, undefined);
    assert.deepEqual(withAxioms.dafny.axioms, []);
    assert.deepEqual(withAxioms.dafny.unprobedAxioms, [
      { line: 1, preamble: "extern:helper" },
      { line: 1, file: path.join(root, "dafny", "trig.dfy") },
    ]);
  });
});
