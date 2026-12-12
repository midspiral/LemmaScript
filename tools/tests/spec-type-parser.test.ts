import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, readdirSync, readFileSync, rmSync, statSync, writeFileSync } from "node:fs";
import { execFileSync, spawnSync } from "node:child_process";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { Project } from "ts-morph";
import { parseSpecType } from "../src/spec-type.ts";
import { parseSpecTypeKernel, tokenizeSpecType, isOptionalSpecTy } from "../src/spec-type-parser.ts";
import { extractTyFromNode } from "../src/extract-types.ts";
import type { Ty } from "../src/typedir.ts";

const REPO_ROOT = resolve(import.meta.dirname, "../..");

const oracleProject = new Project({ useInMemoryFileSystem: true });
const oracleFile = oracleProject.createSourceFile("__oracle__.ts", "");

function oracleParseTypeNode(text: string): Ty {
  oracleFile.replaceWithText(`type __t = ${text};`);
  const alias = oracleFile.getTypeAliasOrThrow("__t");
  return extractTyFromNode(alias.getTypeNodeOrThrow());
}

function collectTsFiles(dir: string): string[] {
  const out: string[] = [];
  for (const entry of readdirSync(dir)) {
    const full = join(dir, entry);
    const st = statSync(full);
    if (st.isDirectory()) {
      out.push(...collectTsFiles(full));
    } else if (entry.endsWith(".ts") && !entry.endsWith(".d.ts")) {
      out.push(full);
    }
  }
  return out;
}

function mineSpecTypesFromDir(dir: string, found: Set<string>): void {
  const files = collectTsFiles(dir);
  for (const file of files) {
    const src = readFileSync(file, "utf8");
    for (const line of src.split("\n")) {
      const idx = line.indexOf("//@");
      if (idx === -1) continue;
      const before = line.slice(0, idx).trim();
      if (before.startsWith("//")) continue;
      const body = line.slice(idx + 3).trim();

      // Trailing field/param override: `field: T; //@ type <Type>`
      // Standalone override: `//@ type <name> <Type>` (skip Dafny trait constraints like `//@ type T (==)`)
      const typeMatch = body.match(/^type\s+(.+)$/);
      if (typeMatch) {
        const rest = typeMatch[1].trim();
        if (before.length > 0) {
          if (rest !== "(==)") found.add(rest);
        } else {
          const named = rest.match(/^(?:\\result|[A-Za-z_$][\w$]*)\s+(.+)$/);
          if (named) {
            const tyText = named[1].trim();
            if (tyText !== "(==)") {
              found.add(tyText);
            }
          }
        }
      }

      // //@ havoc : <T>
      const havocMatch = body.match(/^havoc\s*:\s*(.+)$/);
      if (havocMatch) found.add(havocMatch[1].trim());

      // //@ ghost (let|const) name: <T> = ...
      const ghostMatch = body.match(/^ghost\s+(?:let|const)\s+[A-Za-z_$][\w$]*\s*:\s*([^=]+?)\s*=/);
      if (ghostMatch) found.add(ghostMatch[1].trim());

      // //@ declare-type Name = <T>
      const declAlias = body.match(/^declare-type\s+[A-Za-z_$][\w$]*\s*=\s*(.+)$/);
      if (declAlias) {
        const rhs = declAlias[1].trim();
        // Skip string-literal enum declarations handled as enum in extract.ts
        if (!/^"[^"]*"(\s*\|\s*"[^"]*")+$/.test(rhs)) {
          found.add(rhs);
        }
      }

      // //@ declare-type Name { field: T; ... }
      const declRec = body.match(/^declare-type\s+[A-Za-z_$][\w$]*\s*\{([^}]+)\}$/);
      if (declRec) {
        for (const part of declRec[1].split(/[;,]/)) {
          const fm = part.trim().match(/^[A-Za-z_$][\w$]*\??\s*:\s*(.+)$/);
          if (fm) found.add(fm[1].trim());
        }
      }

      // Quantifier binders: forall(x: T, body) or exists(x: T, body)
      for (const qm of body.matchAll(/\b(?:forall|exists)\(\s*[A-Za-z_$][\w$]*\s*:\s*([^,)]+)\s*,/g)) {
        found.add(qm[1].trim());
      }

      // Empty collection constructors in specs: new Set<T>(), new Map<K, V>()
      // Scan balanced <...> so nested generics like Map<string, Set<number>> are not truncated.
      for (const sm of body.matchAll(/\bnew\s+(Set|Map)</g)) {
        const name = sm[1];
        const openIdx = (sm.index ?? 0) + sm[0].length - 1;
        let depth = 0;
        let closeIdx = -1;
        for (let i = openIdx; i < body.length; i++) {
          if (body[i] === "<") depth++;
          else if (body[i] === ">") {
            depth--;
            if (depth === 0) { closeIdx = i; break; }
          }
        }
        if (closeIdx !== -1 && body.slice(closeIdx + 1).startsWith("()")) {
          found.add(`${name}${body.slice(openIdx, closeIdx + 1)}`);
        }
      }
    }
  }
}

test("differential: parseSpecType agrees with extractTyFromNode across all //@ type annotations in examples/ and tools/fixtures/", () => {
  const mined = new Set<string>();
  mineSpecTypesFromDir(join(REPO_ROOT, "examples"), mined);
  mineSpecTypesFromDir(join(REPO_ROOT, "tools/fixtures"), mined);
  assert.ok(mined.size >= 10, `expected at least 10 mined spec type strings, found ${mined.size}`);
  for (const text of mined) {
    assert.deepStrictEqual(
      parseSpecType(text),
      oracleParseTypeNode(text),
      `mismatch on mined spec type: ${JSON.stringify(text)}`,
    );
  }
});

test("differential: parseSpecType agrees with extractTyFromNode across comprehensive synthetic grammar matrix", () => {
  const cases = [
    // Primitives & LemmaScript spec keywords
    "number",
    "bigint",
    "boolean",
    "string",
    "void",
    "null",
    "undefined",
    "unknown",
    "any",
    "nat",
    "real",
    "int",
    // Arrays & readonly
    "number[]",
    "string[][]",
    "readonly number[]",
    "readonly (number | null)[]",
    "Array<number>",
    "ReadonlyArray<string>",
    "Array<Array<boolean>>",
    // Sets, Maps, Records
    "Set<string>",
    "ReadonlySet<number>",
    "Map<string, number>",
    "ReadonlyMap<string, Set<number[]>>",
    "Record<string, number>",
    "Record<string, Map<number, Set<string>>>",
    // Readonly<T> wrapper
    "Readonly<Foo>",
    "Readonly<number[]>",
    "Readonly<Map<string, number>>",
    // Tuples (empty, single, homogeneous, heterogeneous, readonly, trailing comma, optional elements)
    "[]",
    "[number]",
    "[number, number]",
    "[string, string, string]",
    "[string, number]",
    "[boolean, number, string]",
    "readonly [number, string]",
    "[number, string,]",
    "readonly [number, number]",
    "[number, string?]",
    "[a: number, b?: string]",
    // Unions & nullability normalization/flattening
    "number | undefined",
    "undefined | number",
    "number | null",
    "null | number",
    "number | null | undefined",
    "undefined | number | null",
    "(number | null) | undefined",
    "(number | undefined) | null",
    "(number | null) | null",
    "(number | undefined) | undefined",
    "(number | null | undefined) | undefined",
    "null | undefined",
    "undefined | null",
    "void | undefined",
    "void | null",
    "void | null | undefined",
    "(null) | undefined",
    "(undefined) | null",
    "(null) | null",
    "(undefined) | undefined",
    "true | false",
    "true | false | undefined",
    "true | false | null",
    "true | false | null | undefined",
    '"pending" | "done"',
    "'a' | 'b' | null",
    '"a" | "b" | undefined',
    '"a" | "b" | null | undefined',
    "1 | 2 | 3",
    "0 | -1 | 1 | null",
    "Foo | Bar",
    "Foo | Bar | undefined",
    "Foo | Bar | null",
    "Foo | Bar | null | undefined",
    '| "a" | "b"',
    // Literals
    "true",
    "false",
    "42",
    "-7",
    '"hello"',
    // Function types
    "() => void",
    "() => number",
    "(x: number) => boolean",
    "(a: string, b: number) => void",
    "(a: string, b?: number) => boolean",
    "((x: number) => number) | null",
    "(cb: (x: number) => boolean) => void",
    "(a: Map<string, number>, b: [string, number]) => Set<string>",
    // User / generic / dotted names & parens
    "RunnerView",
    "Box<number>",
    "Result<string, Error>",
    "Foo.Bar",
    "Foo.Bar<number>",
    "Promise<Complex>",
    "(number)",
    "((string))",
    "((number | null))[]",
  ];

  for (const text of cases) {
    assert.deepStrictEqual(
      parseSpecType(text),
      oracleParseTypeNode(text),
      `mismatch on synthetic spec type: ${JSON.stringify(text)}`,
    );
  }
});

test("parseSpecType handles named tuple elements and string literal escapes", () => {
  assert.deepStrictEqual(parseSpecType("[x: number, y: number]"), {
    kind: "array",
    elem: { kind: "int" },
  });
  assert.deepStrictEqual(parseSpecType("[key: string, value: number]"), {
    kind: "tuple",
    elems: [{ kind: "string" }, { kind: "int" }],
  });
  assert.deepStrictEqual(parseSpecType('"a\\nb" | "c\\"d"'), {
    kind: "string",
    values: ["a\nb", 'c"d'],
  });
});

test("parseSpecType fails closed with descriptive errors on malformed input", () => {
  const malformed = [
    "",
    "   ",
    "Map<string, number",
    "Set<number",
    "Set<>",
    "Map<string, >",
    "Array<number, string>",
    "ReadonlyArray<number, string>",
    "Set<number, string>",
    "Map<string>",
    "Map<string, number, boolean>",
    "Record<string>",
    "Record<string, number, boolean>",
    "(number | string",
    "(x: number => void",
    "[number, string",
    '"unterminated',
    "'unterminated",
    "number string",
    "number]",
    "number>",
    "number)",
    "number |",
    "number | | string",
    "|",
    "readonly",
    "-foo",
    "@invalid",
    "number & string",
    "Foo.",
    "() =>",
    "[first: number, ...rest: string[]]",
    "[number, ...string[]]",
    "(x: number) => asserts x is 0",
    "(x: unknown) => asserts x",
  ];

  for (const bad of malformed) {
    assert.throws(
      () => parseSpecType(bad),
      (err: unknown) => err instanceof Error && err.message.includes("Invalid spec type annotation"),
      `expected parseSpecType(${JSON.stringify(bad)}) to fail closed`,
    );
  }
});

test("verified core invariants: nullability flattening and full token consumption", () => {
  const nested = parseSpecTypeKernel("(number | null) | undefined");
  assert.equal(nested.kind, "ok");
  assert.equal(nested.ty.kind, "nullish");
  assert.equal(isOptionalSpecTy(nested.ty.inner), false);

  const toks = tokenizeSpecType("(number | null) | undefined");
  assert.equal(toks.kind, "ok");
  assert.equal(nested.nextPos, toks.tokens.length);
});

test("types.ts, spec-type*, and downstream passes do not import ts-morph or parse TS type strings", () => {
  // Exact allowlist of files under tools/src/ permitted to import ts-morph or typescript.
  const tsMorphAllowlist = new Set([
    "tools/src/config.ts",
    "tools/src/extract.ts",
    "tools/src/extract-types.ts",
    "tools/src/lexical-names.ts",
    "tools/src/lsc.ts",
    "tools/src/source-projects.ts",
  ]);
  const postResolveNoSpecTypeParse = new Set([
    "tools/src/checked-reads.ts",
    "tools/src/narrow-checks.ts",
    "tools/src/transform.ts",
  ]);

  for (const file of collectTsFiles(join(REPO_ROOT, "tools/src"))) {
    const rel = file.slice(REPO_ROOT.length + 1).replace(/\\/g, "/");
    const src = readFileSync(file, "utf8");
    if (!tsMorphAllowlist.has(rel)) {
      assert.doesNotMatch(src, /from\s+["']ts-morph["']/, `${rel} must not import ts-morph`);
      assert.doesNotMatch(src, /from\s+["']typescript["']/, `${rel} must not import typescript`);
    }
    if (postResolveNoSpecTypeParse.has(rel)) {
      assert.doesNotMatch(src, /\bparseSpecType\b/, `${rel} must consume precomputed Ty rather than calling parseSpecType`);
    }
    assert.doesNotMatch(src, /\bparseTsType\b/, `${rel} must not reference parseTsType`);
    assert.doesNotMatch(src, /\binitTypeParser\b/, `${rel} must not reference initTypeParser`);
    assert.doesNotMatch(src, /\btyToTsStr\b/, `${rel} must not reference tyToTsStr`);
    assert.doesNotMatch(src, /__lsc_type_parse__\.ts/, `${rel} must not create scratch __lsc_type_parse__.ts`);
  }
});

test("self-verification: spec-type-parser.ts is in LemmaScript-files.txt, axiom-free, and passes lsc check --backend=dafny", () => {
  const manifest = readFileSync(join(REPO_ROOT, "LemmaScript-files.txt"), "utf8")
    .split("\n")
    .map(l => l.trim())
    .filter(l => l.length > 0 && !l.startsWith("#"));
  assert.ok(manifest.includes("tools/src/spec-type-parser.ts"), "spec-type-parser.ts must be registered in LemmaScript-files.txt");

  const dfy = readFileSync(join(REPO_ROOT, "tools/src/spec-type-parser.dfy"), "utf8");
  assert.doesNotMatch(dfy, /\bassume\b/, "spec-type-parser.dfy must not contain assume");
  assert.doesNotMatch(dfy, /\bhavoc\b/, "spec-type-parser.dfy must not contain havoc");
  assert.doesNotMatch(dfy, /\{:axiom\}/, "spec-type-parser.dfy must not contain {:axiom}");

  const out = execFileSync(
    process.execPath,
    [join(REPO_ROOT, "tools/dist/lsc.js"), "check", "--backend=dafny", join(REPO_ROOT, "tools/src/spec-type-parser.ts")],
    { cwd: REPO_ROOT, encoding: "utf8" },
  );
  assert.match(out, /0 errors/, `expected Dafny verification with 0 errors, got:\n${out}`);
});

test("differential: parseSpecType agrees with TypeScript on supported string literal escapes", () => {
  const supportedEscapes = [
    String.raw`"a\\b" | "c\"d"`,
    String.raw`'a\'b' | 'c\\d'`,
    String.raw`"\n\r\t\b\f\v\0" | "plain"`,
    String.raw`"\0a" | "x"`,
    String.raw`"\x61" | "b"`,
    String.raw`"\x00\x41\x7f\xff" | "z"`,
    String.raw`"\u0061" | "b"`,
    String.raw`"\u00e9\u2603" | "snow"`,
    String.raw`"\u{61}" | "\u{000042}" | "\u{2603}"`,
    String.raw`'\u0061' | '\x62'`,
    String.raw`"\u0061" | "b" | null`,
  ];

  for (const text of supportedEscapes) {
    assert.deepStrictEqual(
      parseSpecType(text),
      oracleParseTypeNode(text),
      `string escape mismatch against TS oracle for: ${text}`,
    );
  }
});

test("fail-closed: parseSpecType rejects unsupported, malformed, surrogate, and non-BMP string escapes", () => {
  const rejectedEscapes = [
    String.raw`"\a" | "b"`,
    String.raw`"\1" | "b"`,
    String.raw`"\01" | "b"`,
    String.raw`"\00" | "b"`,
    String.raw`"\x1" | "b"`,
    String.raw`"\xGG" | "b"`,
    String.raw`"\u123" | "b"`,
    String.raw`"\uGGGG" | "b"`,
    String.raw`"\u{}" | "b"`,
    String.raw`"\u{1234567}" | "b"`,
    String.raw`"\u{110000}" | "b"`,
    String.raw`"\u{1F600}" | "b"`,
    String.raw`"\uD83D\uDE00" | "b"`,
    String.raw`"\uD800" | "b"`,
    String.raw`"\uDC00" | "b"`,
    String.raw`"\u{D800}" | "b"`,
    String.raw`"\u{DFFF}" | "b"`,
    '"raw\nnewline" | "b"',
    '"raw\rcr" | "b"',
    '"trailing\\',
  ];

  for (const bad of rejectedEscapes) {
    assert.throws(
      () => parseSpecType(bad),
      (err: unknown) => err instanceof Error && err.message.includes("Invalid spec type annotation"),
      `expected parseSpecType(${JSON.stringify(bad)}) to fail closed`,
    );
  }
});

test("differential: parseSpecType agrees with TypeScript on hex, binary, octal, separator, float, and bigint literals", () => {
  const numericCases = [
    "0",
    "42",
    "-7",
    "0x10",
    "0Xff",
    "-0x10",
    "0b101",
    "0B11",
    "-0b10",
    "0o77",
    "0O10",
    "-0o7",
    "1_000",
    "0x1_a",
    "0b10_01",
    "0o7_7",
    "3.14",
    ".5",
    "1.",
    "1e5",
    "1.5e-2",
    "1_000.5_0",
    "1_0e+2_0",
    "-3.14",
    "0n",
    "1n",
    "-1n",
    "0x10n",
    "0b101n",
    "0o77n",
    "1_000n",
    "0x10 | 0x20",
    "0b1 | 0o7 | 1_000",
    "0x10 | undefined",
    "0x10 | null",
    "1n | 2n | 0x10n",
    "1n | null",
    "1n | undefined",
  ];

  for (const text of numericCases) {
    assert.deepStrictEqual(
      parseSpecType(text),
      oracleParseTypeNode(text),
      `numeric literal mismatch against TS oracle for: ${JSON.stringify(text)}`,
    );
  }
});

test("fail-closed: parseSpecType rejects malformed numeric and bigint literals", () => {
  const malformedNumbers = [
    "0x",
    "0X",
    "0b",
    "0o",
    "0x10g",
    "0b102",
    "0o78",
    "010",
    "0_1",
    "0x_1",
    "0x1_",
    "0x1__2",
    "1_",
    "1__2",
    "1._2",
    "1_.2",
    "1e_2",
    "1e2_",
    "1e",
    "1e+",
    "1.5n",
    "1e5n",
    "1.2.3",
    "10foo",
    "1n2",
    ".5n",
    "0x10_n",
  ];

  for (const bad of malformedNumbers) {
    assert.throws(
      () => parseSpecType(bad),
      (err: unknown) => err instanceof Error && err.message.includes("Invalid spec type annotation"),
      `expected parseSpecType(${JSON.stringify(bad)}) to fail closed`,
    );
  }
});

function runLscDafnyTemp(source: string): { status: number | null; stdout: string; stderr: string } {
  const dir = mkdtempSync(join(tmpdir(), "lsc-spec-parser-"));
  try {
    const file = join(dir, "case.ts");
    writeFileSync(file, source, "utf8");
    const res = spawnSync(
      process.execPath,
      [join(REPO_ROOT, "tools/dist/lsc.js"), "check", "--backend=dafny", file],
      { cwd: REPO_ROOT, encoding: "utf8" },
    );
    return { status: res.status, stdout: res.stdout ?? "", stderr: res.stderr ?? "" };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("e2e dafny: escaped string literal union in //@ type decodes accurately for record indexing and fails closed on invalid escapes", () => {
  // Parameter override `//@ type k "\u0061"|"b"` bypasses TS extraction and
  // runs `parseSpecType`. `r[k]` lowers via `tryRecordIndexByEnum` only when
  // every decoded member matches a field of `Pair`:
  // - With "\u0061" decoded as "a", `r[k]` lowers to `k == "a" ? r.a : r.b`.
  // - If "\u0061" mis-decoded as "u0061", `r[k]` would fail to match field `a`.
  const validIndex = runLscDafnyTemp(`
interface Pair {
  a: number;
  b: number;
}

//@ type k "\\u0061"|"b"
//@ requires r.a === 10 && r.b === 20
//@ ensures \\result === 10 || \\result === 20
export function lookup(r: Pair, k: "a" | "b"): number {
  return r[k];
}
`);
  assert.equal(
    validIndex.status,
    0,
    `valid record lookup with \\u0061 key union should verify cleanly:\n${validIndex.stdout}\n${validIndex.stderr}`,
  );
  assert.match(validIndex.stdout, /0 errors/);

  // Adversarial false postcondition: `r.a === -1` is reachable when `k === "a"`.
  const falseContract = runLscDafnyTemp(`
interface Pair {
  a: number;
  b: number;
}

//@ type k "\\u0061"|"b"
//@ requires r.a === -1 && r.b === 20
//@ ensures \\result === 20
export function badLookup(r: Pair, k: "a" | "b"): number {
  return r[k];
}
`);
  assert.notEqual(
    falseContract.status,
    0,
    `false postcondition with \\u0061 key union must fail Dafny verification:\n${falseContract.stdout}\n${falseContract.stderr}`,
  );
  assert.match(falseContract.stdout + falseContract.stderr, /postcondition could not be proved/i);

  const unsupportedEscape = runLscDafnyTemp(`
//@ type "\\1" | "b"
type Bad = string;

//@ ensures \\result === 1
export function rejected(k: Bad): number {
  return 1;
}
`);
  assert.notEqual(unsupportedEscape.status, 0, "unsupported string escape must fail closed");
  assert.match(unsupportedEscape.stdout + unsupportedEscape.stderr, /Invalid spec type annotation/);
});

test("e2e dafny: hex and bigint numeric literal unions in //@ type verify cleanly", () => {
  const res = runLscDafnyTemp(`
//@ type 0x10 | 0x20
type HexCode = number;

//@ ensures \\result >= 0
export function hexArg(x: HexCode): number {
  return x >= 0 ? x : -x;
}

//@ type 0x10n | 0x20n
type BigHex = bigint;

//@ ensures \\result === y
export function bigintArg(y: BigHex): bigint {
  return y;
}
`);
  assert.equal(
    res.status,
    0,
    `hex and bigint literal unions in //@ type should verify cleanly:\n${res.stdout}\n${res.stderr}`,
  );
  assert.match(res.stdout, /0 errors/);
});
