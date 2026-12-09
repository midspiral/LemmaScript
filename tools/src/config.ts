/**
 * LemmaScript project configuration.
 *
 * Config is discovered per source file, validated from one registry, then
 * layered with eligible file directives before consumers see a resolved set.
 * Filesystem policy stays here/lsc.ts; extractors and emitters receive options.
 */

import { existsSync, readFileSync } from "fs";
import path from "path";
import { ts } from "ts-morph";

export const DAFNY_PREAMBLE_KEYS = [
  "OptionType",
  "NullishType",
  "UnknownType",
  "SetToSeq",
  "Pow2",
  "BitAnd",
  "BitOr",
  "JSFloorDiv",
  "JSRem",
  "JSTruncDiv",
  "JSStringLt",
  "CeilReal",
  "FloorReal",
  "IsSafeIntegerReal",
  "TruncReal",
  "SeqIndexOf",
  "SeqFindIndex",
  "SeqFindLastIndex",
  "SeqFilter",
  "SeqAll",
  "SeqFoldLeft",
  "SeqFilterSome",
  "CallbackIndices",
  "SeqFind",
  "SeqFindLast",
  "SeqFlatten",
  "SeqJoin",
  "SafeSlice",
  "StringIndexOf",
  "StringLastIndexOf",
  "StringSearchPosition",
  "StringStartsWithAt",
  "StringEndsWithAt",
  "StringSplit",
  "SeqSort",
  "SeqSortBy",
  "StringTrim",
  "StringIsAscii",
  "StringToLower",
  "StringToUpper",
  "StringFromCharCode",
  "StringRepeat",
  "NatToString",
  "IntToString",
  "MathAbs",
  "MathMin",
  "MathMax",
  "MathAbsReal",
  "MathMinReal",
  "MathMaxReal",
  "MaxOfSeq",
  "MinOfSeq",
  "MaxOfSeqReal",
  "MinOfSeqReal",
  "SeqIntToReal",
  "Perm",
  "SetFromSeq",
  "SeqDistinct",
] as const;

export type DafnyPreambleKey = (typeof DAFNY_PREAMBLE_KEYS)[number];
const DAFNY_PREAMBLE_KEY_SET: ReadonlySet<string> = new Set(DAFNY_PREAMBLE_KEYS);

export interface DafnyPreambleOverride {
  readonly include?: string;
  readonly inline?: string;
}

export type DafnyPreambleOverrides = Readonly<Partial<Record<DafnyPreambleKey, DafnyPreambleOverride>>>;

export interface ResolvedDafnyPreamble {
  readonly include?: string;
  readonly includeAbs?: string;
  readonly includeConfig?: string;
  readonly inline?: string;
}

export type ResolvedDafnyPreambles = Readonly<Partial<Record<DafnyPreambleKey, ResolvedDafnyPreamble>>>;

export const OPTION_SPECS = {
  "extern-default": {
    type: "enum",
    values: ["pure", "impure"],
    default: "pure",
    fileOverride: true,
    description: "Default model for externs without //@ pure or //@ impure.",
  },
  "safe-slice": {
    type: "boolean",
    default: false,
    fileOverride: true,
    directiveAliases: ["safe-slice"],
    description: "Use JavaScript-clamping semantics for two-argument array slice.",
  },
  "proof-dir": {
    type: "path",
    default: null,
    fileOverride: false,
    description: "Directory for Dafny artifacts, relative to lemmascript.json.",
  },
  "proof-files": {
    type: "proof-files",
    default: {},
    fileOverride: false,
    description: "Additional Dafny files to verify with each source, relative to lemmascript.json.",
  },
  "string-semantics": {
    type: "enum",
    values: ["unicode-scalar", "javascript-utf16"],
    default: "unicode-scalar",
    fileOverride: true,
    description: "Which model of JavaScript strings a Dafny proof is made under.",
  },
  "dafny-library": {
    type: "enum",
    values: ["stdlib", "local"],
    default: "stdlib",
    fileOverride: true,
    description: "Use Dafny's standard library or generated local helpers for collection operations.",
  },
  "dafny-preambles": {
    type: "dafny-preambles",
    default: {},
    fileOverride: false,
    description: "Per-identifier overrides for generated Dafny helper preambles (include .dfy file and/or inline Dafny).",
  },
  "run-log": {
    type: "boolean",
    default: true,
    fileOverride: false,
    description: "Record lsc check and regen runs in .lemmascript/.",
  },
  "unread-annotations": {
    type: "enum",
    values: ["off", "warn", "error"],
    default: "warn",
    fileOverride: true,
    description: "What lsc does with a //@ annotation it does not read: ignore it, warn, or fail.",
  },
} as const;

type OptionSpecs = typeof OPTION_SPECS;
type OptionValue<S> =
  S extends { type: "boolean" } ? boolean :
  S extends { type: "enum"; values: readonly (infer V extends string)[] } ? V :
  S extends { type: "path" } ? string | null :
  S extends { type: "proof-files" } ? Readonly<Record<string, readonly string[]>> :
  S extends { type: "dafny-preambles" } ? DafnyPreambleOverrides :
  never;

export type LscOptions = {
  readonly [K in keyof OptionSpecs]: OptionValue<OptionSpecs[K]>;
};
export type ExplicitOptions = Partial<LscOptions>;

export const DEFAULT_OPTIONS = Object.freeze(Object.fromEntries(
  Object.entries(OPTION_SPECS).map(([key, spec]) => [key, spec.default]),
)) as LscOptions;

type AnyOptionSpec = OptionSpecs[keyof OptionSpecs];
const KNOWN_KEYS = Object.keys(OPTION_SPECS) as (keyof OptionSpecs)[];
const CONFIG_CACHE = new Map<string, ExplicitOptions>();

function fail(source: string, message: string): never {
  throw new Error(`${source}: ${message}`);
}

function isKnownKey(key: string): key is keyof OptionSpecs {
  return Object.hasOwn(OPTION_SPECS, key);
}

function relativePath(raw: unknown, key: string, source: string): string {
  if (typeof raw !== "string" || raw.trim().length === 0) {
    fail(source, `option '${key}' must be a non-empty relative path`);
  }
  if (path.isAbsolute(raw)) fail(source, `option '${key}' must be relative to lemmascript.json`);
  return raw;
}

/** Validate one option against the registry and return its typed value. */
export function parseOptionValue<K extends keyof LscOptions>(key: K, raw: unknown, source: string): LscOptions[K];
export function parseOptionValue(key: keyof LscOptions, raw: unknown, source: string): LscOptions[keyof LscOptions] {
  const spec = OPTION_SPECS[key] as AnyOptionSpec;
  if (spec.type === "boolean") {
    if (typeof raw !== "boolean") fail(source, `option '${key}' must be true or false`);
    return raw;
  }
  if (spec.type === "enum") {
    if (typeof raw !== "string" || !(spec.values as readonly string[]).includes(raw)) {
      fail(source, `option '${key}' must be one of: ${spec.values.join(", ")}`);
    }
    return raw;
  }
  if (spec.type === "proof-files") {
    if (!raw || typeof raw !== "object" || Array.isArray(raw)) {
      fail(source, "'proof-files' must map source paths to arrays of .dfy paths");
    }
    const files: Record<string, string[]> = Object.create(null);
    for (const [name, paths] of Object.entries(raw)) {
      const file = path.normalize(relativePath(name, key, source));
      if (Object.hasOwn(files, file)) fail(source, `duplicate source '${name}' in proof-files`);
      if (!Array.isArray(paths)) fail(source, `proof-files['${name}'] must be an array of .dfy paths`);
      files[file] = [...new Set(paths.map(value => {
        const proof = relativePath(value, key, source);
        if (path.extname(proof) !== ".dfy") fail(source, `expected a .dfy file for '${name}', got '${proof}'`);
        return path.normalize(proof);
      }))];
    }
    return files;
  }
  if (spec.type === "dafny-preambles") {
    if (!raw || typeof raw !== "object" || Array.isArray(raw)) {
      fail(source, "'dafny-preambles' must map preamble identifiers to override objects");
    }
    const overrides: Partial<Record<DafnyPreambleKey, DafnyPreambleOverride>> = {};
    for (const [name, entry] of Object.entries(raw as Record<string, unknown>)) {
      if (!DAFNY_PREAMBLE_KEY_SET.has(name)) {
        fail(source, `unknown preamble '${name}' in 'dafny-preambles' (known preambles: ${DAFNY_PREAMBLE_KEYS.join(", ")})`);
      }
      if (!entry || typeof entry !== "object" || Array.isArray(entry)) {
        fail(source, `dafny-preambles['${name}'] must be an object with 'include' and/or 'inline'`);
      }
      const record = entry as Record<string, unknown>;
      for (const field of Object.keys(record)) {
        if (field !== "include" && field !== "inline") {
          fail(source, `unknown field '${field}' in dafny-preambles['${name}'] (expected 'include' and/or 'inline')`);
        }
      }
      let include: string | undefined;
      if ("include" in record) {
        const rel = relativePath(record.include, `dafny-preambles['${name}'].include`, source);
        if (path.extname(rel) !== ".dfy") {
          fail(source, `expected a .dfy file for dafny-preambles['${name}'].include, got '${rel}'`);
        }
        include = path.normalize(rel);
      }
      let inline: string | undefined;
      if ("inline" in record) {
        if (typeof record.inline === "string") {
          if (record.inline.trim().length === 0) {
            fail(source, `dafny-preambles['${name}'].inline must be a non-empty string or array of strings`);
          }
          inline = record.inline;
        } else if (Array.isArray(record.inline) && record.inline.length > 0 && record.inline.every(line => typeof line === "string")) {
          const joined = record.inline.join("\n");
          if (joined.trim().length === 0) {
            fail(source, `dafny-preambles['${name}'].inline must be a non-empty string or array of strings`);
          }
          inline = joined;
        } else {
          fail(source, `dafny-preambles['${name}'].inline must be a non-empty string or array of strings`);
        }
      }
      if (include === undefined && inline === undefined) {
        fail(source, `dafny-preambles['${name}'] must specify 'include' and/or 'inline'`);
      }
      overrides[name as DafnyPreambleKey] = {
        ...(include !== undefined ? { include } : {}),
        ...(inline !== undefined ? { inline } : {}),
      };
    }
    return overrides;
  }
  return relativePath(raw, key, source);
}

/** Validate a parsed lemmascript.json object, returning only explicitly set keys. */
export function validateOptions(raw: unknown, source: string): ExplicitOptions {
  if (raw === null || typeof raw !== "object" || Array.isArray(raw)) {
    fail(source, "expected a JSON object");
  }
  const out: Record<string, unknown> = {};
  for (const [key, value] of Object.entries(raw as Record<string, unknown>)) {
    if (key === "$schema") continue;
    if (!isKnownKey(key)) {
      fail(source, `unknown option '${key}' (known options: ${KNOWN_KEYS.join(", ")})`);
    }
    out[key] = parseOptionValue(key, value, source);
  }
  return out as ExplicitOptions;
}

function parseDirectiveValue(key: keyof OptionSpecs, text: string, source: string): LscOptions[typeof key] {
  const spec = OPTION_SPECS[key] as AnyOptionSpec;
  if (spec.type === "boolean") {
    if (text !== "true" && text !== "false") fail(source, `option '${key}' must be true or false`);
    return (text === "true") as LscOptions[typeof key];
  }
  if (spec.type === "enum") return parseOptionValue(key, text, source);
  // Config-only today, but keep the diagnostic precise if a future path is
  // made file-overridable.
  return parseOptionValue(key, text, source);
}

/**
 * Find comment lines and the comment on each, marking those that occur before
 * any code.
 *
 * Use the parsed syntax tree to skip strings, regexes, and template text.
 * Without those boundaries, the scanner can read /[/*]/ as a block comment
 * or treat a template's closing backtick as the start of another template.
 */
export function* fileCommentLines(sourceText: string): Generator<{ text: string; comment: string; index: number; inLeadingRegion: boolean }> {
  // Normalize once so a leading BOM also works before a shebang.
  sourceText = sourceText.replace(/^\uFEFF/, "");
  const lines = sourceText.split(/\r\n|[\n\r\u2028\u2029]/);
  const sourceFile = ts.createSourceFile(
    "lemmascript-options.ts", sourceText, ts.ScriptTarget.Latest, false, ts.ScriptKind.TS,
  );
  const literalEnds = new Map<number, number>();
  const visit = (node: ts.Node): void => {
    if (ts.isStringLiteral(node) || ts.isRegularExpressionLiteral(node) || ts.isTemplateLiteralToken(node)) {
      // Skip template text, keeping real comments inside ${...} visible.
      // Missing recovery tokens must not send the scanner back to its start.
      const start = node.getStart(sourceFile);
      if (node.end > start) literalEnds.set(start, node.end);
    }
    ts.forEachChild(node, visit);
  };
  visit(sourceFile);

  const scanner = ts.createScanner(
    ts.ScriptTarget.Latest, false, ts.LanguageVariant.Standard, sourceText,
  );
  let inLeadingRegion = true;
  for (let token = scanner.scan(); token !== ts.SyntaxKind.EndOfFileToken; token = scanner.scan()) {
    if (token === ts.SyntaxKind.SingleLineCommentTrivia || token === ts.SyntaxKind.MultiLineCommentTrivia) {
      const firstLine = sourceFile.getLineAndCharacterOfPosition(scanner.getTokenStart()).line;
      const lastLine = sourceFile.getLineAndCharacterOfPosition(scanner.getTokenEnd() - 1).line;
      const comment = scanner.getTokenText();
      for (let index = firstLine; index <= lastLine; index++) {
        yield { text: lines[index], comment, index, inLeadingRegion };
      }
    } else if (token !== ts.SyntaxKind.WhitespaceTrivia && token !== ts.SyntaxKind.NewLineTrivia &&
               token !== ts.SyntaxKind.ShebangTrivia) {
      inLeadingRegion = false;
      const end = literalEnds.get(scanner.getTokenStart());
      if (end !== undefined) scanner.resetTokenState(end);
    }
  }
}

const OPTION_DIRECTIVE = /^[ \t]*\/\/@[ \t]+option(?:[ \t]+(.*?))?[ \t]*$/;
const ALIAS_DIRECTIVE = /^[ \t]*\/\/@[ \t]+([A-Za-z][A-Za-z0-9-]*)[ \t]*$/;

/** The option a legacy alias such as `//@ safe-slice` sets, if `line` is one. */
function aliasedOption(line: string): keyof OptionSpecs | undefined {
  const alias = line.match(ALIAS_DIRECTIVE)?.[1];
  if (alias === undefined) return undefined;
  return KNOWN_KEYS.find(key => "directiveAliases" in OPTION_SPECS[key] &&
    (OPTION_SPECS[key].directiveAliases as readonly string[]).includes(alias));
}

/** Whether `parseFileOptions` reads `line` as an option directive or a legacy alias. */
export function isOptionDirective(line: string): boolean {
  return OPTION_DIRECTIVE.test(line) || aliasedOption(line) !== undefined;
}

/** Parse top-of-file `//@ option key value` directives and legacy aliases. */
export function parseFileOptions(sourceText: string, source: string): ExplicitOptions {
  const seen = new Map<keyof OptionSpecs, number>();
  const out: Record<string, unknown> = {};

  const setOption = (key: keyof OptionSpecs, value: LscOptions[typeof key], line: number): void => {
    const previous = seen.get(key);
    if (previous !== undefined) {
      fail(`${source}:${line}`, `duplicate option '${key}' (first set on line ${previous})`);
    }
    seen.set(key, line);
    out[key] = value;
  };

  const parseLine = (lineText: string, index: number, inLeadingRegion: boolean): void => {
    const line = index + 1;
    const optionMatch = lineText.match(OPTION_DIRECTIVE);
    if (optionMatch) {
      if (!inLeadingRegion) fail(`${source}:${line}`, "//@ option directives must appear before the first source statement");
      const parts = (optionMatch[1] ?? "").trim().split(/\s+/).filter(Boolean);
      if (parts.length !== 2) fail(`${source}:${line}`, "expected //@ option <key> <value>");
      const [rawKey, rawValue] = parts;
      if (!isKnownKey(rawKey)) {
        fail(`${source}:${line}`, `unknown option '${rawKey}' (known options: ${KNOWN_KEYS.join(", ")})`);
      }
      const spec = OPTION_SPECS[rawKey];
      if (!spec.fileOverride) fail(`${source}:${line}`, `option '${rawKey}' is config-only`);
      setOption(rawKey, parseDirectiveValue(rawKey, rawValue, `${source}:${line}`), line);
      return;
    }

    // Legacy aliases retain their pre-config placement behavior. New generic
    // option directives are deliberately restricted to the file preamble.
    const key = aliasedOption(lineText);
    if (key) setOption(key, true as LscOptions[typeof key], line);
  };

  for (const { text, index, inLeadingRegion } of fileCommentLines(sourceText)) {
    parseLine(text, index, inLeadingRegion);
  }
  return out as ExplicitOptions;
}

/** Apply defaults, check option compatibility, and freeze the resolved configuration. */
export function resolveOptions(explicit: ExplicitOptions, source: string): LscOptions {
  const options = { ...DEFAULT_OPTIONS, ...explicit };
  // Dafny's precompiled standard library uses Unicode-scalar characters.
  if (options["string-semantics"] === "javascript-utf16" && options["dafny-library"] === "stdlib") {
    fail(source, '"string-semantics": "javascript-utf16" is incompatible with "dafny-library": "stdlib"; set "dafny-library": "local" explicitly');
  }
  return Object.freeze(options);
}

/** Find `fileName` at or above `fromPath`. */
export function findUp(fileName: string, fromPath: string, fromIsDirectory = false): string | null {
  let dir = fromIsDirectory ? path.resolve(fromPath) : path.dirname(path.resolve(fromPath));
  while (true) {
    const candidate = path.join(dir, fileName);
    if (existsSync(candidate)) return candidate;
    const parent = path.dirname(dir);
    if (parent === dir) return null;
    dir = parent;
  }
}

/** Discover, parse, and validate a config without materializing defaults. */
export function loadConfigOptions(
  sourcePath: string,
  configPath?: string,
): { explicit: ExplicitOptions; configFile: string | null } {
  const configFile = configPath ? path.resolve(configPath) : findUp("lemmascript.json", sourcePath);
  if (!configFile) return { explicit: {}, configFile: null };
  if (!existsSync(configFile)) fail(configFile, "config file not found");

  const cached = CONFIG_CACHE.get(configFile);
  if (cached) return { explicit: { ...cached }, configFile };

  let parsed: unknown;
  try {
    parsed = JSON.parse(readFileSync(configFile, "utf8"));
  } catch (err) {
    const detail = err instanceof Error ? err.message : String(err);
    fail(configFile, `invalid JSON (${detail})`);
  }
  const explicit = validateOptions(parsed, configFile);
  CONFIG_CACHE.set(configFile, explicit);
  return { explicit: { ...explicit }, configFile };
}

export function resolveDafnyProofFiles(sourcePath: string, configFile: string | null, options: LscOptions): string[] {
  if (!configFile) return [];
  const dir = path.dirname(configFile);
  const source = path.relative(dir, sourcePath);
  const files = options["proof-files"];
  return Object.hasOwn(files, source) ? files[source].map(file => path.resolve(dir, file)) : [];
}

/** Resolve configured Dafny preamble overrides against `configFile` and `artifactDir`. */
export function resolveDafnyPreambles(
  configFile: string | null,
  artifactDir: string,
  options: LscOptions,
): ResolvedDafnyPreambles {
  const preambles = options["dafny-preambles"];
  const resolved: Partial<Record<DafnyPreambleKey, ResolvedDafnyPreamble>> = {};
  const absArtifactDir = path.resolve(artifactDir);
  const configDir = configFile ? path.dirname(path.resolve(configFile)) : null;
  for (const key of DAFNY_PREAMBLE_KEYS) {
    const entry = preambles[key];
    if (!entry) continue;
    if (entry.include !== undefined) {
      if (!configDir) {
        fail("dafny-preambles", `dafny-preambles['${key}'].include requires a lemmascript.json file`);
      }
      const includeAbs = path.resolve(configDir, entry.include);
      const include = path.relative(absArtifactDir, includeAbs).split(path.sep).join("/");
      resolved[key] = {
        include,
        includeAbs,
        includeConfig: entry.include,
        ...(entry.inline !== undefined ? { inline: entry.inline } : {}),
      };
    } else {
      resolved[key] = { inline: entry.inline };
    }
  }
  return resolved;
}

/** Resolve the directory containing one source file's Dafny companions. */
export function resolveDafnyArtifactDir(
  sourcePath: string,
  configFile: string | null,
  options: LscOptions,
): string {
  const source = path.resolve(sourcePath);
  const proofDir = options["proof-dir"];
  if (proofDir === null) return path.dirname(source);
  if (!configFile) fail(source, "proof-dir requires a lemmascript.json file");

  const configDir = path.dirname(path.resolve(configFile));
  const relativeSource = path.relative(configDir, source);
  if (relativeSource === ".." || relativeSource.startsWith(`..${path.sep}`) || path.isAbsolute(relativeSource)) {
    fail(source, `is outside the config directory ${configDir}; cannot map proof-dir`);
  }
  const proofRoot = path.resolve(configDir, proofDir);
  return path.join(proofRoot, path.dirname(relativeSource));
}
