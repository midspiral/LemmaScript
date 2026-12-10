/**
 * Structured metadata for built-in axiomatic Dafny preambles and fail-closed
 * token scanning for user `dafny-preambles` overrides.
 *
 * `lsc` never parses arbitrary Dafny declarations:
 * - `//@ extern` (and cross-file auto-externs) are recorded directly from the
 *   typed IR during `dafny-emit.ts`.
 * - The 5 built-in axiomatic preambles live in `BUILTIN_PREAMBLE_AXIOMS` below
 *   (unit-tested for exact parity with `PREAMBLE_CODE`).
 * - User `dafny-preambles` overrides (`inline` or `include`d `.dfy` files) are
 *   scanned with `lexDafny` for any `{:axiom}` or `@Axiom` token so custom
 *   axioms are never silently omitted from `lsc info --typed`.
 */

import type { DafnyPreambleKey } from "./dafny-preambles.js";
import { lexDafny } from "./dafny-proof-additions.js";

export type DafnyAxiomKind = "function" | "method";
export type DafnyAxiomSource = "extern" | "preamble";

export interface DafnyAxiomParam {
  readonly name: string;
  readonly type: string;
}

export interface DafnyAxiomInfo {
  readonly name: string;
  readonly kind: DafnyAxiomKind;
  readonly source: DafnyAxiomSource;
  readonly typeParams: readonly string[];
  readonly params: readonly DafnyAxiomParam[];
  readonly returnType: string;
  readonly returns: readonly DafnyAxiomParam[];
  readonly requires: readonly string[];
}

export interface UnprobedAxiom {
  readonly line: number;
  readonly file?: string;
  readonly preamble?: string;
}

/** Static metadata for every built-in `PREAMBLE_CODE` entry that declares `{:axiom}`. */
export const BUILTIN_PREAMBLE_AXIOMS: Readonly<Partial<Record<DafnyPreambleKey, readonly DafnyAxiomInfo[]>>> = {
  StringSplit: [{
    name: "StringSplit",
    kind: "function",
    source: "preamble",
    typeParams: [],
    params: [{ name: "s", type: "string" }, { name: "d", type: "string" }],
    returnType: "seq<string>",
    returns: [],
    requires: ["|d| > 0"],
  }],
  SeqSort: [{
    name: "SeqSort",
    kind: "function",
    source: "preamble",
    typeParams: ["T(==,!new)"],
    params: [{ name: "s", type: "seq<T>" }],
    returnType: "seq<T>",
    returns: [],
    requires: [],
  }],
  SeqSortBy: [{
    name: "SeqSortBy",
    kind: "function",
    source: "preamble",
    typeParams: ["T(==,!new)"],
    params: [{ name: "s", type: "seq<T>" }, { name: "cmp", type: "(T, T) -> int" }],
    returnType: "seq<T>",
    returns: [],
    requires: [
      "forall a: T, b: T :: cmp(a, b) <= 0 || cmp(b, a) <= 0",
      "forall a: T, b: T, c: T :: cmp(a, b) <= 0 && cmp(b, c) <= 0 ==> cmp(a, c) <= 0",
    ],
  }],
  StringToLower: [{
    name: "StringToLower",
    kind: "function",
    source: "preamble",
    typeParams: [],
    params: [{ name: "s", type: "string" }],
    returnType: "string",
    returns: [],
    requires: [],
  }],
  StringToUpper: [{
    name: "StringToUpper",
    kind: "function",
    source: "preamble",
    typeParams: [],
    params: [{ name: "s", type: "string" }],
    returnType: "string",
    returns: [],
    requires: [],
  }],
};

/**
 * Find every `{:axiom}` or `@Axiom` token in Dafny `text` (ignoring comments
 * and string/char literals via `lexDafny`). Used to flag unprobed axioms inside
 * user `dafny-preambles` overrides without attempting to parse arbitrary Dafny.
 */
export function findAxiomTokens(
  text: string,
  meta: { file?: string; preamble?: string } = {},
): UnprobedAxiom[] {
  const tokens = lexDafny(text);
  const hits: UnprobedAxiom[] = [];
  for (let k = 0; k < tokens.length; k++) {
    const t = tokens[k].text;
    const next = tokens[k + 1]?.text;
    if ((t === "{:" && next === "axiom") || (t === "@" && next === "Axiom")) {
      hits.push({
        line: tokens[k].line + 1,
        ...(meta.file !== undefined ? { file: meta.file } : {}),
        ...(meta.preamble !== undefined ? { preamble: meta.preamble } : {}),
      });
    }
  }
  return hits;
}
