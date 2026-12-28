/**
 * Raw IR — structured AST for expressions and statements.
 *
 * Produced by the extract phase (ts-morph → RawExpr for body expressions)
 * and the specparser (annotation strings → RawExpr for spec expressions).
 *
 * Layer 1: structured (no strings for expressions)
 * Layer 2 (planned): add Ty to each node
 */

import type { Ty } from "./typedir.js";

// ── Expressions ──────────────────────────────────────────────

/** Source text of a BigInt literal → the canonical decimal string stored in a
 *  `bigint` node. Shared by the body extractor and the spec parser so both
 *  sides of a function (code and `//@ ` annotations) agree exactly.
 *
 *  A BigInt literal must never pass through `Number`/`parseInt`: `9007199254740993n`
 *  and `9007199254740992n` are distinct values that collapse to the same double.
 *  Hence the string payload — it also keeps the raw IR `JSON.stringify`-able,
 *  which `lsc extract` relies on. */
export function normalizeBigIntLiteral(text: string): string {
  const withoutSuffix = text.endsWith("n") ? text.slice(0, -1) : text;
  // BigInt() understands decimal, hex, binary, and octal; numeric separators
  // are source syntax and must be stripped first.
  return BigInt(withoutSuffix.replace(/_/g, "")).toString(10);
}

export type RawObjectEntry =
  | { kind: "spread"; expr: RawExpr }
  | { kind: "field"; name: string; value: RawExpr }
  | { kind: "computed"; key: RawExpr; value: RawExpr };

/** Fold an object literal's entries in source order into Raw IR. Shared by the
 *  body extractor and the spec parser so code and `//@` annotations agree:
 *  - `{ ...c }` stays `{ kind: "record", spread: c, fields: [] }` until resolve
 *    checks `c`'s type (so an optional/nullish spread isn't erased to `c`).
 *  - `{ ...{ kind: "a", x: 0 }, kind: "b" }` preserves the spread boundary
 *    instead of flattening outer fields into the spread literal.
 *  - `{ ...a, ...b }` folds to `recordMerge`; later keys of the same literal
 *    override earlier ones. */
export function foldObjectLiteral(entries: RawObjectEntry[]): RawExpr {
  let acc: RawExpr | null = null;
  for (const entry of entries) {
    if (entry.kind === "spread") {
      if (acc === null) {
        acc = { kind: "record", spread: entry.expr, fields: [] };
      } else {
        const base: RawExpr = acc.kind === "record" && acc.spread !== null && acc.fields.length === 0
          ? acc.spread
          : acc;
        acc = { kind: "recordMerge", base, override: entry.expr };
      }
    } else if (entry.kind === "field") {
      acc = acc && acc.kind === "record"
        ? {
            kind: "record",
            spread: acc.spread,
            fields: [...acc.fields.filter(f => f.name !== entry.name), { name: entry.name, value: entry.value }],
          }
        : { kind: "record", spread: acc, fields: [{ name: entry.name, value: entry.value }] };
    } else {
      const base: RawExpr = acc ?? { kind: "record", spread: null, fields: [] };
      acc = { kind: "call", fn: { kind: "field", obj: base, field: "set" }, args: [entry.key, entry.value], nonMutating: true };
    }
  }
  return acc ?? { kind: "record", spread: null, fields: [] };
}

/** A step in an optional chain — what to do with the binder after `?.`.
 *  field: `?.foo` or `.foo` after `?.`.
 *  call:  `?.foo()` or `.foo()` / `()` after `?.`.
 *  index: `?.[i]` or `[i]` after `?.`. */
export type RawChainStep =
  | { kind: "field"; name: string }
  | { kind: "call"; args: RawExpr[] }
  | { kind: "index"; idx: RawExpr };

export type RawExpr =
  | { kind: "var"; name: string; freshClone?: true }
  | { kind: "num"; value: number }
  | { kind: "bigint"; value: string }   // BigInt literal (123n) — canonical decimal, no `n`
  | { kind: "str"; value: string }
  | { kind: "bool"; value: boolean }
  | { kind: "binop"; op: string; left: RawExpr; right: RawExpr }
  | { kind: "unop"; op: string; expr: RawExpr }
  /** `nonMutating`: a synthesized `.delete()` / `.set()` that copies its receiver (object rest / spread).
   *  `intrinsic`: compiler-synthesized call (e.g. `Math.max(...xs)` → `MaxOfSeq`).
   *  `intrinsicNumeric`: TS checker proved the single argument to bare `Number`/`BigInt` is unambiguously numeric. */
  | { kind: "call"; fn: RawExpr; args: RawExpr[]; freshClone?: true; nonMutating?: true; intrinsic?: true; intrinsicNumeric?: true }
  | { kind: "index"; obj: RawExpr; idx: RawExpr; freshClone?: true }
  /** `intrinsicField`: TS checker proved the receiver of `.length`/`.size` is unambiguously a built-in array/string/map/set. */
  | { kind: "field"; obj: RawExpr; field: string; freshClone?: true; intrinsicField?: "size" | "length" | "collectionSize" }
  | { kind: "record"; spread: RawExpr | null; fields: { name: string; value: RawExpr }[]; assertedTsType?: string; assertedType?: Ty }
  | { kind: "recordMerge"; base: RawExpr; override: RawExpr }   // { ...base, ...override } — field-wise merge; resolve expands to a record using the result type's fields
  | { kind: "arrayLiteral"; elems: RawExpr[] }
  | { kind: "lambda"; params: RawLambdaParam[]; body: RawExpr | RawStmt[]; returnTsType?: string; returnTy?: Ty }
  | { kind: "conditional"; cond: RawExpr; then: RawExpr; else: RawExpr }  // ternary ? :
  | { kind: "optChain"; obj: RawExpr; chain: RawChainStep[] }   // obj?.field, obj?.foo(), obj?.[i], obj?.foo.bar — single-eval
  | { kind: "nullish"; left: RawExpr; right: RawExpr }   // a ?? b — single-eval; narrow rewrites to someMatch
  | { kind: "emptyCollection"; collectionType: "Map" | "Set"; tsType: string; type?: Ty; initElems?: RawExpr[]; fromSpec?: true }  // new Map<K,V>() / new Set<T>()
  | { kind: "setFromArray"; expr: RawExpr; elemType?: Ty; freshClone?: true }  // new Set(arr)
  | { kind: "setClone"; expr: RawExpr; elemType?: Ty; freshClone?: true }      // new Set(existingSet)
  | { kind: "spread"; expr: RawExpr; freshClone?: true }        // ...expr inside [...] or Math.max/min(...)
  | { kind: "nonNull"; expr: RawExpr }   // expr! (non-null assertion)
  // Spec-only (from //@ annotations, produced by specparser):
  | { kind: "result" }                                    // \result
  | { kind: "forall"; var: string; varType: string; body: RawExpr }
  | { kind: "exists"; var: string; varType: string; body: RawExpr }
  // Havoc — nondeterministic value (from //@ havoc annotation):
  | { kind: "havoc"; tsType: string; type?: Ty }

// ── Statements ───────────────────────────────────────────────

/** Preserve source binding operations until a call supplies its arguments. */
export interface RawLambdaParam {
  name: string;
  tsType?: string;
  type?: Ty;
  /** Parameter-scope type, available before default initializers are resolved. */
  inferredTsType?: string;
  inferredType?: Ty;
  rest?: true;
  defaultValue?: RawExpr;
}

export interface RawLet {
  // tsType: explicit source annotation when present (`const x: T = ...`),
  // otherwise null — resolve infers from the initializer. Letting ts-morph's
  // inferred type string leak in here was unsafe for brownfield code where
  // the imported declaration's shape collapses to `any` (e.g. complex
  // schema-derived unions), losing the LS-visible structure.
  kind: "let";
  name: string;
  mutable: boolean;
  tsType: string | null;
  type?: Ty;
  init: RawExpr;
  line: number;
}

export interface RawAssign {
  kind: "assign";
  target: string;
  value: RawExpr;
  line: number;
}

export interface RawReturn {
  kind: "return";
  value: RawExpr;
  line: number;
}

export interface RawBreak {
  kind: "break";
  line: number;
}

export interface RawContinue {
  kind: "continue";
  line: number;
}

export interface RawExprStmt {
  kind: "expr";
  expr: RawExpr;
  line: number;
}

export interface RawIf {
  kind: "if";
  cond: RawExpr;
  then: RawStmt[];
  else: RawStmt[];
  line: number;
}

export interface RawWhile {
  kind: "while";
  cond: RawExpr;
  invariants: string[];  decreases: string | null;
  doneWith: string | null;
  body: RawStmt[];
  line: number;
}

export interface RawSwitch {
  kind: "switch";
  expr: RawExpr;
  discriminant: string;     // field name if x.field, empty if just x
  // Each label is the decoded value of a source string literal.
  cases: { label: string; body: RawStmt[] }[];
  defaultBody: RawStmt[];
  line: number;
}

export interface RawForOf {
  kind: "forof";
  names: string[];        // single name or destructured: [k, v, ...]
  idx?: string;           // loop counter name minted by LexicalNames
  iterable: RawExpr;
  invariants: string[];  doneWith: string | null;
  body: RawStmt[];
  line: number;
}

export interface RawThrow {
  kind: "throw";
  line: number;
}

export interface RawGhostLet {
  kind: "ghostLet";
  name: string;
  tsType: string | null;   // explicit type annotation, or null to infer
  init: string;            // spec expression string (parsed later)
  line: number;
}

export interface RawGhostAssign {
  kind: "ghostAssign";
  target: string;
  value: string;           // spec expression string (parsed later)
  line: number;
}

export interface RawAssert {
  kind: "assert";
  expr: string;              // spec expression string (parsed later)
  line: number;
  assumed?: boolean;         // true when source was //@ assume — emitted as `assume`, not `assert`
}

export type RawStmt = RawLet | RawAssign | RawReturn | RawBreak | RawContinue | RawExprStmt | RawIf | RawWhile | RawSwitch | RawForOf | RawThrow | RawGhostLet | RawGhostAssign | RawAssert;

// ── Top-level ────────────────────────────────────────────────

export interface RawParam {
  name: string;
  tsType: string;
  type?: Ty;
}

/** One original TS parameter, before `params` flattens it for the provers
 *  (destructured object → N scalars, rest → one). `params == tsParams.flatMap(p => p.binds)`. */
export interface RawTsParam {
  kind: "simple" | "object" | "rest";
  binds: string[];   // spec-param names (entries in `params`) this TS parameter contributes
  defaults?: Record<string, string>;  // bind-name → default source text (TS-only, ignored by provers), for binds that have one
}

export interface RawFunction {
  name: string;
  exported: boolean;      // part of the module's export surface (inline `export`, `export { }`, or re-export)
  typeParams: string[];   // unbounded generic type parameters (e.g. ["T"])
  params: RawParam[];
  tsParams: RawTsParam[]; // original TS signature grouping (params = flatten of this); see RawTsParam

  returnType: string;
  returnTy?: Ty;
  requires: string[];     // //@ annotation strings
  ensures: string[];
  contract: string[];     // //@ contract — natural-language description of intent (NOT a spec; provers ignore it)
  decreases: string | null;
  pure: boolean;           // //@ pure — force pure even if syntactically impure
  pureEnsures?: "inline" | "lemma";  // explicit //@ inline-ensures or //@ lemma-ensures override
  autohavoc: boolean;      // //@ autohavoc — abstract unmodellable exprs to havoc (file-level or per-fn)
  typeAnnotations: { name: string; type: string }[];
  body: RawStmt[];
  line: number;
}

export interface RawClass {
  name: string;
  fields: { name: string; tsType: string; type?: Ty }[];
  methods: RawFunction[];
}

export interface RawConst {
  name: string;
  tsType: string;
  type?: Ty;
  value: RawExpr;
}

/** Externally-declared function — auto-detected during call extraction when
 *  ts-morph resolves the callee to a declaration in a different `.ts` source
 *  file. Pure externs emit as Dafny `function {:axiom}` declarations; externs
 *  resolved as impure emit as body-less methods so each call may return a
 *  different value. Any `requires`/`ensures` are lifted from the source
 *  declaration so callers reason against the same per-call contract.
 *  Spec strings here are unresolved — resolve.ts parses them in the extern's
 *  own param scope. */
export interface RawExtern {
  qualified: string;       // dotted source name, e.g. "Wildcard.match"
  flat: string;            // emission name, e.g. "Wildcard_match"
  typeParams: string[];    // generic type parameters, e.g. ["S", "A"] (referenced by params/returnType)
  params: RawParam[];      // typed parameter list (names + TS type strings)
  returnType: string;      // TS type string
  returnTy?: Ty;
  requires: string[];      // copied `//@ requires` annotation strings
  ensures: string[];       // copied `//@ ensures` annotation strings
  impure: boolean;         // effective call-by-call nondeterminism (Dafny method)
  pureEnsures?: "inline" | "lemma";  // explicit //@ inline-ensures or //@ lemma-ensures on a same-file //@ extern (rejected by Dafny)
  shadowedIntrinsics?: string[];     // intrinsic call names shadowed in the extern's own defining scope
}

export interface RawModule {
  file: string;
  typeDecls: import("./types.js").TypeDeclInfo[];
  externs: RawExtern[];
  constants: RawConst[];
  functions: RawFunction[];
  classes: RawClass[];
  shadowedIntrinsics?: string[];     // intrinsic call names shadowed in this module's lexical scope
}

// ── Traversal ────────────────────────────────────────────────

/** Visit every direct `RawExpr` child of `e` (and `RawStmt` children of block
 *  lambdas when `onStmt` is provided). */
export function forEachRawExprChild(
  e: RawExpr,
  onExpr: (c: RawExpr) => void,
  onStmt?: (s: RawStmt) => void,
): void {
  switch (e.kind) {
    case "var": case "num": case "bigint": case "str": case "bool":
    case "result": case "havoc": return;
    case "binop": case "nullish": onExpr(e.left); onExpr(e.right); return;
    case "unop": case "nonNull": case "spread": case "setFromArray": case "setClone":
      onExpr(e.expr); return;
    case "field": onExpr(e.obj); return;
    case "index": onExpr(e.obj); onExpr(e.idx); return;
    case "call": onExpr(e.fn); e.args.forEach(onExpr); return;
    case "record": if (e.spread) onExpr(e.spread); e.fields.forEach(f => onExpr(f.value)); return;
    case "recordMerge": onExpr(e.base); onExpr(e.override); return;
    case "arrayLiteral": e.elems.forEach(onExpr); return;
    case "emptyCollection": e.initElems?.forEach(onExpr); return;
    case "conditional": onExpr(e.cond); onExpr(e.then); onExpr(e.else); return;
    case "optChain":
      onExpr(e.obj);
      for (const st of e.chain) {
        if (st.kind === "call") st.args.forEach(onExpr);
        else if (st.kind === "index") onExpr(st.idx);
      }
      return;
    case "lambda":
      for (const p of e.params) if (p.defaultValue) onExpr(p.defaultValue);
      if (Array.isArray(e.body)) { if (onStmt) e.body.forEach(onStmt); }
      else onExpr(e.body);
      return;
    case "forall": case "exists": onExpr(e.body); return;
    default: { const _: never = e; void _; }
  }
}

/** Visit every direct `RawExpr` and `RawStmt` child of `s`. */
export function forEachRawStmtChild(
  s: RawStmt,
  onExpr?: (e: RawExpr) => void,
  onStmt?: (c: RawStmt) => void,
): void {
  const ex = onExpr ?? (() => {});
  const st = onStmt ?? (() => {});
  switch (s.kind) {
    case "let": ex(s.init); return;
    case "assign": case "return": ex(s.value); return;
    case "expr": ex(s.expr); return;
    case "if": ex(s.cond); s.then.forEach(st); s.else.forEach(st); return;
    case "while": ex(s.cond); s.body.forEach(st); return;
    case "forof": ex(s.iterable); s.body.forEach(st); return;
    case "switch": ex(s.expr); s.cases.forEach(c => c.body.forEach(st)); s.defaultBody.forEach(st); return;
    case "break": case "continue": case "throw":
    case "ghostLet": case "ghostAssign": case "assert": return;
    default: { const _: never = s; void _; }
  }
}

/** Walk every `RawStmt` in `stmts` (and, when `onExpr` is provided, every
 *  `RawExpr` including block-lambda bodies). */
export function walkRawStmts(
  stmts: readonly RawStmt[],
  onStmt?: (s: RawStmt) => void,
  onExpr?: (e: RawExpr) => void,
): void {
  const visitExpr = (e: RawExpr): void => {
    onExpr!(e);
    forEachRawExprChild(e, visitExpr, visitStmt);
  };
  const visitStmt = (s: RawStmt): void => {
    onStmt?.(s);
    forEachRawStmtChild(s, onExpr ? visitExpr : undefined, visitStmt);
  };
  stmts.forEach(visitStmt);
}
