/**
 * Dafny emitter — IR → Dafny text.
 */

import type { Expr, Stmt, Decl, FnDef, FnDefByMethod, Module, MatchPattern } from "./ir.js";
import { anyExpr, anyExprInStmts, bindsNameInStmts, capturesResult, decimalNumberLiteral, exactIntegerLiteral, forEachExprChild, patternBinders, usesName, usesNameInStmts } from "./ir.js";
import { replaceVar } from "./transform.js";
import type { Ty } from "./typedir.js";
import { optAbsent } from "./typedir.js";
import { freshNameWhere, userNames } from "./names.js";
import {
  DEFAULT_OPTIONS,
  resolveOptions,
  type LscOptions,
  type ResolvedDafnyPreambles,
} from "./config.js";
import { DAFNY_PREAMBLE_KEYS, renderPreamble, type DafnyPreambleKey } from "./dafny-preambles.js";
import {
  BUILTIN_PREAMBLE_AXIOMS,
  findAxiomTokens,
  type DafnyAxiomInfo,
  type UnprobedAxiom,
} from "./dafny-axioms.js";

/** Appended to a function's name for the lemma that carries its `//@ ensures`. */
export const ENSURES_LEMMA_SUFFIX = "_ensures";
/** `function by method` bodies delegate to a proof-defined `<name>_fun_spec`. */
export const SPEC_FUNCTION_SUFFIX = "_fun_spec";

/** Fresh binder for a comprehension wrapping the given subexpressions: `base`
 *  verbatim unless one of them references it, then primed until free. A *local*
 *  check — a same-named name elsewhere in the module keeps the plain binder. */
function freshBinder(base: string, ...wrapped: Expr[]): string {
  return freshNameWhere(base, name => wrapped.some(w => usesName(w, name)));
}

/** Binder for lowering a single-return lambda to a comprehension whose
 *  receiver is emitted inside the binder's scope. A source parameter is used
 *  as is: extraction renames one that shares a name with anything its receiver
 *  reads (see LexicalNames), so `mk(n).some(n => …)` arrives as `n_2 => …`.
 *  The zero-param default is minted here and must dodge free names itself. */
function comprehensionBinder(lam: Extract<Expr, { kind: "lambda" }>, value: Expr, receiver: Expr): string {
  return escapeName(lam.params[0]?.name ?? freshBinder("x", receiver, value));
}

// ── Ty → Dafny type string ─────────────────────────────────

function tyToDafny(ty: Ty): string {
  switch (ty.kind) {
    case "nat": return "nat";
    case "int": return "int";
    case "real": return "real";
    case "bool": return "bool";
    case "string": return "string";
    case "void": return "()";
    case "null": return "()";
    case "array": return `seq<${tyToDafny(ty.elem)}>`;
    case "tuple": return `(${ty.elems.map(tyToDafny).join(", ")})`;
    case "map": return `map<${tyToDafny(ty.key)}, ${tyToDafny(ty.value)}>`;
    case "set": return `set<${tyToDafny(ty.elem)}>`;
    case "optional": { needPreamble("OptionType"); return `Option<${tyToDafny(ty.inner)}>`; }
    case "nullish": { needPreamble("NullishType"); return `Nullish<${tyToDafny(ty.inner)}>`; }
    case "user": return escapeName(ty.name);
    case "fn": return `(${ty.params.map(tyToDafny).join(", ")}) -> ${tyToDafny(ty.result)}`;
    // Out-of-subset (`any`/`unknown`); opaque so real ops on it fail loudly
    // rather than silently verify as `int`. Mirrors the Lean backend's `_`.
    case "unknown": needPreamble("UnknownType"); return "Unknown";
  }
}

// ── Dafny keyword escaping ──────────────────────────────────

const DAFNY_KEYWORDS = new Set([
  "seq", "set", "map", "multiset", "iset", "imap",
  "var", "method", "function", "predicate", "lemma",
  "class", "trait", "module", "import", "export",
  "if", "then", "else", "while", "for", "in",
  "match", "case", "return", "break", "continue",
  "requires", "ensures", "invariant", "decreases",
  "forall", "exists", "old", "fresh", "allocated",
  "true", "false", "null", /*"this",*/ "new",
  "datatype", "type", "const", "ghost", "static",
  "reads", "modifies", "assert", "assume", "print",
  "by", "calc", "reveal",
  // Further reserved words (validated against the Dafny parser) that are also
  // legal TS identifiers. `this` stays excluded above — class methods emit it
  // directly. `then`/`else` already covered.
  "bool", "char", "int", "nat", "real", "string", "object", "array",
  "as", "is", "label", "modify", "expect", "yield", "yields", "returns",
  "unchanged", "witness", "constructor", "iterator", "abstract", "extends",
  "refines", "opened", "provides", "reveals", "include", "newtype",
  "codatatype", "nameonly", "twostate", "opaque", "replaceable", "colemma",
  "copredicate", "inductive",
]);

// The Dafny out-parameter name for the method currently being emitted. Default
// `res`, but bumped (e.g. `res'`) when the method's own scope uses `res` — set
// by methodHeader and reset per decl. `\result` in an ensures must use the
// *same* name, so escapeName routes it here.
let _resultName = "res";

// User-type names appearing as the type of a havoc anywhere in the module —
// populated per file by emitDafnyFile, read by the opaque-type case.
const _havocedTypeNames = new Set<string>();

/** Collect the user-type names of every havoc in a decl tree. */
function collectHavocedTypeNames(v: unknown, out: Set<string>): void {
  if (Array.isArray(v)) {
    for (const x of v) collectHavocedTypeNames(x, out);
    return;
  }
  if (v === null || typeof v !== "object") return;
  const n = v as { kind?: string; type?: Ty };
  if (n.kind === "havoc" && n.type?.kind === "user") out.add(n.type.name);
  for (const x of Object.values(v)) collectHavocedTypeNames(x, out);
}

// ── Dafny name allocation ──────────────────────────────────
//
// freshName (names.ts) freshens in the *raw TS* namespace — but that is not the
// namespace Dafny sees. Escaping maps `_x`→`i_x` and keyword `match`→`match_`,
// so two raw-distinct names can collapse *after* escaping: a raw-freshened temp
// `_t0'`→`i_t0'` colliding with a user `_t0` that escaped-and-primed to `i_t0'`.
// So Dafny hygiene is a second allocator, layered at emission: escape to a base,
// then freshen against the names already claimed in the Dafny namespace. User
// names are allocated up front (Dafny-safe ones kept exact); generated names are
// allocated on first sight and cached so a decl and its references agree. Reset
// per file. (The raw freshName layer stays — Lean has a different escaping story.)

function dafnyBaseName(name: string): string {
  if (DAFNY_KEYWORDS.has(name)) return `${name}_`;
  if (name.startsWith("_")) return `i${name}`;  // Dafny forbids leading `_`
  return name;
}

let _userDafnyNames = new Map<string, string>();
let _generatedDafnyNames = new Map<string, string>();
let _takenDafnyNames = new Set<string>();

/** `base`, primed until free in the Dafny namespace. A prime can't occur in a
 *  TS identifier, so priming always leaves user-name space. */
function freshDafnyName(base: string): string {
  let out = base;
  while (_takenDafnyNames.has(out)) out += "'";
  return out;
}

function resetDafnyNameCache(): void {
  _userDafnyNames = new Map();
  _generatedDafnyNames = new Map();
  _takenDafnyNames = new Set();
  const raws = [...userNames()].sort();
  // Dafny-safe source names keep their spelling; names that must mangle are then
  // freshened in the emitted namespace (safe-first, sorted → deterministic).
  for (const raw of raws) if (dafnyBaseName(raw) === raw) { _userDafnyNames.set(raw, raw); _takenDafnyNames.add(raw); }
  for (const raw of raws) if (dafnyBaseName(raw) !== raw) {
    const emitted = freshDafnyName(dafnyBaseName(raw));
    _userDafnyNames.set(raw, emitted);
    _takenDafnyNames.add(emitted);
  }
}

/** Source-name → emitted-Dafny-name pairs from the most recent emitDafnyFile
 *  call (identity-mapped names included). Consumed by `lsc info --typed` so
 *  satellites (e.g. lemmascript-crosscheck) can address emitted declarations
 *  by their mangled names (`_Box` → `i_Box'`) without re-deriving the rules. */
export function emittedNameMap(): Map<string, string> {
  return new Map([..._generatedDafnyNames, ..._userDafnyNames]);
}

function escapeName(name: string): string {
  // \result is carried through the IR as var "\\result"; render it as the
  // current method's out-parameter name (chosen locally by methodHeader).
  if (name === "\\result") return _resultName;
  const user = _userDafnyNames.get(name);
  if (user !== undefined) return user;
  return escapeGeneratedName(name);
}

function isEmittedUserName(name: string): boolean {
  for (const emitted of _userDafnyNames.values()) {
    if (emitted === name) return true;
  }
  return false;
}

/** Allocate a toolchain-generated name (an ANF temp, a comprehension binder, a
 *  companion `_ensures` lemma). Escapes to a base, then freshens in the Dafny
 *  namespace so it can't collapse onto an escaped user name. Bypasses the user
 *  map on purpose: the raw name is synthesized, so it must be freshened *away
 *  from* a same-spelled user name, not aliased onto it. Cached so a declaration
 *  and its references render identically. An optional base changes the candidate
 *  spelling without changing the original name used as the cache key. */
function escapeGeneratedName(name: string, base = name): string {
  const cached = _generatedDafnyNames.get(name);
  if (cached !== undefined) return cached;
  const emitted = freshDafnyName(dafnyBaseName(base));
  _generatedDafnyNames.set(name, emitted);
  _takenDafnyNames.add(emitted);
  return emitted;
}

/** Format a typed parameter list for Dafny: "x: int, y: seq<int>" */
function paramList(params: { name: string; type: Ty }[]): string {
  return params.map(p => `${escapeName(p.name)}: ${tyToDafny(p.type)}`).join(", ");
}

/** Resolve the bare Dafny datatype constructor name emitted for a non-spread
 *  record literal, matching the lookup in `emitExpr`. */
function resolveRecordCtorName(e: Extract<Expr, { kind: "record" }>): string | undefined {
  let ctorName: string | undefined;
  if (e.fields.length > 0) {
    const fieldNames = new Set(e.fields.map(f => f.name));
    const matches: string[] = [];
    for (const [name, fields] of _structureDecls) {
      if (fields.length >= e.fields.length && fields.every(f => fieldNames.has(f.name) || f.type.kind === "optional" || f.type.kind === "nullish")) {
        matches.push(name);
      }
    }
    // When several datatypes share this field-name set (e.g. Event vs
    // SparseEvent), disambiguate by the resolved record type carried from
    // transform; otherwise take the sole structural match.
    if (e.ctor && matches.includes(e.ctor)) ctorName = e.ctor;
    else if (matches.length > 0) ctorName = matches[0];
    if (!ctorName) ctorName = _recordCtors.get(e.fields[0].name);
  }
  if (!ctorName && e.ctor && _structureDecls.has(e.ctor)) ctorName = e.ctor;
  return ctorName;
}

/** Emit the head of a constructor application: qualify with `ctorOf.` whenever
 *  two datatypes share the variant name or the emitted spelling is already
 *  claimed in the user namespace (e.g. a local named `error` alongside
 *  `{ kind: "error", error }`); otherwise emit the bare constructor name. */
function ctorAppHead(fn: string, ctorOf: string): string {
  const ctor = dafnyCtorName(fn);
  return _ambiguousCtors.has(fn) || isEmittedUserName(ctor) ? `${ctorOf}.${ctor}` : ctor;
}

/** True when IR node `x` emits a bare Dafny value identifier spelled `name`
 *  (variable, unqualified call/constructor, or bare record constructor). */
function refsDafnyValueNode(x: Expr, name: string): boolean {
  return (x.kind === "var" && x.name !== "\\result" && escapeName(x.name) === name) ||
    (x.kind === "app" && (x.ctorOf ? ctorAppHead(x.fn, x.ctorOf) : escapeName(x.fn)) === name) ||
    (x.kind === "constructor" && qualifyCtor(x.name, x.type) === name) ||
    (x.kind === "record" && !x.spread && resolveRecordCtorName(x) === name);
}

/** Choose a fresh Dafny result binder (`res`, `res'`, …) for a method or pure
 *  function with inline `ensures`, setting `_resultName` so `\result` resolves
 *  to it. Checks only scopes where the result binder is actually in scope in
 *  Dafny: parameters, `ensures` (where `\result` lives), and any imperative
 *  body (`method` / `by method`), so unrelated `res` identifiers (an unused
 *  record type, a pure function's own `requires`/body, etc.) stay unprimed. */
function chooseResultBinder(
  params: { name: string; type: Ty }[],
  scope?: { ensures: Expr[]; body?: Stmt[] },
): string {
  const taken = (n: string): boolean =>
    params.some(p => escapeName(p.name) === n) ||
    (scope !== undefined && (
      scope.ensures.some(e => anyExpr(e, x => refsDafnyValueNode(x, n)) || capturesResult(e, n)) ||
      (scope.body !== undefined && (
        anyExprInStmts(scope.body, x => refsDafnyValueNode(x, n)) ||
        bindsNameInStmts(scope.body, n)
      ))
    ));
  const resName = freshNameWhere("res", taken);
  _resultName = resName;
  return resName;
}

/** Format a method signature header, normally omitting `returns` for void
 *  methods. A body-less impure extern opts into a Unit out-parameter so the
 *  shared method-call lifting can bind its call like any other expression. */
function methodHeader(prefix: string, params: { name: string; type: Ty }[], returnType: Ty,
                      scope?: { ensures: Expr[]; body: Stmt[] },
                      includeVoidReturn = false): string {
  const sig = `${prefix}(${paramList(params)})`;
  if (returnType.kind === "void" && !includeVoidReturn) return sig;
  const resName = chooseResultBinder(params, scope);
  return `${sig} returns (${resName}: ${tyToDafny(returnType)})`;
}

// ── Lean op → Dafny op ─────────────────────────────────────

const OP_MAP: Record<string, string> = {
  "=": "==", "≠": "!=", "≥": ">=", "≤": "<=",
  "∧": "&&", "∨": "||", "¬": "!", "↔": "<==>",
  "arrayConcat": "+",
};

/** Escape controls and line separators while preserving printable Unicode. */
function escapeDafnyScalarString(value: string): string {
  return value.replace(/["\\\u0000-\u001f\u007f-\u009f\u2028\u2029]/g, char => {
    switch (char) {
      case '"': return '\\"';
      case "\\": return "\\\\";
      case "\0": return "\\0";
      case "\n": return "\\n";
      case "\r": return "\\r";
      case "\t": return "\\t";
      // Dafny has no short escapes for controls such as backspace or form feed.
      default: return `\\U{${char.charCodeAt(0).toString(16).toUpperCase().padStart(4, "0")}}`;
    }
  });
}

/** Render a JavaScript string without losing its UTF-16 representation.
 *
 * JavaScript iteration by index exposes UTF-16 code units, including unpaired
 * surrogates. Node's UTF-8 file writer would replace an unpaired surrogate if
 * we emitted it literally, so every non-printable/non-ASCII unit is written as
 * a Dafny `\\uXXXX` escape. Under `--unicode-char:false`, each escape denotes
 * exactly one Dafny char and therefore exactly one JavaScript code unit.
 */
function escapeDafnyUTF16String(value: string): string {
  let out = "";
  for (let i = 0; i < value.length; i++) {
    const unit = value.charCodeAt(i);
    if (unit === 0x22) out += '\\"';
    else if (unit === 0x5c) out += "\\\\";
    else if (0x20 <= unit && unit <= 0x7e) out += String.fromCharCode(unit);
    else out += `\\u${unit.toString(16).toUpperCase().padStart(4, "0")}`;
  }
  return out;
}

function mapOp(op: string): string { return OP_MAP[op] ?? op; }

// ── Expression emission ─────────────────────────────────────

function emitScrutinee(s: Expr): string {
  return emitExpr(s);
}

/** Emit array or string `.slice(...)` (0, 1, or 2 args). No-arg returns `obj`
 *  unchanged (Dafny `seq` / `string` are immutable value types); with
 *  `safe-slice`, routes 1-/2-arg calls through `SafeSlice`; otherwise rewrites
 *  literal negative bounds `-N` to `|obj|-N` and emits a direct Dafny slice. */
function emitSlice(obj: string, args: string[], rawArgs: Expr[]): string | null {
  if (args.length === 0) return obj;
  if (args.length !== 1 && args.length !== 2) return null;
  if (_useSafeSlice) {
    needPreamble("SafeSlice");
    return `SafeSlice(${obj}, ${args[0]}, ${args[1] ?? `|${obj}|`})`;
  }
  const negVal = (a: Expr): string | null => {
    const v = exactIntegerLiteral(a);
    return v !== null && v < 0n ? (-v).toString(10) : null;
  };
  const loN = negVal(rawArgs[0]);
  const loEx = loN !== null ? `|${obj}|-${loN}` : args[0];
  if (args.length === 1) return `${obj}[${loEx}..]`;
  const hiN = negVal(rawArgs[1]);
  const hiEx = hiN !== null ? `|${obj}|-${hiN}` : args[1];
  return `${obj}[${loEx}..${hiEx}]`;
}

/** Collapse nested forall/exists into a single quantifier with multiple bound vars. */
function emitQuantifier(e: Expr & { kind: "forall" | "exists" }, keyword: string): string {
  const vars: string[] = [];
  let body: Expr = e;
  while (body.kind === e.kind) {
    const dty = tyToDafny((body as typeof e).type);
    const ann = dty === "string" ? "" : `: ${dty}`;
    vars.push(`${escapeName((body as typeof e).var)}${ann}`);
    body = (body as typeof e).body;
  }
  return `${keyword} ${vars.join(", ")} :: ${emitExpr(body)}`;
}

// Dafny's `forall`/`exists ::` body extends as far as possible. So
// `(forall i :: P(i)) <op> Q` (or `... ==> Q`) would parse with the operator
// absorbed into the body. Wrap a quantifier in parens to terminate its body
// before the operator. Only the LEFT operand needs this — a quantifier in
// right-operand position is fine because its body correctly spans the rest.
function wrapQuantifier(sub: Expr): string {
  const inner = emitExpr(sub);
  return (sub.kind === "forall" || sub.kind === "exists") ? `(${inner})` : inner;
}

function emitExpr(e: Expr): string {
  switch (e.kind) {
    case "var":
      if (e.name === "undefined") { needPreamble("OptionType"); return "None"; }
      return escapeName(e.name);
    case "num": return decimalNumberLiteral(e.value);
    // Already canonical decimal; Dafny's `int` is mathematical, so no `n` suffix.
    case "bigint": return e.value;
    case "bool": return e.value ? "true" : "false";
    case "str":
      return isUtf16()
        ? `"${escapeDafnyUTF16String(e.value)}"`
        : `"${escapeDafnyScalarString(e.value)}"`;

    case "constructor": {
      // Option constructors (Some/None) may appear in inferred positions
      // (e.g. lambda result) without an explicit `optional<T>` in any
      // signature, so request the preamble here.
      if (e.type === "Option") needPreamble("OptionType");
      if (e.type === "Nullish") needPreamble("NullishType");
      const head = qualifyCtor(e.name, e.type);
      if (!e.args || e.args.length === 0) return head;
      return `${head}(${e.args.map(emitExpr).join(", ")})`;
    }

    case "arrayLiteral":
      if (e.elems.length === 0) return `[]`;
      return `[${e.elems.map(emitExpr).join(", ")}]`;

    case "arrayRange": needPreamble("CallbackIndices"); return `CallbackIndices(${emitExpr(e.length)})`;
    case "seqDistinct": needPreamble("SeqDistinct"); return `SeqDistinct(${emitExpr(e.expr)})`;
    case "tupleLiteral": return `(${e.elems.map(emitExpr).join(", ")})`;
    case "tupleProj": return `${emitExpr(e.obj)}.${e.index}`;

    case "emptyMap": return `map[]`;
    case "emptySet": return `{}`;

    case "mapLiteral": {
      const entries = e.entries.map(en => `${emitExpr(en.key)} := ${emitExpr(en.value)}`);
      return `map[${entries.join(", ")}]`;
    }

    case "methodCall": {
      const obj = emitExpr(e.obj);
      const args = e.args.map(emitExpr);
      if (e.fnField) {
        return `(${obj}.${escapeName(e.method)})(${args.join(", ")})`;
      }
      const ty = e.objTy.kind;
      // Array methods
      if (ty === "array") {
        if (e.method === "with")     return `${obj}[${args[0]} := ${args[1]}]`;
        if (e.method === "includes") return args.length > 1 ? `(${args[0]} in ${obj}[${args[1]}..])` : `(${args[0]} in ${obj})`;
        if (e.method === "indexOf") { needPreamble("SeqIndexOf"); return args.length > 1 ? `SeqIndexOfFrom(${obj}, ${args[0]}, ${args[1]})` : `SeqIndexOf(${obj}, ${args[0]})`; }
        if (e.method === "at" && args.length === 1) { needPreamble("OptionType"); needPreamble("SeqAt"); return `SeqAt(${obj}, ${args[0]})`; }
        if (e.method === "push")     return `(${obj} + [${args.join(", ")}])`;
        if (e.method === "unshift")  return `([${args.join(", ")}] + ${obj})`;
        if (e.method === "splice") {
          if (args.length === 0) return obj;
          needPreamble("SeqSplice");
          const del = args.length === 1 ? `|${obj}|` : args[1];
          const items = args.length >= 3 ? `[${args.slice(2).join(", ")}]` : "[]";
          return `SeqSplice(${obj}, ${args[0]}, ${del}, ${items})`;
        }
        if (e.method === "spliceRemoved") {
          if (args.length === 0) return "[]";
          needPreamble("SeqSpliceRemoved");
          const del = args.length === 1 ? `|${obj}|` : args[1];
          return `SeqSpliceRemoved(${obj}, ${args[0]}, ${del})`;
        }
        if (e.method === "concat")   return `(${obj} + [${args.join(", ")}])`;
        if (e.method === "sort")     {
          if (args.length === 0) { needPreamble("SeqSort"); return `SeqSort(${obj})`; }
          needPreamble("SeqSortBy"); return `SeqSortBy(${obj}, ${args[0]})`;
        }
        if (e.method === "slice") {
          const sliced = emitSlice(obj, args, e.args);
          if (sliced !== null) return sliced;
        }
        if (e.method === "map") {
          // Always a seq comprehension: Seq.Map would hide the element access
          // behind a closure, defeating Dafny's termination checker for
          // recursive rebuild walkers. A literal lambda argument is
          // beta-reduced through a `var` binding — an applied closure defeats
          // the checker too; any other argument is applied to the element
          // directly. A non-variable receiver is bound once up front: the
          // comprehension mentions it three times, and splicing would make
          // any closure literal inside it (e.g. a Filter predicate) three
          // distinct closures, unprovably equal through an opaque callee.
          // Name freshness is a local IR-level check (`usesName`), not the
          // Dafny-namespace allocator (`escapeGeneratedName`): a user identifier
          // that *escapes* to `i_map`/`s_map` (e.g. `_map`) is still captured.
          const lam = e.args[0];
          const fresh = (base: string, taken: (n: string) => boolean): string => {
            let name = base;
            for (let n = 2; taken(name); n++) name = `${base}${n}`;
            return name;
          };
          const taken = (n: string): boolean =>
            usesName(e.obj, n) || usesName(lam, n) ||
            (lam.kind === "lambda" && (lam.params.some(pp => pp.name === n) ||
              usesNameInStmts(lam.body, n)));
          // Mapping over positions (an indexed callback): the comprehension
          // index is the position itself, so no CallbackIndices sequence is
          // needed. Keep the callback's declared type so the binding is `int`.
          if (e.obj.kind === "arrayRange" && lam.kind === "lambda" && lam.params.length === 1 &&
              lam.body.length === 1 && lam.body[0].kind === "return") {
            const n = emitExpr(e.obj.length);
            const idx = fresh("i_map", taken);
            const p = lam.params[0];
            const ty = lam.typedParams ? tyToDafny(p.type) : "int";
            return `seq(${n}, ${idx} requires 0 <= ${idx} < ${n} => var ${escapeName(p.name)}: ${ty} := ${idx}; ${emitExpr(lam.body[0].value)})`;
          }
          const bind = e.obj.kind !== "var";
          const s = bind ? fresh("s_map", taken) : obj;
          const idx = fresh("i_map", n => taken(n) || n === s);
          let core: string;
          if (lam.kind === "lambda" && lam.params.length === 1 &&
              lam.body.length === 1 && lam.body[0].kind === "return") {
            const p = escapeName(lam.params[0].name);
            core = `var ${p} := ${s}[${idx}]; ${emitExpr(lam.body[0].value)}`;
          } else {
            core = `(${args[0]})(${s}[${idx}])`;
          }
          const comp = `seq(|${s}|, ${idx} requires 0 <= ${idx} < |${s}| => ${core})`;
          return bind ? `(var ${s} := ${obj}; ${comp})` : comp;
        }
        if (e.method === "filter") {
          if (_dafnyLibrary === "stdlib") return `Std.Collections.Seq.Filter(${args[0]}, ${obj})`;
          needPreamble("SeqFilter");
          return `SeqFilter(${args[0]}, ${obj})`;
        }
        // filterMap (synthesized in resolve): drop Nones and unwrap to seq<T>.
        if (e.method === "filterSome") { needPreamble("SeqFilterSome"); needPreamble("OptionType"); return `SeqFilterSome(${obj})`; }
        if (e.method === "every") {
          if (_dafnyLibrary === "stdlib") return `Std.Collections.Seq.All(${obj}, ${args[0]})`;
          needPreamble("SeqAll");
          return `SeqAll(${obj}, ${args[0]})`;
        }
        if (e.method === "find") {
          needPreamble("OptionType");
          needPreamble("SeqFind");
          return `SeqFind(${obj}, ${args[0]})`;
        }
        if (e.method === "findLast") {
          needPreamble("OptionType");
          needPreamble("SeqFindLast");
          return `SeqFindLast(${obj}, ${args[0]})`;
        }
        if (e.method === "findIndex") {
          needPreamble("SeqFindIndex");
          return `SeqFindIndex(${obj}, ${args[0]})`;
        }
        if (e.method === "findLastIndex") {
          needPreamble("SeqFindLastIndex");
          return `SeqFindLastIndex(${obj}, ${args[0]})`;
        }
        if (e.method === "flat" && args.length === 0) {
          needPreamble("SeqFlatten");
          return `SeqFlatten(${obj})`;
        }
        if (e.method === "join") {
          needPreamble("SeqJoin");
          return `SeqJoin(${obj}, ${args[0]})`;
        }
        // `.some(pred)`: inline a single-return lambda's body, else apply the
        // predicate (e.g. a function reference).
        if (e.method === "some") {
          const lam = e.args[0];
          let p: string, body: string;
          if (lam.kind === "lambda" && lam.body.length === 1 && lam.body[0].kind === "return") {
            p = comprehensionBinder(lam, lam.body[0].value, e.obj);
            body = emitExpr(lam.body[0].value);
          } else {
            p = escapeName(freshBinder("x", e.obj, e.args[0]));
            body = `${args[0]}(${p})`;
          }
          return `(exists ${p} :: ${p} in ${obj} && ${body})`;
        }
        // `.reduce(f, init)` → FoldLeft(f, init, xs), using the selected library.
        if (e.method === "reduce" && args.length === 2) {
          if (_dafnyLibrary === "stdlib") return `Std.Collections.Seq.FoldLeft(${args[0]}, ${args[1]}, ${obj})`;
          needPreamble("SeqFoldLeft");
          return `SeqFoldLeft(${args[0]}, ${args[1]}, ${obj})`;
        }
      }
      // String methods
      if (ty === "string") {
        if (e.method === "indexOf") {
          needPreamble("StringIndexOf");
          if (args.length === 2) {
            needPreamble("StringSearchPosition");
            return `StringIndexOfFrom(${obj}, ${args[0]}, StringSearchPosition(${obj}, ${args[1]}))`;
          }
          return `StringIndexOf(${obj}, ${args[0]})`;
        }
        if (e.method === "lastIndexOf") {
          needPreamble("StringLastIndexOf");
          if (args.length === 2) {
            needPreamble("StringSearchPosition");
            return `StringLastIndexOfFrom(${obj}, ${args[0]}, StringSearchPosition(${obj}, ${args[1]}))`;
          }
          return `StringLastIndexOf(${obj}, ${args[0]})`;
        }
        if (e.method === "split") {
          if (args.length !== 1) {
            throw new Error(`Dafny string.split() requires exactly 1 argument (optional limit argument is not supported), got ${args.length}`);
          }
          needPreamble("StringSplit");
          return `StringSplit(${obj}, ${args[0]})`;
        }
        if (e.method === "slice") {
          const sliced = emitSlice(obj, args, e.args);
          if (sliced !== null) return sliced;
        }
        if (e.method === "substring") {
          if (args.length === 1) return `${obj}[${args[0]}..]`;
          return `${obj}[${args[0]}..${args[1]}]`;
        }
        if (e.method === "endsWith") {
          if (args.length === 2) {
            needPreamble("StringSearchPosition");
            needPreamble("StringEndsWithAt");
            return `StringEndsWithAt(${obj}, ${args[0]}, ${args[1]})`;
          }
          return `(|${obj}| >= |${args[0]}| && ${obj}[|${obj}|-|${args[0]}|..] == ${args[0]})`;
        }
        if (e.method === "trim")    { needPreamble("StringTrim"); return `StringTrim(${obj})`; }
        if (e.method === "trimEnd") { needPreamble("StringTrim"); return `StringTrimRight(${obj})`; }
        if (e.method === "trimStart") { needPreamble("StringTrim"); return `StringTrimLeft(${obj})`; }
        if (e.method === "toLowerCase") {
          needPreamble("StringIsAscii"); needPreamble("StringToLower"); return `StringToLower(${obj})`;
        }
        if (e.method === "toUpperCase") {
          needPreamble("StringIsAscii"); needPreamble("StringToUpper"); return `StringToUpper(${obj})`;
        }
        if (e.method === "includes") {
          needPreamble("StringIndexOf");
          if (args.length === 2) {
            needPreamble("StringSearchPosition");
            return `(StringIndexOfFrom(${obj}, ${args[0]}, StringSearchPosition(${obj}, ${args[1]})) >= 0)`;
          }
          return `(StringIndexOf(${obj}, ${args[0]}) >= 0)`;
        }
        if (e.method === "startsWith") {
          if (args.length === 2) {
            needPreamble("StringSearchPosition");
            needPreamble("StringStartsWithAt");
            return `StringStartsWithAt(${obj}, ${args[0]}, ${args[1]})`;
          }
          return `(|${obj}| >= |${args[0]}| && ${obj}[..|${args[0]}|] == ${args[0]})`;
        }
        if (e.method === "charCodeAt") return `(${obj}[${args[0]}] as int)`;
        if (e.method === "at" && args.length === 1) { needPreamble("OptionType"); needPreamble("StringAt"); return `StringAt(${obj}, ${args[0]})`; }
        if (e.method === "charAt" && args.length === 1) {
          needPreamble("StringCharAt");
          return `StringCharAt(${obj}, ${args[0]})`;
        }
        if (e.method === "replace" && args.length === 2) {
          needPreamble("StringIndexOf");
          if (e.args[1].kind === "str" && !e.args[1].value.includes("$")) {
            needPreamble("StringReplaceLiteral");
            return `StringReplaceLiteral(${obj}, ${args[0]}, ${args[1]})`;
          }
          needPreamble("StringSubst");
          needPreamble("StringReplace");
          return `StringReplace(${obj}, ${args[0]}, ${args[1]})`;
        }
        if (e.method === "repeat") { needPreamble("StringRepeat"); return `StringRepeat(${obj}, ${args[0]})`; }
      }
      // Nullish<T> discriminators (#304)
      if (ty === "nullish") {
        needPreamble("NullishType");
        const recv = e.obj.kind === "var" || e.obj.kind === "field" ? obj : `(${obj})`;
        if (e.method === "isNull") return `${recv}.Null?`;
        if (e.method === "isUndefined") return `${recv}.Undefined?`;
        if (e.method === "isValue") return `${recv}.Value?`;
      }
      // Map methods
      if (ty === "map") {
        if (e.method === "getDirect") return `${obj}[${args[0]}]`;
        if (e.method === "get") {
          const valTy = e.objTy.kind === "map" ? e.objTy.value : undefined;
          if (valTy?.kind === "optional" && optAbsent(valTy) === "undefined") {
            needPreamble("OptionType");
            return `(if ${args[0]} in ${obj} then ${obj}[${args[0]}] else None)`;
          }
          if (valTy?.kind === "optional" && optAbsent(valTy) === "null") {
            needPreamble("OptionType");
            needPreamble("NullishType");
            const mv = freshBinder("mv", e.obj, e.args[0]);
            return `(if ${args[0]} in ${obj} then (match ${obj}[${args[0]}] { case Some(${mv}) => Nullish.Value(${mv}) case None => Nullish.Null }) else Nullish.Undefined)`;
          }
          if (valTy?.kind === "nullish") {
            needPreamble("NullishType");
            return `(if ${args[0]} in ${obj} then ${obj}[${args[0]}] else Nullish.Undefined)`;
          }
          needPreamble("OptionType");
          return `(if ${args[0]} in ${obj} then Some(${obj}[${args[0]}]) else None)`;
        }
        if (e.method === "set") return `${obj}[${args[0]} := ${args[1]}]`;
        if (e.method === "has") return `(${args[0]} in ${obj})`;
        if (e.method === "delete") {
          // Minted comprehension binder: freshen so a user variable `k` in the
          // receiver or key isn't captured (`k != k` would delete nothing).
          // Local check — only this comprehension's own operands can collide.
          const k = escapeName(freshBinder("k", e.obj, e.args[0]));
          return `(map ${k} | ${k} in ${obj} && ${k} != ${args[0]} :: ${obj}[${k}])`;
        }
      }
      // Set methods
      if (ty === "set") {
        if (e.method === "has") return `(${args[0]} in ${obj})`;
        if (e.method === "add") return `(${obj} + {${args[0]}})`;
        if (e.method === "delete") return `(${obj} - {${args[0]}})`;
        // `.filter(pred)` on a set: extract collapses the JS idiom
        // `new Set([...s].filter(p))` into `s.filter(p)` with set receiver
        // (the spread → array → set round-trip is identity over set
        // semantics). Lower to Dafny set-builder: `set x | x in s && p(x)`.
        if (e.method === "filter" && e.args.length === 1 && e.args[0].kind === "lambda" &&
            e.args[0].body.length === 1 && e.args[0].body[0].kind === "return") {
          const lam = e.args[0];
          const ret = lam.body[0];
          if (ret.kind !== "return") throw new Error("unreachable");
          const p = comprehensionBinder(lam, ret.value, e.obj);
          const body = emitExpr(ret.value);
          return `(set ${p} | ${p} in ${obj} && ${body})`;
        }
      }
      throw new Error(`Unsupported Dafny method call: .${e.method}() on ${ty}`);
    }

    case "lambda": {
      const ps = paramList(e.params);
      if (e.body.length === 1 && e.body[0].kind === "return")
        return `(${ps}) => ${emitExpr(e.body[0].value)}`;
      throw new Error("Unsupported: multi-statement lambda in Dafny");
    }

    case "unop": {
      const op = mapOp(e.op);
      if (op === "!" && e.expr.kind !== "var" && e.expr.kind !== "bool")
        return `!(${emitExpr(e.expr)})`;
      if (e.op === "-" && e.expr.kind === "num") return `(-(${e.expr.value}))`;
      if (e.op === "-" && e.expr.kind === "bigint") return `(-(${e.expr.value}))`;
      if (e.op === "-") return `(-(${emitExpr(e.expr)}))`;
      return `${op}(${emitExpr(e.expr)})`;
    }

    case "binop": {
      // Discriminant check: x == .Ctor → x.Ctor? (0-arg constructors only;
      // value-carrying constructors like `x == Some(v)` stay full equality).
      const op = mapOp(e.op);
      if ((op === "==" || op === "!=") && e.right.kind === "constructor" && e.right.args.length === 0) {
        const ctorName = dafnyCtorName(e.right.name.replace(/^\./, ""));
        const pred = `${emitExpr(e.left)}.${ctorName}?`;
        return op === "!=" ? `(!${pred})` : pred;
      }
      // Bitwise operators on int: translate to arithmetic
      // x >> n → x / 2^n (right shift)
      // x << n → x * 2^n (left shift)
      if (e.op === ">>" || e.op === "<<") {
        const shift = exactIntegerLiteral(e.right);
        // Cap the fold: a huge literal shift would inline an absurd numeral.
        if (shift !== null && shift >= 0n && shift <= 1024n) {
          const factor = (1n << shift).toString(10);
          return `(${emitExpr(e.left)} ${e.op === ">>" ? "/" : "*"} ${factor})`;
        }
        needPreamble("Pow2");
        return `(${emitExpr(e.left)} ${e.op === ">>" ? "/" : "*"} Pow2(${emitExpr(e.right)}))`;
      }
      // x & mask → x % (mask + 1) for literal masks of form 2^n - 1, else BitAnd
      if (e.op === "&") {
        const mask = exactIntegerLiteral(e.right);
        if (mask !== null && mask >= 0n) {
          const modulus = mask + 1n;
          if ((modulus & (modulus - 1n)) === 0n) {
            return `(${emitExpr(e.left)} % ${modulus.toString(10)})`;
          }
        }
        needPreamble("BitAnd");
        return `BitAnd(${emitExpr(e.left)}, ${emitExpr(e.right)})`;
      }
      // x | y → BitOr(x, y) (recursive, mirrors BitAnd). Dafny has no `|` on int,
      // only on bitvectors.
      if (e.op === "|") {
        needPreamble("BitOr");
        return `BitOr(${emitExpr(e.left)}, ${emitExpr(e.right)})`;
      }
      // x ^ y → BitXor(x, y) (two's-complement recursive XOR on all int,
      // supporting signed idioms like `i ^ -1 == -(i + 1)`). Dafny has no `^` on int.
      if (e.op === "^") {
        needPreamble("BitXor");
        return `BitXor(${emitExpr(e.left)}, ${emitExpr(e.right)})`;
      }
      // int→real coercion is now injected upstream in transform (toReal nodes),
      // which has full type information — including real-typed variables, not
      // just literals — so no literal-based coercion is needed here.
      return `(${wrapQuantifier(e.left)} ${op} ${emitExpr(e.right)})`;
    }

    case "implies": {
      const parts = [...e.premises.map(wrapQuantifier), emitExpr(e.conclusion)];
      return `(${parts.join(" ==> ")})`;
    }

    case "app": {
      const args = e.args.map(emitExpr);
      if (e.intrinsic) {
        if ((e.fn === "BigInt" || e.fn === "Number") && args.length === 1) return args[0];
        if (e.fn === "SetLiteral") return `{${args.join(", ")}}`;
        const preambles = Object.hasOwn(DAFNY_APP_PREAMBLES, e.fn) ? DAFNY_APP_PREAMBLES[e.fn] : undefined;
        if (preambles) for (const p of preambles) needPreamble(p);
      } else if (!e.ctorOf) {
        _nonIntrinsicRefs.add(escapeName(e.fn));
      }
      // A constructor application must spell the name the same way the
      // datatype declaration does — `dafnyCtorName`, not `escapeName`, since
      // tags come from source strings ("spec-pure") that escapeName leaves alone.
      if (e.ctorOf) return `${ctorAppHead(e.fn, e.ctorOf)}(${args.join(", ")})`;
      return `${escapeName(e.fn)}(${args.join(", ")})`;
    }

    case "field": {
      const obj = emitExpr(e.obj);
      if (e.intrinsic && (e.field === "size" || e.field === "length" || e.field === "collectionSize")) return `|${obj}|`;
      if (e.intrinsic && e.field === "keys") return `${obj}.Keys`;
      if (e.ctor && e.fromUnion) {
        const renamed = _ctorFieldRenames.get(`${e.fromUnion}.${e.ctor}.${e.field}`);
        if (renamed) return `${obj}.${escapeName(renamed)}`;
      }
      return `${obj}.${escapeName(e.field)}`;
    }

    case "toNat":
      // Dafny doesn't need toNat — just emit the inner expression
      return emitExpr(e.expr);

    case "toInt": return emitExpr(e.expr);

    case "toReal":
      return `(${emitExpr(e.expr)} as real)`;

    case "checkedToNat":
      return emitExpr(e.expr);
    case "checkedUnwrap": {
      const inner = emitExpr(e.expr);
      const bare = e.expr.kind === "var" || e.expr.kind === "field" || e.expr.kind === "index" || e.expr.kind === "checkedUnwrap";
      return bare ? `${inner}.value` : `(${inner}).value`;
    }

    case "stringIndex":
      // TS indexing returns a string; Dafny's native string subscript is a
      // char. The singleton sequence preserves the native bounds obligation.
      return `[${emitExpr(e.str)}[${emitExpr(e.idx)}]]`;

    case "index": {
      const obj = emitExpr(e.arr);
      const idx = emitExpr(e.idx);
      // Plain seq/map subscript. For maps where the result is meant to be
      // `Option<V>` (the TS `Record<K,V>[k]` shape), transform should have
      // wrapped this in an Option-coercion; here we just emit the subscript.
      return `${obj}[${idx}]`;
    }

    case "record": {
      if (e.spread) {
        if (e.fields.length === 0) {
          return emitExpr(e.spread);
        }
        const updates = e.fields.map(f => {
          const renamed = e.ctor && e.ctorOf ? _ctorFieldRenames.get(`${e.ctorOf}.${e.ctor}.${f.name}`) : undefined;
          return `${escapeName(renamed ?? f.name)} := ${emitExpr(f.value)}`;
        });
        return `${emitExpr(e.spread)}.(${updates.join(", ")})`;
      }
      // Match constructor by field names — prefer exact match over first-field heuristic
      const ctorName = resolveRecordCtorName(e);
      if (ctorName) {
        const structFields = _structureDecls.get(ctorName);
        // Always reorder by struct field name — TS object literal order ≠ Dafny
        // positional order. Pad missing optional fields with None.
        if (structFields) {
          const provided = new Map(e.fields.map(f => [f.name, f]));
          const vals = structFields.map(sf => {
            const f = provided.get(sf.name);
            if (f) return emitExpr(f.value);
            if (sf.type.kind === "optional") { needPreamble("OptionType"); return "None"; }
            if (sf.type.kind === "nullish") { needPreamble("NullishType"); return "Nullish.Undefined"; }
            return `/* missing: ${sf.name} */`;
          });
          return `${ctorName}(${vals.join(", ")})`;
        }
        const vals = e.fields.map(f => emitExpr(f.value));
        return `${ctorName}(${vals.join(", ")})`;
      }
      if (e.fields.length === 0) return `map[]`;
      const vals = e.fields.map(f => emitExpr(f.value));
      return `(${vals.join(", ")})`;
    }

    case "if":
      return `(if ${emitExpr(e.cond)} then ${emitExpr(e.then)} else ${emitExpr(e.else)})`;

    case "match": {
      const scrut = emitScrutinee(e.scrutinee);
      const arms = e.arms.map(a => `case ${translatePattern(a.pattern)} => ${emitExpr(a.body)}`);
      return `(match ${scrut} { ${arms.join(" ")} })`;
    }

    case "forall": return emitQuantifier(e, "forall");
    case "exists": return emitQuantifier(e, "exists");

    case "let": return `(var ${escapeName(e.name)}${e.type ? `: ${tyToDafny(e.type)}` : ""} := ${emitExpr(e.value)}; ${emitExpr(e.body)})`;
    case "havoc": return "*";
    // No Dafny producer: the only `default` source is the Lean return-in-loop
    // rewrite, which never runs on the Dafny path (native in-loop returns).
    case "default": throw new Error("default-value expression not produced on the Dafny path");
    case "doBlock": throw new Error("doBlock expression not produced on the Dafny path");
  }
}

/** Emit a pure expression with indentation for if/match/let. */
function emitPureExpr(e: Expr, indent: number): string {
  const pad = "  ".repeat(indent);
  switch (e.kind) {
    case "if":
      return `${pad}if ${emitExpr(e.cond)} then\n${emitPureExpr(e.then, indent + 1)}\n${pad}else\n${emitPureExpr(e.else, indent + 1)}`;
    case "match": {
      const scrut = emitScrutinee(e.scrutinee);
      const lines = [`${pad}match ${scrut} {`];
      for (const arm of e.arms) {
        lines.push(`${pad}  case ${translatePattern(arm.pattern)} =>`);
        lines.push(emitPureExpr(arm.body, indent + 2));
      }
      lines.push(`${pad}}`);
      return lines.join("\n");
    }
    case "let":
      return `${pad}var ${escapeName(e.name)}${e.type ? `: ${tyToDafny(e.type)}` : ""} := ${emitExpr(e.value)};\n${emitPureExpr(e.body, indent)}`;
    default:
      return `${pad}${emitExpr(e)}`;
  }
}

// ── Statement emission ──────────────────────────────────────

function emitStmts(stmts: Stmt[], indent: number): string {
  return stmts.map(s => emitStmt(s, indent)).join("\n");
}

function emitStmt(s: Stmt, indent: number): string {
  const pad = "  ".repeat(indent);
  switch (s.kind) {
    case "let":
      // Record literal assigned to map type → emit as map[k := v, ...]
      if (s.type.kind === "map" && s.value.kind === "record" && !s.value.spread) {
        const entries = s.value.fields.map(f => `${emitExpr({ kind: "str", value: f.name })} := ${emitExpr(f.value)}`);
        return `${pad}var ${escapeName(s.name)}: ${tyToDafny(resolveTy(s.type))} := map[${entries.join(", ")}];`;
      }
      if (s.value.kind === "havoc" || s.value.kind === "emptyMap" || s.value.kind === "emptySet" ||
          (s.value.kind === "arrayLiteral" && s.value.elems.length === 0))
        return `${pad}var ${escapeName(s.name)}: ${tyToDafny(s.type)} := ${emitExpr(s.value)};`;
      return `${pad}var ${escapeName(s.name)} := ${emitExpr(s.value)};`;
    case "declare":
      return `${pad}var ${escapeName(s.name)}: ${tyToDafny(s.type)};`;
    case "assign":
      // Transform.ts lowers a bare expression statement to an assign with target _
      // so special case this to Dafny's anonymous binding.
      if (s.target === "_") return `${pad}var _ := ${emitExpr(s.value)};`;
      return `${pad}${escapeName(s.target)} := ${emitExpr(s.value)};`;
    case "ghostLet":
      return `${pad}ghost var ${escapeName(s.name)}: ${tyToDafny(s.type)} := ${emitExpr(s.value)};`;
    case "ghostAssign":
      return `${pad}${escapeName(s.target)} := ${emitExpr(s.value)};`;
    case "assert":
      return `${pad}${s.assumed ? "assume {:axiom}" : "assert"} ${emitExpr(s.expr)};`;
    case "bind":
      // Monadic bind shouldn't appear in Dafny mode, emit as regular assign
      return `${pad}${escapeName(s.target)} := ${emitExpr(s.value)};`;
    case "let-bind":
      // Monadic let-bind shouldn't appear in Dafny mode, emit as regular let
      return `${pad}var ${escapeName(s.name)} := ${emitExpr(s.value)};`;
    case "return":
      return `${pad}return ${emitExpr(s.value)};`;
    case "break":
      return `${pad}break;`;
    case "continue":
      return `${pad}continue;`;

    case "if": {
      let out = `${pad}if ${emitExpr(s.cond)} {\n${emitStmts(s.then, indent + 1)}\n${pad}}`;
      if (s.else.length > 0) {
        if (s.else.length === 1 && s.else[0].kind === "if") {
          out += ` else ${emitStmt(s.else[0], indent).trimStart()}`;
        } else {
          out += ` else {\n${emitStmts(s.else, indent + 1)}\n${pad}}`;
        }
      }
      return out;
    }

    case "match": {
      const scrut = emitScrutinee(s.scrutinee);
      const lines = [`${pad}match ${scrut} {`];
      for (const arm of s.arms) {
        lines.push(`${pad}  case ${translatePattern(arm.pattern)} =>`);
        lines.push(emitStmts(arm.body, indent + 2));
      }
      lines.push(`${pad}}`);
      return lines.join("\n");
    }

    case "while": {
      const lines = [`${pad}while ${emitExpr(s.cond)}`];
      for (const inv of s.invariants) lines.push(`${pad}  invariant ${emitExpr(inv)}`);
      if (s.decreasing) lines.push(`${pad}  decreases ${emitExpr(s.decreasing)}`);
      lines.push(`${pad}{`);
      lines.push(emitStmts(s.body, indent + 1));
      lines.push(`${pad}}`);
      return lines.join("\n");
    }

    case "forin": {
      // Lean for-in → Dafny while loop over index
      const idx = escapeName(s.idx);
      const lines = [
        `${pad}var ${idx} := 0;`,
        `${pad}while ${idx} < ${emitExpr(s.bound)}`,
      ];
      for (const inv of s.invariants) lines.push(`${pad}  invariant ${emitExpr(inv)}`);
      lines.push(`${pad}{`);
      lines.push(emitStmts(s.body, indent + 1));
      lines.push(`${pad}  ${idx} := ${idx} + 1;`);
      lines.push(`${pad}}`);
      return lines.join("\n");
    }
  }
}

// ── Declaration emission ────────────────────────────────────

/** Emit companion `<name>_ensures` lemma for a pure function's postconditions. */
function emitEnsuresLemma(d: FnDef | FnDefByMethod): string[] {
  if (d.ensures.length === 0) return [];
  // Strip constraints like (==) from type params — ghost lemmas don't need them
  const lemmaTP = d.typeParams.length > 0 ? `<${d.typeParams.map(t => t.replace(/\(.*\)/, "")).join(", ")}>` : "";
  const fnCall: Expr = { kind: "app", fn: d.name, args: d.params.map(p => ({ kind: "var" as const, name: p.name })) };
  const lines = [
    "",
    `lemma ${escapeGeneratedName(`${d.name}${ENSURES_LEMMA_SUFFIX}`)}${lemmaTP}(${paramList(d.params)})`,
  ];
  for (const r of d.requires) lines.push(`  requires ${emitExpr(r)}`);
  for (const e of d.ensures) lines.push(`  ensures ${emitExpr(replaceVar(e, "\\result", fnCall))}`);
  lines.push(`{`);
  lines.push(`}`);
  return lines;
}

function emitDecl(d: Decl): string {
  _resultName = "res";  // default; methodHeader bumps it if a param is named `res`
  switch (d.kind) {
    case "inductive": {
      const tp = d.typeParams?.length ? `<${d.typeParams.join(", ")}>` : "";
      // Dafny requires a destructor shared across constructors to have a single
      // type. Two TS variants can legitimately share a field name with different
      // types (e.g. label.targetId: string vs leaf.targetId: string?). Detect
      // such collisions and make those destructors per-constructor unique. Safe:
      // variant-field reads lower to positional match bindings, never named
      // destructors on the union (a name shared with differing types isn't even
      // accessible on the union type in TS), so nothing references the old name.
      const typesByField = new Map<string, Set<string>>();
      for (const c of d.constructors)
        for (const f of c.fields) {
          let s = typesByField.get(f.name);
          if (!s) { s = new Set(); typesByField.set(f.name, s); }
          s.add(tyToDafny(f.type));
        }
      const collides = new Set([...typesByField].filter(([, s]) => s.size > 1).map(([n]) => n));
      const ctors = d.constructors.map(c => {
        if (c.fields.length === 0) return dafnyCtorName(c.name);
        const fields = c.fields.map(f => collides.has(f.name) ? { ...f, name: `${f.name}_${c.name.replace(/[^A-Za-z0-9_'?]/g, "_")}` } : f);
        return `${dafnyCtorName(c.name)}(${paramList(fields)})`;
      });
      return `datatype ${escapeName(d.name)}${tp} = ${ctors.join(" | ")}`;
    }

    case "structure": {
      const tp = d.typeParams?.length ? `<${d.typeParams.join(", ")}>` : "";
      return `datatype ${escapeName(d.name)}${tp} = ${escapeName(d.name)}(${paramList(d.fields)})`;
    }

    case "type-alias": {
      return `type ${escapeName(d.name)} = ${tyToDafny(d.target)}`;
    }

    case "opaque-type": {
      // Abstract type — no definition. `(==)` so it can sit inside datatypes
      // that derive structural equality. Never constructed or destructured.
      // `0` (auto-init) only when a havoc of this type needs a witness to
      // satisfy definite assignment — `var x: T := *` requires it.
      const autoInit = _havocedTypeNames.has(d.name) ? ", 0" : "";
      return `type ${escapeName(d.name)}(==${autoInit})`;
    }

    case "def": {
      const tp = d.typeParams.length > 0 ? `<${d.typeParams.join(", ")}>` : "";
      const inlineEnsures = (d.pureEnsures ?? _pureEnsures) === "inline";
      const hasInlineEnsures = inlineEnsures && d.ensures.length > 0;
      let ret = tyToDafny(d.returnType);
      if (hasInlineEnsures) {
        const resName = chooseResultBinder(d.params, { ensures: d.ensures });
        ret = `(${resName}: ${ret})`;
      }
      const lines = [`function ${escapeName(d.name)}${tp}(${paramList(d.params)}): ${ret}`];
      for (const r of d.requires) lines.push(`  requires ${emitExpr(r)}`);
      if (hasInlineEnsures) for (const e of d.ensures) lines.push(`  ensures ${emitExpr(e)}`);
      if (d.decreases) lines.push(`  decreases ${emitExpr(d.decreases)}`);
      lines.push(`{`);
      lines.push(emitPureExpr(d.body, 1));
      lines.push(`}`);
      if (!inlineEnsures) lines.push(...emitEnsuresLemma(d));
      return lines.join("\n");
    }

    case "def-by-method": {
      const tp = d.typeParams.length > 0 ? `<${d.typeParams.join(", ")}>` : "";
      const inlineEnsures = (d.pureEnsures ?? _pureEnsures) === "inline";
      const hasInlineEnsures = inlineEnsures && d.ensures.length > 0;
      const paramsStr = paramList(d.params);
      const retTyStr = tyToDafny(d.returnType);
      const specSignature = `${tp}(${paramsStr}): ${retTyStr}`;
      const requires = d.requires.map(r => `  requires ${emitExpr(r)}`);
      // The functional specification is the proof author's to write: a bodyless
      // `<name>_fun_spec` stub, which the .dfy completes by adding a body after its
      // signature. The generated file parses and resolves on its own (an empty
      // function body would not), and the proof adds lines instead of editing
      // between generated braces.
      const spec = escapeGeneratedName(`${d.name}${SPEC_FUNCTION_SUFFIX}`);
      let fnRet = retTyStr;
      if (hasInlineEnsures) {
        const resName = chooseResultBinder(d.params, { ensures: d.ensures, body: d.methodBody });
        fnRet = `(${resName}: ${retTyStr})`;
      }
      const fnSignature = `${tp}(${paramsStr}): ${fnRet}`;
      const lines = [
        `function ${spec}${specSignature}`, ...requires, "",
        `function ${escapeName(d.name)}${fnSignature}`, ...requires,
      ];
      if (hasInlineEnsures) for (const e of d.ensures) lines.push(`  ensures ${emitExpr(e)}`);
      if (d.decreases) lines.push(`  decreases ${emitExpr(d.decreases)}`);
      lines.push(`{`);
      lines.push(`  ${spec}(${d.params.map(p => escapeName(p.name)).join(", ")})`);
      lines.push(`}`);
      lines.push(`by method {`);
      lines.push(emitStmts(d.methodBody, 1));
      lines.push(`}`);
      if (!inlineEnsures) lines.push(...emitEnsuresLemma(d));
      return lines.join("\n");
    }

    case "method": {
      const tp = d.typeParams.length > 0 ? `<${d.typeParams.join(", ")}>` : "";
      const lines = [methodHeader(`method ${escapeName(d.name)}${tp}`, d.params, d.returnType, d)];
      for (const r of d.requires) lines.push(`  requires ${emitExpr(r)}`);
      for (const e of d.ensures) lines.push(`  ensures ${emitExpr(e)}`);
      if (d.decreases) lines.push(`  decreases ${emitExpr(d.decreases)}`);
      lines.push(`{`);
      lines.push(emitStmts(d.body, 1));
      lines.push(`}`);
      return lines.join("\n");
    }

    case "class": {
      const lines = [`class ${escapeName(d.name)} {`];
      for (const f of d.fields) {
        lines.push(`  var ${escapeName(f.name)}: ${tyToDafny(f.type)}`);
      }
      if (d.fields.length > 0 && d.methods.length > 0) lines.push("");
      for (const m of d.methods) {
        lines.push(`  ${methodHeader(`method ${escapeName(m.name)}`, m.params, m.returnType, m)}`);
        for (const r of m.requires) lines.push(`    requires ${emitExpr(r)}`);
        for (const e of m.ensures) lines.push(`    ensures ${emitExpr(e)}`);
        lines.push(`  {`);
        lines.push(emitStmts(m.body, 2));
        lines.push(`  }`);
      }
      lines.push(`}`);
      return lines.join("\n");
    }

    case "const": {
      return `const ${escapeName(d.name)}: ${tyToDafny(d.type)} := ${emitExpr(d.value)}`;
    }

    case "extern": {
      // `:axiom` makes Dafny accept the missing body. Pure externs are
      // uninterpreted functions (deterministic/extensional); impure externs are
      // methods, so every invocation gets an independent arbitrary result
      // constrained only by its per-call contract.
      const name = escapeName(d.name);
      const tp = d.typeParams.length > 0 ? `<${d.typeParams.join(", ")}>` : "";
      const params = d.params.map(p => ({ name: escapeName(p.name), type: tyToDafny(p.type) }));
      const returnType = tyToDafny(d.returnType);
      const externBound = new Set([...d.params.map(p => p.name), _resultName, "\\result"]);
      for (const c of [...d.requires, ...d.ensures]) collectFreeVarNames(c, externBound, _nonIntrinsicRefs);
      if (d.impure) {
        const scope = { requires: d.requires, ensures: d.ensures, body: [] as Stmt[] };
        const lines = [methodHeader(
          `method {:axiom} ${name}${tp}`,
          d.params, d.returnType, scope, true,
        )];
        const reqs = d.requires.map(emitExpr);
        for (const r of reqs) lines.push(`  requires ${r}`);
        for (const e of d.ensures) lines.push(`  ensures ${emitExpr(e)}`);
        _emittedExternAxioms.push({
          name,
          kind: "method",
          source: "extern",
          typeParams: [...d.typeParams],
          params,
          returnType,
          returns: [{ name: _resultName, type: returnType }],
          requires: reqs,
        });
        return lines.join("\n");
      }
      const lines = [`function {:axiom} ${name}${tp}(${paramList(d.params)}): ${returnType}`];
      const reqs = d.requires.map(emitExpr);
      for (const r of reqs) lines.push(`  requires ${r}`);
      for (const e of d.ensures) lines.push(`  ensures ${emitExpr(e)}`);
      _emittedExternAxioms.push({
        name,
        kind: "function",
        source: "extern",
        typeParams: [...d.typeParams],
        params,
        returnType,
        returns: [],
        requires: reqs,
      });
      return lines.join("\n");
    }

    case "namespace": {
      // Dafny doesn't need namespaces — flatten declarations
      return d.decls.map(emitDecl).join("\n\n");
    }
  }
}

// ── File emission ───────────────────────────────────────────

// ── Preamble helpers ────────────────────────────────────────

/** Preamble tracking — emitters add keys via `needPreamble(key)`, emitDafnyFile emits them. */
const DAFNY_APP_PREAMBLES: Record<string, readonly DafnyPreambleKey[]> = {
  Some: ["OptionType"], None: ["OptionType"],
  SetToSeq: ["SetToSeq"], JSFloorDiv: ["JSFloorDiv"], JSRem: ["JSRem"],
  JSTruncDiv: ["JSTruncDiv"], JSStringLt: ["JSStringLt"], CeilReal: ["CeilReal"],
  FloorReal: ["FloorReal"], TruncReal: ["TruncReal"], StringFromCharCode: ["StringFromCharCode"],
  NatToString: ["NatToString"], IntToString: ["NatToString", "IntToString"],
  MathAbs: ["MathAbs"], MathMin: ["MathMin"], MathMax: ["MathMax"],
  IsSafeIntegerReal: ["IsSafeIntegerReal"], MathAbsReal: ["MathAbsReal"],
  MathMinReal: ["MathMinReal"], MathMaxReal: ["MathMaxReal"],
  MaxOfSeq: ["MathMax", "MaxOfSeq"], MinOfSeq: ["MathMin", "MinOfSeq"],
  MaxOfSeqReal: ["MathMaxReal", "MaxOfSeqReal"], MinOfSeqReal: ["MathMinReal", "MinOfSeqReal"],
  SeqIntToReal: ["SeqIntToReal"], Perm: ["Perm"], SetFromSeq: ["SetFromSeq"],
};
const _neededPreambles = new Set<DafnyPreambleKey>();
function needPreamble(key: DafnyPreambleKey) { _neededPreambles.add(key); }
let _nonIntrinsicRefs = new Set<string>();

function collectFreeVarNames(e: Expr, bound: ReadonlySet<string>, out: Set<string>): void {
  if (e.kind === "var") { if (!bound.has(e.name)) out.add(escapeName(e.name)); return; }
  if (e.kind === "forall" || e.kind === "exists") {
    collectFreeVarNames(e.body, new Set([...bound, e.var]), out); return;
  }
  if (e.kind === "let") {
    collectFreeVarNames(e.value, bound, out);
    collectFreeVarNames(e.body, new Set([...bound, e.name]), out); return;
  }
  if (e.kind === "match") {
    collectFreeVarNames(e.scrutinee, bound, out);
    for (const a of e.arms) collectFreeVarNames(a.body, new Set([...bound, ...patternBinders(a.pattern)]), out);
    return;
  }
  if (e.kind === "lambda") return;
  forEachExprChild(e, c => collectFreeVarNames(c, bound, out));
}

/** Preamble keys required by the most recent `emitDafnyFile` call. */
export function activePreambleKeys(): ReadonlySet<DafnyPreambleKey> {
  return new Set(_neededPreambles);
}

/** Declaration-level `{:axiom}` entries emitted by the most recent `emitDafnyFile` call. */
let _emittedExternAxioms: DafnyAxiomInfo[] = [];
let _emittedAxioms: DafnyAxiomInfo[] = [];
let _emittedUnprobedAxioms: UnprobedAxiom[] = [];
export function emittedAxioms(): DafnyAxiomInfo[] {
  return [..._emittedAxioms];
}
export function emittedUnprobedAxioms(): UnprobedAxiom[] {
  return [..._emittedUnprobedAxioms];
}

/** Effective JS-clamp semantics for `arr.slice(lo, hi)`, resolved from project
 *  config plus file directives before emission. */
let _useSafeSlice = false;

// Source of generated collection helpers, selected independently of string semantics.
let _dafnyLibrary: LscOptions["dafny-library"] = DEFAULT_OPTIONS["dafny-library"];

// The selected model controls literals, character helpers, and verifier flags.
let _stringSemantics: LscOptions["string-semantics"] = DEFAULT_OPTIONS["string-semantics"];
function isUtf16(): boolean { return _stringSemantics === "javascript-utf16"; }

// Default placement of //@ ensures on locally defined pure functions.
let _pureEnsures: LscOptions["pure-ensures"] = DEFAULT_OPTIONS["pure-ensures"];

/**
 * The names of the functions, predicates, lemmas and methods declared in Dafny
 * `text`, in order: a declaration starts its line, may carry modifiers
 * (`ghost`, `opaque`, …) and attributes (`{:axiom}`), and is never in a comment.
 */
export function declaredNames(text: string): string[] {
  const declaration = /^\s*(?:(?:ghost|opaque|static|twostate|least|greatest)\s+)*(?:function|predicate|lemma|method)(?:\s+\{:[^}]*\})*\s+([A-Za-z_][A-Za-z0-9_]*)/gm;
  return [...text.matchAll(declaration)].map(m => m[1]);
}

/**
 * Every function, predicate, lemma and method the preambles declare, so tools reading
 * Dafny results can tell lsc's own helpers from the user's members. The
 * profile-dependent entries only change literals, so either variant gives the same names.
 */
export const DAFNY_HELPER_NAMES: ReadonlySet<string> = new Set(
  DAFNY_PREAMBLE_KEYS.flatMap(key => declaredNames(renderPreamble(key, false))),
);

// ── Constructor and record helpers ───────────────────────────

let _recordCtors = new Map<string, string>();
let _structureDecls = new Map<string, { name: string; type: Ty }[]>();
let _declaredTypes = new Set<string>();
let _ambiguousCtors = new Set<string>();
// `"<union>.<ctor>.<field>"` → per-constructor destructor name, for fields the
// inductive emission renames (shared name, differing types). Field reads and
// datatype updates with a pinned ctor must use the renamed destructor.
let _ctorFieldRenames = new Map<string, string>();

function buildRecordCtorMap(decls: Decl[]) {
  _recordCtors = new Map();
  _structureDecls = new Map();
  _declaredTypes = new Set();
  _ambiguousCtors = new Set();
  _ctorFieldRenames = new Map();
  const ctorSeen = new Set<string>();
  function collectDecl(d: Decl) {
    if (d.kind === "structure") {
      _declaredTypes.add(d.name);
      _structureDecls.set(d.name, d.fields);
      if (d.fields.length > 0) _recordCtors.set(d.fields[0].name, d.name);
    }
    if (d.kind === "inductive") {
      _declaredTypes.add(d.name);
      // Constructor names shared by two datatypes in this module (Expr.let vs
      // Stmt.let) can't be used bare — emitters must qualify them.
      for (const c of d.constructors) {
        if (ctorSeen.has(c.name)) _ambiguousCtors.add(c.name);
        ctorSeen.add(c.name);
      }
      // Mirror the destructor renaming the inductive case of emitDecl performs
      // (shared field name, differing types → per-constructor names), so reads
      // and updates can be translated to the renamed destructors.
      const typesByField = new Map<string, Set<string>>();
      for (const c of d.constructors)
        for (const f of c.fields) {
          let s = typesByField.get(f.name);
          if (!s) { s = new Set(); typesByField.set(f.name, s); }
          s.add(tyToDafny(f.type));
        }
      const collides = new Set([...typesByField].filter(([, s]) => s.size > 1).map(([n]) => n));
      for (const c of d.constructors)
        for (const f of c.fields) {
          if (!collides.has(f.name)) continue;
          _ctorFieldRenames.set(`${d.name}.${c.name}.${f.name}`,
            `${f.name}_${c.name.replace(/[^A-Za-z0-9_'?]/g, "_")}`);
        }
    }
    if (d.kind === "type-alias") _declaredTypes.add(d.name);
    if (d.kind === "def") _declaredTypes.add(d.name);
    if (d.kind === "namespace") for (const inner of d.decls) collectDecl(inner);
  }
  for (const d of decls) collectDecl(d);
}

/** Resolve a Ty to a Dafny-safe type, falling back to string for undeclared user types. */
function resolveTy(ty: Ty): Ty {
  if (ty.kind === "user" && !_declaredTypes.has(ty.name)) return { kind: "string" };
  if (ty.kind === "optional") return { ...ty, inner: resolveTy(ty.inner) };
  if (ty.kind === "nullish") return { kind: "nullish", inner: resolveTy(ty.inner) };
  if (ty.kind === "array") return { kind: "array", elem: resolveTy(ty.elem) };
  if (ty.kind === "tuple") return { kind: "tuple", elems: ty.elems.map(resolveTy) };
  if (ty.kind === "map") return { kind: "map", key: resolveTy(ty.key), value: resolveTy(ty.value) };
  if (ty.kind === "set") return { kind: "set", elem: resolveTy(ty.elem) };
  return ty;
}

/** Constructor names come from source strings (string-union values like
 *  "spec-pure", discriminated-union tags), which may contain characters no
 *  TS identifier has. Sanitize only the candidate spelling, keeping the original
 *  literal as the cache key so distinct literals cannot collapse onto one entry.
 *  Identifier-shaped tags retain their existing source-name mapping. */
function dafnyCtorName(name: string): string {
  return _userDafnyNames.get(name) ?? escapeGeneratedName(name, name.replace(/[^A-Za-z0-9_'?]/g, "_"));
}

function qualifyCtor(name: string, type?: string): string {
  const rawName = name.replace(/^\./, "");
  // hasOwn: a ctor literally named "constructor" (the IR's own Expr variant)
  // must not hit Object.prototype.constructor through the bare index.
  const mapped = (Object.hasOwn(CTOR_MAP, rawName) ? CTOR_MAP[rawName] : undefined) ?? dafnyCtorName(rawName);
  if (type) return `${type}.${mapped}`;
  return mapped;
}

/** Translate a backend-neutral match pattern to Dafny syntax.
 *  ".ctorName field1 field2" → "ctorName(field1, field2)"
 *  ".ctorName" → "ctorName"
 *  literal value → quoted Dafny string
 *  "_" → "_"
 */
const CTOR_MAP: Record<string, string> = {
  "some": "Some",
  "none": "None",
  "nullishUndefined": "Undefined",
  "nullishNull": "Null",
  "nullishValue": "Value",
};

function translatePattern(p: MatchPattern): string {
  if (p.kind === "wild") return "_";
  if (p.kind === "literal") return emitExpr({ kind: "str", value: p.value });
  if (p.ctor === "nullishValue" || p.ctor === "nullishNull" || p.ctor === "nullishUndefined") {
    needPreamble("NullishType");
  }
  const ctorName = (Object.hasOwn(CTOR_MAP, p.ctor) ? CTOR_MAP[p.ctor] : undefined) ?? dafnyCtorName(p.ctor);
  if (p.binders.length === 0) return ctorName;
  return `${ctorName}(${p.binders.map(b => b === "_" ? "_" : escapeName(b)).join(", ")})`;
}


export function emitDafnyFile(
  file: Module,
  tsFileName?: string,
  options: LscOptions = DEFAULT_OPTIONS,
  resolvedPreambles?: ResolvedDafnyPreambles,
): string {
  // Programmatic callers share the CLI's compatibility checks.
  options = resolveOptions(options, tsFileName ?? "Dafny emission");
  _resultName = "res";
  _useSafeSlice = options["safe-slice"];
  _stringSemantics = options["string-semantics"];
  _dafnyLibrary = options["dafny-library"];
  _pureEnsures = options["pure-ensures"];
  resetDafnyNameCache();
  buildRecordCtorMap(file.decls);
  _neededPreambles.clear();
  _nonIntrinsicRefs.clear();
  _emittedExternAxioms = [];
  _emittedAxioms = [];
  _emittedUnprobedAxioms = [];
  _havocedTypeNames.clear();
  collectHavocedTypeNames(file.decls, _havocedTypeNames);

  // Track successfully emitted pure defs — method wrappers are only
  // skipped when the corresponding pure def was actually emitted.
  const emittedPureDefs = new Set<string>();

  // Emit a decl, rolling back any preamble requirements it registered if it
  // throws, so callers that catch an emission error never observe partial
  // emitter state.
  const emitDeclTx = (d: Decl): string => {
    const saved = new Set(_neededPreambles);
    const savedRefs = new Set(_nonIntrinsicRefs);
    const savedAxioms = _emittedExternAxioms.length;
    try {
      return emitDecl(d);
    } catch (e) {
      _neededPreambles.clear();
      for (const k of saved) _neededPreambles.add(k);
      _nonIntrinsicRefs = savedRefs;
      _emittedExternAxioms.length = savedAxioms;
      throw e;
    }
  };

  // Emit declarations
  const declLines: string[] = [];
  for (const decl of file.decls) {
    if (decl.kind === "method" && emittedPureDefs.has(decl.name)) continue;
    if (decl.kind === "namespace") {
      // Emit each inner declaration separately so failures name the exact
      // pure declaration that could not be translated.
      for (const inner of decl.decls) {
        try {
          declLines.push("");
          declLines.push(emitDeclTx(inner));
          if (inner.kind === "def") emittedPureDefs.add(inner.name);
        } catch (e) {
          const name = "name" in inner ? inner.name : "unknown";
          const reason = e instanceof Error ? e.message : String(e);
          const source = tsFileName ? ` in ${tsFileName}` : "";
          throw new Error(`Dafny emission failed for '${name}'${source}: ${reason}`);
        }
      }
      continue;
    }
    try {
      declLines.push("");
      declLines.push(emitDeclTx(decl));
      if (decl.kind === "def-by-method") emittedPureDefs.add(decl.name);
    } catch (e) {
      const name = "name" in decl ? decl.name : "unknown";
      const reason = e instanceof Error ? e.message : String(e);
      const source = tsFileName ? ` in ${tsFileName}` : "";
      throw new Error(`Dafny emission failed for '${name}'${source}: ${reason}`);
    }
  }

  // Build output with needed preambles
  const lines: string[] = [];
  if (tsFileName) lines.push(`// Generated by lsc from ${tsFileName}`);
  // Record every UTF-16 selection, including strings introduced by helpers.
  if (isUtf16()) lines.push("// lsc options: string-semantics=javascript-utf16");

  const preambleOverrides = resolvedPreambles ?? options["dafny-preambles"];
  const includes = new Set<string>();
  for (const key of DAFNY_PREAMBLE_KEYS) {
    if (!_neededPreambles.has(key)) continue;
    const inc = preambleOverrides[key]?.include;
    if (inc !== undefined) includes.add(inc.replace(/\\/g, "/"));
  }
  if (includes.size > 0) {
    lines.push("");
    for (const inc of includes) lines.push(`include ${JSON.stringify(inc)}`);
  }

  const emittedPreambleNames = new Set<string>();
  const emittedAxiomsList: DafnyAxiomInfo[] = [];
  const unprobedList: UnprobedAxiom[] = [];
  for (const key of DAFNY_PREAMBLE_KEYS) {
    if (!_neededPreambles.has(key)) continue;
    for (const n of declaredNames(renderPreamble(key, false))) emittedPreambleNames.add(n);
    if (key === "OptionType") { emittedPreambleNames.add("Some"); emittedPreambleNames.add("None"); }
    if (key === "NullishType") { emittedPreambleNames.add("Value"); emittedPreambleNames.add("Null"); emittedPreambleNames.add("Undefined"); }
    const override = preambleOverrides[key];
    if (override) {
      if (override.inline !== undefined) {
        for (const n of declaredNames(override.inline)) emittedPreambleNames.add(n);
        lines.push("");
        lines.push(override.inline);
        unprobedList.push(...findAxiomTokens(override.inline, { preamble: key }));
      }
      continue;
    }
    const rendered = renderPreamble(key, isUtf16());
    lines.push("");
    lines.push(rendered);
    const builtinAxioms = BUILTIN_PREAMBLE_AXIOMS[key];
    if (builtinAxioms) emittedAxiomsList.push(...builtinAxioms);
  }
  for (const name of _nonIntrinsicRefs) {
    if (emittedPreambleNames.has(name)) {
      throw new Error(`Non-intrinsic reference '${name}' collides with generated Dafny preamble helper '${name}'`);
    }
  }
  lines.push(...declLines);
  emittedAxiomsList.push(..._emittedExternAxioms);
  _emittedAxioms = emittedAxiomsList;
  _emittedUnprobedAxioms = unprobedList;
  return lines.join("\n") + "\n";
}
