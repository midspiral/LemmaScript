/**
 * Lean emitter — IR → Lean text. Beyond serialization it makes type-driven
 * decisions: Bool-vs-Prop connectives, dropping Repr/DecidableEq for
 * opaque-tainted types, discriminator/destructor lowering, method dispatch,
 * and support-import selection.
 */

import type { Expr, Stmt, Decl, Module, MatchPattern } from "./ir.js";
import { anyExpr, anyExprInStmts, decimalNumberLiteral, forEachExprChild, forEachStmtChild, usesName, usesNameInDecl, patternBinders, patternCtor } from "./ir.js";
import type { Ty } from "./typedir.js";
import { containsNat, forEachTyChild, optAbsent } from "./typedir.js";
import { freshName, freshNameWhere, isUserName } from "./names.js";

// ── Ty → Lean type string ──────────────────────────────────

function tyToLean(ty: Ty): string {
  switch (ty.kind) {
    case "nat": return qualIntrinsic("Nat");
    case "int": return qualIntrinsic("Int");
    case "real":
      // Real arithmetic isn't supported by the Lean backend yet: ℝ is
      // noncomputable and needs Mathlib's real-number development, so we fail
      // fast here rather than emit Lean that can't compile.
      //
      // Workarounds, in order of preference:
      //   1. If integer division was intended, write `Math.floor(a / b)` — it
      //      lowers to flooring integer division on Lean (no real involved).
      //   2. For `bigint` operands, `/` is already integer division — declaring
      //      the value `bigint` instead of `number` keeps it off the real path.
      //   3. If the file genuinely needs reals, restrict it to Dafny with a
      //      `//@ backend dafny` directive.
      // Full Lean real support is feasible but was set aside: it needs
      // `import Mathlib.Data.Real.Basic`, `noncomputable def`s for real-valued
      // functions, and the Int→ℝ coercion (see the stashed WIP for a sketch).
      throw new Error("real arithmetic is not supported by the Lean backend (needs noncomputable ℝ / Mathlib).");
    case "bool": return qualIntrinsic("Bool");
    case "string": return qualIntrinsic("String");
    case "void": return qualIntrinsic("Unit");
    case "null": return qualIntrinsic("Unit");
    case "array": {
      const elem = tyToLean(ty.elem);
      const arr = qualIntrinsic("Array");
      return elem.includes(" ") ? `${arr} (${elem})` : `${arr} ${elem}`;
    }
    case "tuple":
      // Right-nested Prod: `A × B × C` = `A × (B × C)`. Parenthesize any element
      // whose rendering has a space so it binds tighter than `×` (e.g. `A → B`).
      return ty.elems.map(el => {
        const s = tyToLean(el);
        return s.includes(" ") ? `(${s})` : s;
      }).join(" × ");
    case "map": {
      const k = tyToLean(ty.key);
      const v = tyToLean(ty.value);
      const kStr = k.includes(" ") ? `(${k})` : k;
      const vStr = v.includes(" ") ? `(${v})` : v;
      return `${qualIntrinsic("Std.HashMap")} ${kStr} ${vStr}`;
    }
    case "set": {
      const elem = tyToLean(ty.elem);
      const hs = qualIntrinsic("Std.HashSet");
      return elem.includes(" ") ? `${hs} (${elem})` : `${hs} ${elem}`;
    }
    case "optional": {
      const inner = tyToLean(ty.inner);
      const opt = qualIntrinsic("Option");
      return inner.includes(" ") ? `${opt} (${inner})` : `${opt} ${inner}`;
    }
    case "nullish": {
      _needsNullish = true;
      const inner = tyToLean(ty.inner);
      const nul = qualIntrinsic("Nullish");
      return inner.includes(" ") ? `${nul} (${inner})` : `${nul} ${inner}`;
    }
    case "user": return escapeName(ty.name);
    case "fn": {
      const params = ty.params.length === 0 ? [qualIntrinsic("Unit")] : ty.params.map(p => {
        const s = tyToLean(p);
        return s.includes(" ") ? `(${s})` : s;
      });
      const ret = tyToLean(ty.result);
      const retStr = ret.includes(" ") ? `(${ret})` : ret;
      return [...params, retStr].join(" → ");
    }
    // Out-of-subset (`any`/`unknown`) — an opaque carrier, so unmodeled payloads
    // (e.g. a `details` field never inspected by the verified code) pass through
    // but real ops on them fail loudly. Mirrors the Dafny backend's
    // `type Unknown(==, 0)`. The decl is emitted once, in the first file that
    // needs it (the def file imports the types file, so no duplicate).
    case "unknown": _needsUnknown = true; return "Unknown";
  }
}

// ── Lean keyword escaping ────────────────────────────────────

const LEAN_KEYWORDS = new Set([
  // Declarations, modifiers, and module commands
  "def", "abbrev", "theorem", "lemma", "example", "structure", "class", "instance",
  "inductive", "coinductive", "opaque", "axiom", "constant", "universe", "variable",
  "variables", "mutual", "attribute", "import", "export", "open", "section",
  "namespace", "end", "set_option", "private", "protected", "public", "local",
  "scoped", "noncomputable", "partial", "unsafe", "meta", "nonrec", "rec",
  "where", "deriving", "extends", "omit", "include", "hiding", "renaming",
  "generalizing", "initialize", "builtin_initialize",
  // Syntax, notations, and metaprogramming
  "prefix", "infix", "infixl", "infixr", "postfix", "notation", "macro",
  "macro_rules", "syntax", "elab", "elab_rules", "declare_syntax_cat",
  // Terms, control flow, and do-notation
  "match", "matches", "nomatch", "nofun", "with", "if", "bif", "then", "else",
  "do", "let", "letI", "let_fun", "let_delayed", "mut", "return", "for", "in",
  "while", "break", "continue", "repeat", "until", "unless", "try", "catch",
  "finally", "by", "fun", "forall", "exists", "have", "haveI", "show", "suffices",
  "calc", "at", "from", "to", "sorry", "match_expr",
  // Termination and fixpoints
  "decreasing", "termination_by", "decreasing_by",
  "partial_fixpoint", "inductive_fixpoint", "coinductive_fixpoint",
  // Universes and Bool constructors (invalid as plain let-binders)
  "Type", "Sort", "Prop", "true", "false",
  // Common identifiers reserved by Mathlib syntax active under `import LemmaScript`
  "alias", "assert", "deprecate", "says", "seal", "stacks", "sudo", "unseal", "using",
  // Velvet command keywords
  "method", "returns", "given", "requires", "signals", "ensures", "prove_correct",
  "invariant", "done_with",
]);

// The return-value identifier for the method currently being emitted. Default
// `res`, but primed (e.g. `res'`) when a module identifier is named `res` — set
// by the method case. `\result` in an ensures/body must use the same name.
let _resultName = "res";
let _invariantIndex = 0;
let _rangeIndex = 0;

// `_root_` cannot be bound in Lean without capturing `_root_.<intrinsic>`,
// and guillemets (`«_root_»`) still denote the same Lean Name. Shifting
// `_root_'*` by one prime is a collision-free bijection (TS identifiers
// cannot contain `'`, and compiler-primed `_root_'` shifts to `_root_''`).
const escapeSeg = (seg: string): string =>
  /^_root_'*$/.test(seg) ? `${seg}'` : LEAN_KEYWORDS.has(seg) ? `«${seg}»` : seg;

function escapeName(name: string): string {
  // \result is carried through the IR as the var name "\\result"; render it
  // as the method's return-value identifier (matches `returns (res : T)`).
  if (name === "\\result") return _resultName;
  if (name.includes(".")) {
    const escaped = name.split(".").map(escapeSeg).join(".");
    if (name.startsWith("Pure.") && _fileNamespace &&
        (_fileNamespace === "Pure" || _topDecls.has("Pure") || _fileBinders.has("Pure"))) {
      return `_root_.LS.${leanNsSegment(_fileNamespace)}.${escaped}`;
    }
    return escaped;
  }
  return escapeSeg(name);
}

// ── Operator precedence (for parenthesization) ──────────────

const PREC: Record<string, number> = {
  "↔": 0,  // Lean: Iff (20) binds looser than → (25)
  "→": 1, "∨": 2, "∧": 3,
  "=": 4, "≠": 4, "≥": 4, "≤": 4, ">": 4, "<": 4,
  "+": 5, "-": 5, "++": 5, "arrayConcat": 5, "*": 6, "/": 6, "%": 6,
};

function prec(op: string): number { return PREC[op] ?? 10; }

// ── Constructor registry (for union discriminator/destructor lowering) ──
//
// Lean, unlike Dafny, has no `x.Ctor?` discriminator test or `x.field`
// projection on a multi-constructor inductive — both must be lowered to a
// `match`. Doing so needs each union's constructor shapes. The inductives live
// in the `.types.lean` file, but discriminator/destructor expressions also
// appear in the `.def.lean` method bodies; since `lsc` emits both files in one
// process (types first), we accumulate the registry across calls rather than
// clearing it per file.
type CtorInfo = { name: string; fields: { name: string; type: Ty }[] };
const _unionDecls = new Map<string, Extract<Decl, { kind: "inductive" }>>();

// Types that transitively reference an `opaque` type or function field can't
// derive `Repr` or `DecidableEq` (neither provides them). `Inhabited` still
// derives (via the empty array / first constructor / `fun _ => default`), so
// only those two are dropped. "Unknown" (the `any`/`unknown` carrier) and
// "__Fn" (function-typed fields) are tainted by construction.
const _opaqueNames = new Set<string>(["Unknown", "__Fn"]);
const _typeRefs = new Map<string, Set<string>>();
const _typeAliases = new Map<string, Ty>();
const _taintedTypes = new Set<string>();
const _topDecls = new Set<string>();
let _fileBinders = new Set<string>();
let _fileNamespace: string | null = null;
const _boundVars = new Map<string, number>();
let _pendingTopDecls = new Set<string>();
let _pendingPureDecls = new Set<string>();
let _inPureNs = false;

function withBound<T>(names: Iterable<string>, fn: () => T): T {
  const list = [...names];
  for (const n of list) _boundVars.set(n, (_boundVars.get(n) ?? 0) + 1);
  try {
    return fn();
  } finally {
    for (const n of list) {
      const c = (_boundVars.get(n) ?? 1) - 1;
      if (c <= 0) _boundVars.delete(n); else _boundVars.set(n, c);
    }
  }
}

/** Qualify a bare single-segment Lean intrinsic when shadowed in this module;
 *  dotted intrinsics are ALWAYS `_root_.`-qualified so sibling modules in `LS.*`
 *  (e.g. `LS.Int.tmod`, `LS.Option.some`) can never capture them (#561, #582). */
const intrinsic = (name: string, qualified: string): string =>
  _topDecls.has(name) || _fileBinders.has(name) || _fileNamespace === name ? qualified : name;
const qualIntrinsic = (dotted: string): string => {
  if (dotted.startsWith("_root_.")) return dotted;
  if (dotted.includes(".")) return `_root_.${dotted}`;
  return intrinsic(dotted, `_root_.${dotted}`);
};
const leanNsSegment = (name: string): string =>
  /^_root_'*$/.test(name)
    ? `${name}'`
    : name !== "_" && /^[A-Za-z_][A-Za-z0-9_']*$/.test(name) && !LEAN_KEYWORDS.has(name)
      ? name
      : `«${name}»`;
const emitUserRef = (name: string): string => {
  if (_fileNamespace && !name.includes(".") && !_boundVars.has(name)) {
    if (_inPureNs && _pendingPureDecls.has(name)) {
      return `_root_.LS.${leanNsSegment(_fileNamespace)}.Pure.${escapeName(name)}`;
    }
    if (!_inPureNs && _pendingTopDecls.has(name)) {
      return `_root_.LS.${leanNsSegment(_fileNamespace)}.${escapeName(name)}`;
    }
  }
  if (_fileNamespace && _inPureNs && name.startsWith("Pure.") && _pendingPureDecls.has(name.slice(5))) {
    return `_root_.LS.${leanNsSegment(_fileNamespace)}.Pure.${escapeName(name.slice(5))}`;
  }
  return escapeName(name);
};
const optSome = (): string => intrinsic("some", "_root_.Option.some");
const optNone = (): string => intrinsic("none", "_root_.Option.none");

/** Collect every declaration and local-binder name introduced in `decls`. */
function collectBinders(decls: Decl[], into = new Set<string>()): Set<string> {
  const addExpr = (e: Expr): void => {
    if (e.kind === "forall" || e.kind === "exists") into.add(e.var);
    else if (e.kind === "let") into.add(e.name);
    else if (e.kind === "lambda") e.params.forEach(p => into.add(p.name));
    else if (e.kind === "match") e.arms.forEach(a => patternBinders(a.pattern).forEach(b => into.add(b)));
    forEachExprChild(e, addExpr, addStmt);
  };
  const addStmt = (s: Stmt): void => {
    if (s.kind === "let" || s.kind === "let-bind" || s.kind === "ghostLet" || s.kind === "declare") into.add(s.name);
    else if (s.kind === "forin") into.add(s.idx);
    else if (s.kind === "match") s.arms.forEach(a => patternBinders(a.pattern).forEach(b => into.add(b)));
    forEachStmtChild(s, addExpr, addStmt);
  };
  for (const d of decls) {
    if (d.kind === "namespace") { collectBinders(d.decls, into); continue; }
    into.add(d.name);
    if ("typeParams" in d && d.typeParams) d.typeParams.forEach(t => into.add(t));
    if (d.kind === "def") { d.params.forEach(p => into.add(p.name)); addExpr(d.body); if (d.decreases) addExpr(d.decreases); }
    else if (d.kind === "method") { d.params.forEach(p => into.add(p.name)); d.requires.forEach(addExpr); d.ensures.forEach(addExpr); d.body.forEach(addStmt); }
    else if (d.kind === "extern") { d.params.forEach(p => into.add(p.name)); d.requires.forEach(addExpr); d.ensures.forEach(addExpr); }
    else if (d.kind === "const") addExpr(d.value);
  }
  return into;
}

function collectUserRefs(ty: Ty, into: Set<string>): void {
  if (ty.kind === "user") into.add(ty.name.includes("<") ? ty.name.slice(0, ty.name.indexOf("<")) : ty.name);
  else if (ty.kind === "unknown") into.add("Unknown");
  else if (ty.kind === "fn") { into.add("__Fn"); forEachTyChild(ty, c => collectUserRefs(c, into)); }
  else forEachTyChild(ty, c => collectUserRefs(c, into));
}

function registerInductives(decls: Decl[]): void {
  for (const d of decls) {
    if (d.kind === "inductive") {
      _unionDecls.set(d.name, d);
      const refs = new Set<string>();
      for (const c of d.constructors) for (const f of c.fields) collectUserRefs(f.type, refs);
      _typeRefs.set(d.name, refs);
    } else if (d.kind === "structure") {
      const refs = new Set<string>();
      for (const f of d.fields) collectUserRefs(f.type, refs);
      _typeRefs.set(d.name, refs);
    } else if (d.kind === "type-alias") {
      _typeAliases.set(d.name, d.target);
      const refs = new Set<string>();
      collectUserRefs(d.target, refs);
      _typeRefs.set(d.name, refs);
    } else if (d.kind === "opaque-type") {
      _opaqueNames.add(d.name);
    }
  }
  // Fixpoint: a type is tainted if it references an opaque or already-tainted type.
  let changed = true;
  while (changed) {
    changed = false;
    for (const [name, refs] of _typeRefs) {
      if (_taintedTypes.has(name)) continue;
      if ([...refs].some(r => _opaqueNames.has(r) || _taintedTypes.has(r))) {
        _taintedTypes.add(name);
        changed = true;
      }
    }
  }
}

/** Deriving clause, dropping `Repr`/`DecidableEq` for opaque-tainted types. */
function emitDeriving(name: string, deriving: string[]): string {
  const der = _taintedTypes.has(name) ? deriving.filter(x => x !== "Repr" && x !== "DecidableEq") : deriving;
  return der.length > 0 ? `\nderiving ${der.map(qualIntrinsic).join(", ")}` : "";
}

let _needsJSString = false;
let _needsNullish = false;
let _needsUnknown = false;
let _unknownEmitted = false;  // across files in one run — the def file imports the types file
let _depIfCounter = 0;

/** Allocate a dependent proof binder (`_h0`, `_h1`, ...) avoiding both module
 *  source names and every binder/parameter in the file (including imported
 *  extern parameters that may not appear in the importing source). */
function freshDepHyp(): string {
  return freshNameWhere(`_h${_depIfCounter++}`, n => isUserName(n) || _fileBinders.has(n));
}

// Bool-vs-Prop context. Lean keeps `Bool` and `Prop` distinct; the IR uses the
// Prop connectives (∧/∨/¬) uniformly. In a computational position the connectives
// may need to be the Bool ones (&&/||/!). They are only *required* when a connective
// has an operand that does not coerce Bool→Prop — see `needsBoolConnectives`. A body
// built only from decidable atoms (comparisons, Bool-returning calls) coerces fine
// and stays in the more proof-friendly Prop form.
let _boolCtx = false;

const LEAN_CTOR_MAP: Record<string, string> = {
  "nullishUndefined": "undefined",
  "nullishNull": "null",
  "nullishValue": "value",
};

// Lean `inductive` parses declaration modifiers right after `|`, so only these
// 8 modifier tokens fail as bare constructor names; other keywords (such as
// `until`, `prefix`, `at`) are valid bare constructors after `|` and `.`.
const LEAN_CTOR_MODIFIERS = new Set([
  "meta", "noncomputable", "nonrec", "partial",
  "private", "protected", "public", "unsafe",
]);

/** Constructor names come from source strings (string-union values,
 *  discriminated-union tags) and may contain non-identifier characters
 *  ("spec-pure") or Lean decl-modifier keywords ("private"); guillemet-quote
 *  those — exact and collision-free. */
function leanCtorName(name: string): string {
  if (Object.hasOwn(LEAN_CTOR_MAP, name)) {
    _needsNullish = true;
    return LEAN_CTOR_MAP[name];
  }
  return /^[A-Za-z_][A-Za-z0-9_'!?]*$/.test(name) && !LEAN_CTOR_MODIFIERS.has(name) ? name : `«${name}»`;
}

/** Render a match pattern to Lean syntax: `_`, a quoted literal, or `.ctor args`. */
function renderLeanPattern(p: MatchPattern): string {
  if (p.kind === "wild") return "_";
  if (p.kind === "literal") return emitExpr({ kind: "str", value: p.value });
  return "." + [leanCtorName(p.ctor), ...p.binders.map(escapeName)].join(" ");
}

// A Bool-valued atom that does NOT coerce to Prop: an inlined union discriminator
// (lowered to a match-bool `match x with | .C .. => true | _ => false`) or a raw
// `match` used as a Bool — neither has a `Decidable` instance Lean can synthesize
// through the `match`. Under a Prop connective (∧/∨/¬) such an operand is a type
// error, so its presence forces the whole body to Bool connectives.
/** Constructor tests need no equality on payloads. Keep enum equality stable
 *  when the emitted type actually derives DecidableEq. */
function matchDiscriminator(e: Expr): CtorInfo | undefined {
  if (e.kind !== "binop" || (e.op !== "=" && e.op !== "≠") || e.right.kind !== "constructor") return;
  const rhs = e.right;
  if (rhs.args && rhs.args.length > 0) return;
  const rawType = rhs.type;
  const baseType = rawType?.includes("<") ? rawType.slice(0, rawType.indexOf("<")) : rawType;
  const decl = baseType ? _unionDecls.get(baseType) : undefined;
  if (!decl) return;
  const ctor = decl.constructors.find(c => c.name === rhs.name);
  if (ctor && (ctor.fields.length > 0 || !decl.deriving.includes("DecidableEq") || _taintedTypes.has(decl.name))) return ctor;
}

function isNonCoercibleBoolAtom(e: Expr): boolean {
  if (e.kind === "match" || matchDiscriminator(e) !== undefined) return true;
  if (e.kind === "field" && Boolean(e.fromUnion)) return true;
  if (e.kind === "if") return isNonCoercibleBoolAtom(e.then) || isNonCoercibleBoolAtom(e.else);
  if (e.kind === "let") return isNonCoercibleBoolAtom(e.body);
  return false;
}

function hasPropBranch(e: Expr): boolean {
  if (e.kind === "match") return e.arms.some(a => isPropValued(a.body) || hasPropBranch(a.body));
  if (e.kind === "if") return isPropValued(e.then) || isPropValued(e.else) || hasPropBranch(e.then) || hasPropBranch(e.else);
  if (e.kind === "let") return isPropValued(e.body) || hasPropBranch(e.body);
  return false;
}

// A ∧/∨/¬/↔ connective with a non-coercible operand — the specific node that
// would fail to elaborate if emitted in Prop form.
function connectiveHasNonCoercibleOperand(e: Expr): boolean {
  if (e.kind === "binop" && (e.op === "∧" || e.op === "∨" || e.op === "↔")) return isNonCoercibleBoolAtom(e.left) || isNonCoercibleBoolAtom(e.right);
  if (e.kind === "unop" && e.op === "¬") return isNonCoercibleBoolAtom(e.expr);
  return false;
}

// Expressions that carry an elaboration-time proof obligation (`by grind` / `by omega`)
// and therefore need enclosing control flow (`if`, `&&`/`||`, `→`, early-exit `if`)
// to bind their guard hypothesis dependently.
const needsDepProof = (e: Expr): boolean => e.kind === "checkedUnwrap" || e.kind === "checkedToNat";

// True iff some ∧/∨/¬ connective in `e` has a non-coercible operand, i.e. emitting
// the body with Prop connectives would fail to elaborate. (A decidable atom coerces,
// so a body with no such operand stays Prop — this keeps arithmetic predicates like
// `x ≥ 0 ∧ x < n` in `∧` form rather than forcing `&&`.)
function needsBoolConnectives(e: Expr): boolean {
  return anyExpr(e, x =>
    connectiveHasNonCoercibleOperand(x) ||
    ((x.kind === "binop" && (x.op === "∧" || x.op === "∨") && anyExpr(x.right, needsDepProof)) ||
     (x.kind === "if" && (anyExpr(x.then, needsDepProof) || anyExpr(x.else, needsDepProof)))),
  );
}

function emitMethodCall(objTy: Ty, method: string, monadic: boolean, obj: string, args: string[]): string {
  const tyKind = objTy.kind;
  // Nullish<T> discriminators (#304)
  if (tyKind === "nullish") {
    _needsNullish = true;
    if (method === "isNull" || method === "isUndefined" || method === "isValue") {
      return `(${obj}).${method}`;
    }
  }
  // Array methods
  if (tyKind === "array") {
    if (method === "map")      return `${obj}.${monadic ? "mapM" : "map"} ${args[0]}`;
    if (method === "filter")   return `${obj}.${monadic ? "filterM" : "filter"} ${args[0]}`;
    if (method === "every")    return `${obj}.${monadic ? "allM" : "all"} ${args[0]}`;
    if (method === "some")     return `${obj}.${monadic ? "anyM" : "any"} ${args[0]}`;
    if (method === "reduce" && args.length === 2) return `(${obj}.foldl ${args[0]} ${args[1]})`;
    if (method === "includes") return args.length > 1 ? `(${obj}.extract ${args[1]} ${obj}.size).contains ${args[0]}` : `${obj}.contains ${args[0]}`;
    if (method === "find")     return `${obj}.find? ${args[0]}`;
    if (method === "join")     return `(${qualIntrinsic("String.intercalate")} ${args[0]} ${obj}.toList)`;
    if (method === "with")     return `${obj}.set! ${args[0]} ${args[1]}`;
    if (method === "push")     return args.length === 1 ? `${qualIntrinsic("Array.push")} ${obj} ${args[0]}` : `${obj} ++ #[${args.join(", ")}]`;
    if (method === "unshift")  return `(#[${args.join(", ")}] ++ ${obj})`;
    if (method === "concat")   return args.length === 1 ? `${qualIntrinsic("Array.push")} ${obj} ${args[0]}` : `${obj} ++ #[${args.join(", ")}]`;
    // arr.slice → Array.extract. No-arg slice is a full copy (Array is a value
    // type in Lean, so the receiver itself); one arg drops the prefix, two args
    // give the half-open range. Matches JS for non-negative bounds (negative
    // indices are unsupported — same caveat as the Dafny backend's direct slice).
    if (method === "slice" && args.length === 0) return obj;
    if (method === "slice" && args.length === 1) return `${obj}.extract ${args[0]} ${obj}.size`;
    if (method === "slice" && args.length === 2) return `${obj}.extract ${args[0]} ${args[1]}`;
  }
  // String methods
  if (tyKind === "string") {
    if (method === "indexOf") {
      if (args.length !== 1 && args.length !== 2) {
        throw new Error(`Lean string.indexOf expects 1 or 2 arguments, got ${args.length}`);
      }
      _needsJSString = true;
      return args.length === 1
        ? `${qualIntrinsic("JSString.indexOf")} ${obj} ${args[0]}`
        : `${qualIntrinsic("JSString.indexOfFrom")} ${obj} ${args[0]} ${args[1]}`;
    }
    if (method === "slice") {
      _needsJSString = true;
      return args.length === 1
        ? `${qualIntrinsic("JSString.slice")} ${obj} ${args[0]} (${obj}.length : ${qualIntrinsic("Int")})`
        : `${qualIntrinsic("JSString.slice")} ${obj} ${args[0]} ${args[1]}`;
    }
  }
  // Map methods
  if (tyKind === "map") {
    if (method === "get") {
      const valTy = objTy.kind === "map" ? objTy.value : undefined;
      if (valTy?.kind === "optional" && optAbsent(valTy) === "undefined") {
        return `(match ${obj}.get? ${args[0]} with | ${optSome()} _mv => _mv | ${optNone()} => ${optNone()})`;
      }
      if (valTy?.kind === "optional" && optAbsent(valTy) === "null") {
        _needsNullish = true;
        return `(match ${obj}.get? ${args[0]} with | ${optSome()} (${optSome()} _mv) => ${qualIntrinsic("Nullish.value")} _mv | ${optSome()} ${optNone()} => ${qualIntrinsic("Nullish.null")} | ${optNone()} => ${qualIntrinsic("Nullish.undefined")})`;
      }
      if (valTy?.kind === "nullish") {
        _needsNullish = true;
        return `(match ${obj}.get? ${args[0]} with | ${optSome()} _mv => _mv | ${optNone()} => ${qualIntrinsic("Nullish.undefined")})`;
      }
      return `${obj}.get? ${args[0]}`;
    }
    if (method === "getDirect") return `${obj}.get! ${args[0]}`;
    if (method === "has")       return `${obj}.contains ${args[0]}`;
    if (method === "set")       return `${obj}.insert ${args[0]} ${args[1]}`;
    if (method === "delete")    return `${obj}.erase ${args[0]}`;
  }
  // Set methods
  if (tyKind === "set") {
    if (method === "has") return `${obj}.contains ${args[0]}`;
    if (method === "add") return `${obj}.insert ${args[0]}`;
    if (method === "delete") return `${obj}.erase ${args[0]}`;
  }
  throw new Error(`Unsupported Lean method call: .${method}() on ${tyKind}`);
}

// ── Expression emission ─────────────────────────────────────

// Some Lean term forms extend their body as far as possible: `∀`/`∃` bodies,
// and `if`/`let` tails. As an operator operand they would swallow the operator
// — `(if c then 1 else 0) + r` written bare parses as `if c then 1 else (0 + r)`.
// Wrap these forms in parens so the operand is closed before the operator.
// (`match` self-parenthesizes in `emitExpr`, and other forms close via
// precedence, so neither needs wrapping here.)
function wrapOperand(sub: Expr, parentPrec?: number): string {
  const inner = emitExpr(sub, parentPrec);
  return (sub.kind === "forall" || sub.kind === "exists" ||
          sub.kind === "if" || sub.kind === "let")
    ? `(${inner})` : inner;
}

/** Switch to Bool connectives for an `if` condition that puts a `match` or
 *  discriminator under ∧/∨/¬/↔ (Lean cannot synthesize `Decidable` through a
 *  Prop match), and ascribe `: Bool` when a bare `match`/`if`/`let` mixes
 *  non-coercible Bool and Prop branches. */
function emitIfCond(cond: Expr): string {
  const prev = _boolCtx;
  const needsBoolAscribe = isNonCoercibleBoolAtom(cond) && hasPropBranch(cond);
  if (!_boolCtx && (needsBoolAscribe || anyExpr(cond, connectiveHasNonCoercibleOperand))) _boolCtx = true;
  try {
    const emitted = emitExpr(cond);
    return needsBoolAscribe ? `(${emitted} : ${intrinsic("Bool", "_root_.Bool")})` : emitted;
  } finally { _boolCtx = prev; }
}

function emitExpr(e: Expr, parentPrec?: number): string {
  switch (e.kind) {
    // `undefined` is the IR's spelling of the absent optional (mirrors dafny-emit's None)
    case "var": return e.name === "undefined" ? optNone() : e.name === "Int.ofNat" ? qualIntrinsic("Int.ofNat") : emitUserRef(e.name);
    case "num": return decimalNumberLiteral(e.value);
    // Already canonical decimal; Lean's `Int` is mathematical, so no `n` suffix.
    case "bigint": return e.value;
    case "bool": return e.value ? "true" : "false";
    case "str": return `"${e.value.replace(/\\/g, '\\\\').replace(/"/g, '\\"').replace(/\n/g, '\\n')}"`;

    case "constructor": {
      if (e.type === "Nullish") _needsNullish = true;
      // With type: emit `Type.name` (unambiguous; needed in expression positions
      // like `match ... | .none => Type.some x` where elaboration can't infer).
      // Without type: emit `.name` (dotted form; works in pattern positions
      // and where the expected type is clear from context).
      const head = e.type
        ? (e.intrinsic ? qualIntrinsic(`${e.type}.${leanCtorName(e.name)}`) : `${escapeName(e.type)}.${leanCtorName(e.name)}`)
        : `.${leanCtorName(e.name)}`;
      if (!e.args || e.args.length === 0) return head;
      const args = e.args.map(a => {
        const s = emitExpr(a);
        return (a.kind === "binop" || a.kind === "unop" || a.kind === "implies" || a.kind === "app" || a.kind === "methodCall" || a.kind === "if" || a.kind === "let" || s.startsWith("-")) ? `(${s})` : s;
      });
      return `${head} ${args.join(" ")}`;
    }
    case "arrayLiteral":
      if (e.elems.length === 0) return `#[]`;
      return `#[${e.elems.map(el => emitExpr(el)).join(", ")}]`;
    case "arrayRange": return `((${qualIntrinsic("Array.range")} ${emitExpr(e.length)}).map ${qualIntrinsic("Int.ofNat")})`;
    case "seqDistinct": {
      const s = emitExpr(e.expr);
      const arg = (e.expr.kind === "binop" || e.expr.kind === "unop" || e.expr.kind === "implies" || e.expr.kind === "app" || e.expr.kind === "methodCall" || e.expr.kind === "if" || e.expr.kind === "let" || e.expr.kind === "match" || s.startsWith("-")) ? `(${s})` : s;
      return `${arg}.toList.eraseDups.toArray`;
    }
    case "tupleLiteral":
      return `(${e.elems.map(el => emitExpr(el)).join(", ")})`;
    case "tupleProj": {
      // Right-nested Prod projection: element i is `.2`×i then `.1`, except the
      // last (i = arity-1) which is `.2`×i with no trailing `.1`.
      const obj = emitExpr(e.obj);
      const twos = ".2".repeat(e.index);
      return e.index === e.arity - 1 ? `${obj}${twos}` : `${obj}${twos}.1`;
    }
    case "emptyMap": return `∅`;
    case "mapLiteral": {
      const wrapArg = (a: Expr) => {
        const s = emitExpr(a);
        return (a.kind === "binop" || a.kind === "unop" || a.kind === "implies" || a.kind === "app" || a.kind === "methodCall")
          ? `(${s})` : s;
      };
      return e.entries.reduce(
        (acc, ent) => `(${acc}.insert ${wrapArg(ent.key)} ${wrapArg(ent.value)})`,
        "∅",
      );
    }
    case "emptySet": return `∅`;
    case "default": return `(_root_.Inhabited.default : ${tyToLean(e.type)})`;
    case "doBlock": return `(do\n${emitStmts(e.body, 2)})`;

    case "methodCall": {
      const obj = emitExpr(e.obj);
      let unwrapObj = e.obj;
      while (unwrapObj.kind === "record" && unwrapObj.spread && unwrapObj.fields.length === 0) {
        unwrapObj = unwrapObj.spread;
      }
      const wrap = unwrapObj.kind === "binop" || unwrapObj.kind === "app" || unwrapObj.kind === "methodCall" || unwrapObj.kind === "if" || unwrapObj.kind === "let";
      const receiver = wrap ? `(${obj})` : obj;
      if (e.fnField) {
        const fnArgs = e.args.map(a => {
          const s = emitExpr(a);
          return (a.kind === "binop" || a.kind === "unop" || a.kind === "implies" || a.kind === "app" || a.kind === "methodCall" || a.kind === "if" || a.kind === "let" || a.kind === "match" || s.startsWith("-")) ? `(${s})` : s;
        });
        const target = `${receiver}.${escapeName(e.method)}`;
        return fnArgs.length === 0 ? `(${target} ())` : `(${target} ${fnArgs.join(" ")})`;
      }
      // Predicate-taking array methods require a Bool-valued callback even when
      // the surrounding expression returns an array/option rather than Bool.
      // Usually Lean can coerce a decidable Prop-valued predicate. A predicate
      // containing a raw Bool match cannot be coerced through ∧/∨/¬, though, so
      // switch just that callback to computational connectives. This is local:
      // setting the enclosing definition's Bool context would incorrectly
      // affect unrelated arguments and would still miss predicates inside an
      // Array-returning definition such as `xs.filter(...)`.
      const predicateMethod = e.objTy.kind === "array" &&
        ["filter", "every", "some", "find"].includes(e.method);
      const args = e.args.map((a, i) => {
        const prevBoolCtx = _boolCtx;
        if (predicateMethod && i === 0) _boolCtx = prevBoolCtx || needsBoolConnectives(a);
        let rendered: string;
        try {
          rendered = emitExpr(a);
        } finally {
          _boolCtx = prevBoolCtx;
        }
        return (a.kind === "binop" || a.kind === "unop" || a.kind === "implies" || a.kind === "app" || a.kind === "methodCall" || a.kind === "if" || a.kind === "let" || a.kind === "match" || rendered.startsWith("-"))
          ? `(${rendered})` : rendered;
      });
      return emitMethodCall(e.objTy, e.method, e.monadic, receiver, args);
    }

    case "lambda": {
      const params = e.params.length === 0
        ? (e.typedParams ? `(_ : ${qualIntrinsic("Unit")})` : "()")
        : e.params.map(p => e.typedParams ? `(${escapeName(p.name)} : ${tyToLean(p.type)})` : escapeName(p.name)).join(" ");
      return withBound(e.params.map(p => p.name), () => {
        // Single return statement → expression lambda
        if (e.body.length === 1 && e.body[0].kind === "return") {
          return `(fun ${params} => ${emitExpr(e.body[0].value)})`;
        }
        // Multi-statement → do block
        return `(fun ${params} => do\n${emitStmts(e.body, 2)})`;
      });
    }

    case "unop": {
      if (e.op === "¬") return _boolCtx ? `!(${emitExpr(e.expr)})` : `¬(${emitExpr(e.expr)})`;
      if (e.op !== "-") throw new Error(`Unsupported Lean unary operator: ${e.op}`);
      if (e.expr.kind === "num" || e.expr.kind === "bigint") return `-${e.expr.value}`;
      const inner = emitExpr(e.expr);
      const needsParen = e.expr.kind !== "var" && e.expr.kind !== "toInt" &&
        e.expr.kind !== "field" && e.expr.kind !== "index" && e.expr.kind !== "match";
      return needsParen ? `(-(${inner}))` : `(-${inner})`;
    }

    case "binop": {
      const discriminator = matchDiscriminator(e);
      if (discriminator) {
        const [yes, no] = e.op === "=" ? ["true", "false"] : ["false", "true"];
        const fields = discriminator.fields.length > 0 ? " .." : "";
        return `(match ${emitExpr(e.left)} with | .${leanCtorName(discriminator.name)}${fields} => ${yes} | _ => ${no})`;
      }
      // `k in m` (map/set membership) → `m.contains k` in Lean. Dafny has
      // native `in`; Lean uses the method form for HashMap/HashSet.
      if (e.op === "in") {
        const recv = emitExpr(e.right);
        const wrap = e.right.kind === "binop" || e.right.kind === "app" || e.right.kind === "methodCall";
        return `${wrap ? `(${recv})` : recv}.contains ${emitExpr(e.left)}`;
      }
      if (!(e.op in PREC) && e.op !== "==" && e.op !== "!=") {
        throw new Error(`Unsupported Lean binary operator: ${e.op}`);
      }
      const op = e.op === "arrayConcat" ? "++"
        : _boolCtx && e.op === "∧" ? "&&"
        : _boolCtx && e.op === "∨" ? "||"
        : _boolCtx && e.op === "↔" ? "=="
        : e.op;
      // In Lean 4, `&&`, `||`, `∧`, and `∨` are non-dependent, so
      // `checkedUnwrap` (`(x).get (by grind)`) in the right operand has no
      // hypothesis in context. Emit dependent `if _h : ...` when the RHS contains
      // a `checkedUnwrap` so Lean puts the presence guard in scope for `grind`.
      if ((e.op === "∧" || e.op === "∨") && anyExpr(e.right, needsDepProof)) {
        const l = emitIfCond(e.left);
        const r = emitExpr(e.right);
        const condProp = isPropValued(e.left) ? l : `(${l}) = true`;
        const h = freshDepHyp();
        const tVal = _boolCtx ? "true" : intrinsic("True", "_root_.True");
        const fVal = _boolCtx ? "false" : intrinsic("False", "_root_.False");
        const rExpr = _boolCtx && isPropValued(e.right) ? `${intrinsic("decide", "_root_.Decidable.decide")} (${r})` : r;
        return e.op === "∧"
          ? `(if ${h} : ${condProp} then (${rExpr}) else ${fVal})`
          : `(if ${h} : ${condProp} then ${tVal} else (${rExpr}))`;
      }
      // Comparisons and ↔ do not chain in Lean. In particular, a Boolean
      // postcondition `res = (s = t)` must keep its inner equality grouped.
      // When `↔` lowers to `==` in Bool context, `==` binds tighter than `&&`/`||`.
      const childPrec = _boolCtx && e.op === "↔" ? prec("=") + 1
        : ["↔", "=", "≠", "<", "≤", ">", "≥"].includes(e.op) ? prec(e.op) + 1
        : prec(e.op);
      // `-`, `/`, `%` are left-associative and non-associative, so an equal-
      // precedence right operand must be parenthesized: `a - (b - c)` would
      // otherwise emit as `a - b - c`, i.e. `(a - b) - c`.
      const rightPrec = ["-", "/", "%"].includes(e.op) ? prec(e.op) + 1 : childPrec;
      const s = `${wrapOperand(e.left, childPrec)} ${op} ${wrapOperand(e.right, rightPrec)}`;
      return (parentPrec !== undefined && prec(e.op) < parentPrec) ? `(${s})` : s;
    }

    case "implies": {
      // Premises bind at →'s level: a nested-implication premise must keep its
      // parens (→ is right-associative, so `(a → b) → c` ≠ `a → b → c`), and
      // ↔ binds looser than → in Lean. The conclusion is the right-assoc tail,
      // where a nested implication is safe bare — only ↔ needs parens there.
      // When any later premise or the conclusion contains `checkedUnwrap`
      // (`(x).get (by grind)`), bind earlier premises dependently via
      // `∀ (_hN : p), ...` so Lean puts each premise in local proof context.
      const wrapIff = (x: Expr) => x.kind === "binop" && x.op === "↔" ? `(${emitExpr(x)})` : undefined;
      const tailHasCU = (idx: number): boolean =>
        anyExpr(e.conclusion, needsDepProof) ||
        e.premises.slice(idx + 1).some(p => anyExpr(p, needsDepProof));
      let acc = wrapIff(e.conclusion) ?? emitExpr(e.conclusion);
      for (let i = e.premises.length - 1; i >= 0; i--) {
        const p = e.premises[i];
        if (tailHasCU(i)) {
          const pStr = emitExpr(p);
          const pProp = isPropValued(p) ? pStr : `(${pStr}) = true`;
          const h = freshDepHyp();
          acc = `∀ (${h} : ${pProp}), ${acc}`;
        } else {
          acc = `${wrapOperand(p, prec("→"))} → ${acc}`;
        }
      }
      return parentPrec !== undefined ? `(${acc})` : acc;
    }

    case "app": {
      // A bare negative literal argument (`f -7 2`) parses as subtraction in Lean.
      const args = e.args.map(a => {
        const s = emitExpr(a);
        return (a.kind === "binop" || a.kind === "unop" || a.kind === "implies" || a.kind === "app" || a.kind === "methodCall" || a.kind === "if" || a.kind === "let" || a.kind === "match" || s.startsWith("-")) ? `(${s})` : s;
      });
      // Datatype constructor (tagged by transform): Lean needs the qualified name
      // `BaseType.variant`; a bare `variant` is an unknown identifier. (Dafny keeps
      // the bare form, so its output is unaffected.)
      if (e.ctorOf) {
        const ctor = leanCtorName(e.fn);
        const base = escapeName(e.ctorOf);
        return args.length ? `${base}.${ctor} ${args.join(" ")}` : `${base}.${ctor}`;
      }
      // Compiler-generated intrinsic apps arrive explicitly tagged so user
      // functions/callbacks named `ToString`, `Some`, etc. are never hijacked.
      if (e.intrinsic) {
        if (e.fn === "Some" && args.length === 1) return `${optSome()} ${args[0]}`;
        if (e.fn === "None" && args.length === 0) return optNone();
        if (e.fn === "SetToSeq" && args.length === 1) return `${args[0]}.toArray`;
        if (e.fn === "SetFromSeq" && args.length === 1) return `${qualIntrinsic("Std.HashSet.ofList")} ${args[0]}.toList`;
        if (e.fn === "ToString" && args.length === 1) return `${intrinsic("toString", "_root_.ToString.toString")} ${args[0]}`;
        if (e.fn === "JSRem" && args.length === 2) return `${qualIntrinsic("Int.tmod")} ${args[0]} ${args[1]}`;
        if (e.fn === "JSTruncDiv" && args.length === 2) return `${qualIntrinsic("Int.tdiv")} ${args[0]} ${args[1]}`;
        if (e.fn === "Perm" && args.length === 2) return `(${args[0]}.toList).Perm (${args[1]}.toList)`;
        const fnName = qualIntrinsic(e.fn);
        return args.length ? `${fnName} ${args.join(" ")}` : fnName;
      }
      const fnName = emitUserRef(e.fn);
      return args.length ? `${fnName} ${args.join(" ")}` : fnName;
    }

    case "field": {
      // Union destructor (tagged by transform): `x.field` where x is a
      // multi-constructor inductive. Lean has no projection there, so match the
      // owning constructor, bind the field positionally, and ignore the rest.
      // Other constructors fall to `default` — the source guards every such
      // access with a discriminator test, so that branch is never reached.
      if (e.fromUnion) {
        const ctors = _unionDecls.get(e.fromUnion)?.constructors;
        // Pin the owning ctor when given (field names repeat across variants
        // with distinct types or narrowed provenance); otherwise project the
        // field from every constructor carrying it with a common Lean type so
        // reads after reassignment return the live variant's value rather than `default`.
        let owners = e.ctor
          ? ctors?.filter(c => c.name === e.ctor)
          : ctors?.filter(c => c.fields.some(f => f.name === e.field));
        if (owners && owners.length > 0 && ctors) {
          const firstIdx = owners[0].fields.findIndex(f => f.name === e.field);
          const fty = tyToLean(owners[0].fields[firstIdx].type);
          const compatible = Boolean(e.ctor) || owners.every(c => {
            const idx = c.fields.findIndex(f => f.name === e.field);
            return idx >= 0 && tyToLean(c.fields[idx].type) === fty;
          });
          if (compatible) {
            const arms = owners.map(owner => {
              const idx = owner.fields.findIndex(f => f.name === e.field);
              const pats = owner.fields.map((_, i) => (i === idx ? "_v" : "_")).join(" ");
              return `| .${leanCtorName(owner.name)} ${pats} => _v`;
            });
            const fallback = owners.length < ctors.length ? ` | _ => (_root_.Inhabited.default : ${fty})` : "";
            return `(match ${emitExpr(e.obj)} with ${arms.join(" ")}${fallback})`;
          }
        }
      }
      const obj = emitExpr(e.obj);
      const wrap = e.obj.kind !== "var" && e.obj.kind !== "num" && e.obj.kind !== "bigint" && e.obj.kind !== "bool";
      const field = e.intrinsic && e.field === "collectionSize" ? "size" : escapeName(e.field);
      return wrap ? `(${obj}).${field}` : `${obj}.${field}`;
    }

    case "toNat": {
      const inner = emitExpr(e.expr);
      const wrap = e.expr.kind !== "var" && e.expr.kind !== "num" && e.expr.kind !== "bigint";
      return wrap ? `(${inner}).toNat` : `${inner}.toNat`;
    }

    case "toInt": return `(${emitExpr(e.expr)} : ${qualIntrinsic("Int")})`;

    case "checkedUnwrap":
      return `((${emitExpr(e.expr)}).get (by grind))`;

    case "checkedToNat":
      return `(_root_.LemmaScript.checkedToNat (${emitExpr(e.expr)}))`;

    case "toReal":
      // A real value reached the Lean backend via coercion (e.g. number `/`).
      // Same unsupported-real story as the `real` type case in tyToLean.
      throw new Error("real arithmetic is not supported by the Lean backend (needs noncomputable ℝ / Mathlib).");

    case "stringIndex":
      _needsJSString = true;
      return `(${qualIntrinsic("JSString.index")} (${emitExpr(e.str)}) (${emitExpr(e.idx)}))`;

    case "index": {
      const arr = emitExpr(e.arr);
      // Parenthesize a low-precedence array expr (e.g. a function application)
      // so the index binds to the whole thing, not its last token.
      const wrap = e.arr.kind === "app" || e.arr.kind === "binop" || e.arr.kind === "methodCall" || e.arr.kind === "if" || e.arr.kind === "let" || e.arr.kind === "unop";
      return `${wrap ? `(${arr})` : arr}[${emitExpr(e.idx)}]!`;
    }

    case "record": {
      if (e.spread && e.fields.length === 0) {
        return emitExpr(e.spread);
      }
      if (e.spread && e.ctorOf && _unionDecls.has(e.ctorOf)) {
        const ctors = _unionDecls.get(e.ctorOf)!.constructors;
        const hasAllFields = (c: CtorInfo) => e.fields.every(f => c.fields.some(cf => cf.name === f.name));
        const targetCtors = (e.ctor ? ctors.filter(c => c.name === e.ctor) : ctors).filter(hasAllFields);
        if (targetCtors.length > 0) {
          const updatesByName = new Map(e.fields.map(f => [f.name, emitExpr(f.value)]));
          const updText = [...updatesByName.values()].join(" ");
          const arms = targetCtors.map(c => {
            const pats: string[] = [];
            const args: string[] = [];
            const usedBinders = new Set<string>();
            c.fields.forEach((cf, i) => {
              const upd = updatesByName.get(cf.name);
              if (upd !== undefined) {
                pats.push("_");
                args.push(`(${upd})`);
              } else {
                const bv = freshNameWhere(`_f${i}`, name =>
                  isUserName(name) ||
                  usedBinders.has(name) ||
                  e.fields.some(f => usesName(f.value, name)) ||
                  updText.includes(name)
                );
                usedBinders.add(bv);
                pats.push(bv);
                args.push(bv);
              }
            });
            const patStr = pats.length > 0 ? `.${leanCtorName(c.name)} ${pats.join(" ")}` : `.${leanCtorName(c.name)}`;
            const base = escapeName(e.ctorOf!);
            const rhsStr = args.length > 0 ? `${base}.${leanCtorName(c.name)} ${args.join(" ")}` : `${base}.${leanCtorName(c.name)}`;
            return `| ${patStr} => ${rhsStr}`;
          });
          const fallback = targetCtors.length < ctors.length ? " | _other => _other" : "";
          return `(match ${emitExpr(e.spread)} with ${arms.join(" ")}${fallback})`;
        }
      }
      const fields = e.fields.map(f => `${escapeName(f.name)} := ${emitExpr(f.value)}`);
      if (e.spread) return `{ ${emitExpr(e.spread)} with ${fields.join(", ")} }`;
      return `{ ${fields.join(", ")} }`;
    }

    case "if": {
      const hasCU = anyExpr(e.then, needsDepProof) || anyExpr(e.else, needsDepProof);
      if (hasCU) {
        const c = emitIfCond(e.cond);
        const condProp = isPropValued(e.cond) ? c : `(${c}) = true`;
        const h = freshDepHyp();
        const t = emitExpr(e.then);
        const f = emitExpr(e.else);
        const tExpr = _boolCtx && isPropValued(e.then) ? `${intrinsic("decide", "_root_.Decidable.decide")} (${t})` : t;
        const fExpr = _boolCtx && isPropValued(e.else) ? `${intrinsic("decide", "_root_.Decidable.decide")} (${f})` : f;
        return `(if ${h} : ${condProp} then (${tExpr}) else (${fExpr}))`;
      }
      return `if ${emitIfCond(e.cond)} then ${emitExpr(e.then)} else ${emitExpr(e.else)}`;
    }

    case "match": {
      // Always parenthesize inline matches — Lean parses alternatives greedily,
      // so any token after an arm body (`→`, another match's `|`, etc.) would
      // bleed into the last `.none` case without explicit bracketing.
      const scrut = emitExpr(e.scrutinee);
      const arms = e.arms.map(a =>
        `| ${renderLeanPattern(a.pattern)} => ${withBound(patternBinders(a.pattern), () => emitExpr(a.body))}`);
      return `(match ${scrut} with ${arms.join(" ")})`;
    }

    case "forall": return `∀ ${escapeName(e.var)} : ${tyToLean(e.type)}, ${withBound([e.var], () => emitExpr(e.body))}`;
    case "exists": return `∃ ${escapeName(e.var)} : ${tyToLean(e.type)}, ${withBound([e.var], () => emitExpr(e.body))}`;

    case "let": {
      const letName = escapeName(e.name);
      const val = emitExpr(e.value);
      const body = withBound([e.name], () => emitExpr(e.body));
      if (e.name.startsWith("_cmp") || e.name.startsWith("_nullish") || e.name.startsWith("_truthy")) {
        return `(let ${letName}${e.type ? ` : ${tyToLean(e.type)}` : ""} := ${val}; ${body})`;
      }
      return `let ${letName}${e.type ? ` : ${tyToLean(e.type)}` : ""} := ${val}\n${body}`;
    }
    default: throw new Error(`Unsupported Lean expression: ${(e as Expr).kind}`);
  }
}

/** True if the IR expression emits to a Prop-valued Lean term. `transformExpr`
 *  routes TS comparisons/logicals through `OP_MAP` (`===`→`=`, `&&`→`∧`, `!`→`¬`)
 *  so these top-level ops land in Prop. `in` stays Bool (emits `.contains`),
 *  discriminator checks lower to a Bool `match`, and bare method calls / vars /
 *  field accesses remain at their declared type. */
function isPropValued(e: Expr): boolean {
  switch (e.kind) {
    case "binop":
      if (matchDiscriminator(e)) return false;
      return ["=", "≠", "≥", "≤", ">", "<", "∧", "∨", "↔"].includes(e.op);
    case "unop":
      return e.op === "¬";
    case "implies":
    case "forall":
    case "exists":
      return true;
    default:
      return false;
  }
}

// ── Statement emission ──────────────────────────────────────

function emitStmts(stmts: Stmt[], indent: number): string {
  const pad = "  ".repeat(indent);
  const pureUnit = "_root_.Pure.pure ()";
  if (stmts.length === 0) return `${pad}${pureUnit}`;
  const out: string[] = [];
  const added: string[] = [];
  try {
    for (let i = 0; i < stmts.length; i++) {
      const s = stmts[i];
      const rest = stmts.slice(i + 1);
      // Early-exit `if` followed by statements containing `checkedUnwrap`:
      // nest the continuation in the `else` branch of a dependent `if _hN : ...`
      // so Lean keeps the negated guard in local proof context for `grind`.
      if (s.kind === "if" && s.else.length === 0 && rest.length > 0 && s.then.length > 0 &&
          ["return", "break", "continue"].includes(s.then[s.then.length - 1].kind) &&
          anyExprInStmts(rest, needsDepProof)) {
        const c = emitIfCond(s.cond);
        const condProp = isPropValued(s.cond) ? c : `(${c}) = true`;
        const h = freshDepHyp();
        out.push(`${pad}if ${h} : ${condProp} then\n${emitStmts(s.then, indent + 1)}\n${pad}else\n${emitStmts(rest, indent + 1)}`);
        return out.join("\n");
      }
      out.push(emitStmt(s, indent));
      if (s.kind === "let" || s.kind === "let-bind" || s.kind === "ghostLet" || s.kind === "declare") {
        _boundVars.set(s.name, (_boundVars.get(s.name) ?? 0) + 1);
        added.push(s.name);
      }
    }
    // Lean `do` blocks cannot end with a `let` / `let ←` declaration.
    const last = stmts[stmts.length - 1];
    if (last.kind === "let" || last.kind === "let-bind" || last.kind === "ghostLet") {
      out.push(`${pad}${pureUnit}`);
    }
    return out.join("\n");
  } finally {
    for (const n of added) {
      const c = (_boundVars.get(n) ?? 1) - 1;
      if (c <= 0) _boundVars.delete(n); else _boundVars.set(n, c);
    }
  }
}

function emitStmt(s: Stmt, indent: number): string {
  const pad = "  ".repeat(indent);
  switch (s.kind) {
    case "let": {
      // `mut` lets always carry their type (assignments must re-elaborate at it).
      // Immutable lets are ascribed when the initializer is a `match` (the `??` /
      // Option-unwrap lowerings: Velvet's WP elaboration runs backwards, so an
      // un-ascribed metavariable can be pinned to ℕ before the ℤ arms elaborate),
      // or when the declared type contains `nat` (directly or through a named
      // `nat` alias, so `//@ type n nat` / `type Count = nat` is enforced rather
      // than silently inferred as Int, #429). Other shapes stay bare to keep
      // previously generated artifacts byte-stable.
      const resolveAliasTy = (name: string): Ty | undefined =>
        _typeAliases.get(name) ?? _typeAliases.get(name.includes("<") ? name.slice(0, name.indexOf("<")) : name);
      const ascribe = s.mutable || s.value.kind === "match" || containsNat(s.type, resolveAliasTy);
      const ty = ascribe && s.type.kind !== "unknown" ? ` : ${tyToLean(s.type)}` : "";
      return `${pad}let ${s.mutable ? "mut " : ""}${escapeName(s.name)}${ty} := ${emitExpr(s.value)}`;
    }
    case "declare":
      throw new Error("declare statement not produced on the Lean path");
    case "assign": return `${pad}${escapeName(s.target)} := ${emitExpr(s.value)}`;
    case "ghostLet":
      return `${pad}let mut ${escapeName(s.name)} : ${tyToLean(s.type)} := ${emitExpr(s.value)}`;
    case "ghostAssign": return `${pad}${escapeName(s.target)} := ${emitExpr(s.value)}`;
    case "assert": {
      if (s.assumed) throw new Error("//@ assume: not supported in Lean backend.");
      // WPGen.assert needs a Prop; bare Bool expressions (`k in m` → `.contains`,
      // method calls, vars) lack a matching WPGen instance and silently fall back
      // to WPGen.default, which drops the assertion. Coerce to Prop via `= true`.
      // Top-level Prop constructs (`=`, `<`, `∧`, `¬`, `∀`, `∃`, `→`) already
      // land in Prop — Lean auto-coerces inner Bools there.
      const prevBoolCtx = _boolCtx;
      _boolCtx = false; // assertions are Prop
      const inner = emitExpr(s.expr);
      _boolCtx = prevBoolCtx;
      const wrapped = isPropValued(s.expr) ? inner : `(${inner}) = true`;
      return `${pad}_root_.assertGadget (${wrapped})`;
    }
    case "bind": return `${pad}${escapeName(s.target)} ← ${emitExpr(s.value)}`;
    case "let-bind":
      if (s.value.kind === "doBlock") {
        const ty = s.value.type.kind !== "unknown" ? ` : ${tyToLean(s.value.type)}` : "";
        return `${pad}let ${escapeName(s.name)}${ty} ← (do\n${emitStmts(s.value.body, indent + 1)})`;
      }
      return `${pad}let ${escapeName(s.name)} ← ${emitExpr(s.value)}`;
    case "return": return `${pad}return ${emitExpr(s.value)}`;
    case "break": return `${pad}break`;
    case "continue": return `${pad}continue`;

    case "if": {
      const emitBlock = (stmts: Stmt[], ind: number): string =>
        stmts.length === 0 ? `${"  ".repeat(ind)}_root_.Pure.pure ()` : emitStmts(stmts, ind);
      const hasCU = anyExprInStmts(s.then, needsDepProof) ||
        anyExprInStmts(s.else, needsDepProof);
      const condText = hasCU
        ? (() => {
          const c = emitIfCond(s.cond);
          const condProp = isPropValued(s.cond) ? c : `(${c}) = true`;
          return `${freshDepHyp()} : ${condProp}`;
        })()
        : emitIfCond(s.cond);
      let out = `${pad}if ${condText} then\n${emitBlock(s.then, indent + 1)}`;
      if (s.else.length > 0) {
        if (!hasCU && s.else.length === 1 && s.else[0].kind === "if") {
          const ei = s.else[0];
          out += `\n${pad}else if ${emitExpr(ei.cond)} then\n${emitBlock(ei.then, indent + 1)}`;
          if (ei.else.length > 0) out += `\n${pad}else\n${emitBlock(ei.else, indent + 1)}`;
        } else {
          out += `\n${pad}else\n${emitBlock(s.else, indent + 1)}`;
        }
      }
      return out;
    }

    case "match": {
      const scrut = emitExpr(s.scrutinee);
      // WPGen.if uses the presence proof to justify .get in the selected arm.
      if (s.arms.length === 2) {
        const present = s.arms.find(a => patternCtor(a.pattern) === "some" || patternCtor(a.pattern) === "nullishValue");
        const nullish = present && patternCtor(present.pattern) === "nullishValue";
        const absent = s.arms.find(a => nullish ? a.pattern.kind === "wild" : patternCtor(a.pattern) === "none");
        if (present && absent) {
          if (nullish) _needsNullish = true;
          const rawBound = patternBinders(present.pattern)[0];
          const boundVar = escapeName(rawBound);
          const hName = freshName(`h_${scrut.replace(/[^a-zA-Z0-9_]/g, "_")}`);
          return [
            `${pad}if ${hName} : (${scrut}).${nullish ? "isValue" : "isSome"} = true then`,
            `${pad}  let ${boundVar} := (${scrut}).get ${hName}`,
            withBound([rawBound], () => emitStmts(present.body, indent + 1)),
            `${pad}else`,
            emitStmts(absent.body, indent + 1),
          ].join("\n");
        }
      }
      // General match
      const lines = [`${pad}match ${scrut} with`];
      for (const arm of s.arms) {
        lines.push(`${pad}| ${renderLeanPattern(arm.pattern)} =>`);
        lines.push(withBound(patternBinders(arm.pattern), () => emitStmts(arm.body, indent + 1)));
      }
      return lines.join("\n");
    }

    case "while": {
      // Guard is computational (Bool); invariants / done_with are Prop.
      const lines = [`${pad}while ${emitExpr(s.cond)}`];
      const prevBoolCtx = _boolCtx;
      _boolCtx = false;
      for (const inv of s.invariants) lines.push(`${pad}  invariant invariant_${++_invariantIndex}: (${emitExpr(inv)} : Prop)`);
      if (s.decreasing) lines.push(`${pad}  decreasing ${emitExpr(s.decreasing)}`);
      if (s.doneWith) lines.push(`${pad}  done_with (${emitExpr(s.doneWith)} : Prop)`);
      _boolCtx = prevBoolCtx;
      lines.push(`${pad}do`);
      lines.push(emitStmts(s.body, indent + 1));
      return lines.join("\n");
    }

    case "forin": {
      // Velvet 2 needs an explicit exit assertion when invariants use the cursor.
      // Preserve the range endpoint used by the old rule, including on `break`.
      const stop = freshName(`_rangeStop${_rangeIndex++}`);
      const idx = escapeName(s.idx);
      const natTy = qualIntrinsic("Nat");
      const lines = [`${pad}let ${stop} : ${natTy} := ${emitExpr(s.bound)}`,
        `${pad}for ${idx} in [:${stop}]`];
      return withBound([s.idx], () => {
        const prevBoolCtx = _boolCtx;
        _boolCtx = false;
        const invariants = s.invariants.map(inv => `(${emitExpr(inv)} : Prop)`);
        for (const inv of invariants)
          lines.push(`${pad}  invariant invariant_${++_invariantIndex}: ${inv}`);
        if (invariants.length > 0)
          lines.push(`${pad}  done_with (let ${idx} : ${natTy} := ${stop}; ${invariants.join(" ∧ ")})`);
        _boolCtx = prevBoolCtx;
        lines.push(`${pad}do`);
        lines.push(`${pad}  let ${idx} : ${natTy} := ${idx}`);
        lines.push(emitStmts(s.body, indent + 1));
        return lines.join("\n");
      });
    }
  }
}

// ── Declaration emission ─────────────────────────────────────

/** Collect free function/variable references in a declaration's emitted Lean
 *  subtrees, respecting parameters, local binders, and datatype constructors.
 *  When `stripPure` is true (`namespace Pure`), `Pure.x` always counts as a
 *  dependency on sibling `x` even when shadowed by a local binder (#583). */
function declFreeRefs(d: Decl, stripPure: boolean): Set<string> {
  const refs = new Set<string>();
  const extend = (bound: ReadonlySet<string>, names: Iterable<string>): Set<string> => new Set([...bound, ...names]);
  const addRef = (raw: string, bound: ReadonlySet<string>): void => {
    if (stripPure && raw.startsWith("Pure.")) refs.add(raw.slice(5));
    else if (!bound.has(raw)) refs.add(raw);
  };
  const visitExpr = (e: Expr, bound: ReadonlySet<string>): void => {
    switch (e.kind) {
      case "var": if (e.name !== "undefined") addRef(e.name, bound); return;
      case "app": if (!e.ctorOf && !e.intrinsic) addRef(e.fn, bound); e.args.forEach(a => visitExpr(a, bound)); return;
      case "forall": case "exists": visitExpr(e.body, extend(bound, [e.var])); return;
      case "let": visitExpr(e.value, bound); visitExpr(e.body, extend(bound, [e.name])); return;
      case "lambda": visitStmts(e.body, extend(bound, e.params.map(p => p.name))); return;
      case "doBlock": visitStmts(e.body, new Set(bound)); return;
      case "match":
        visitExpr(e.scrutinee, bound);
        for (const a of e.arms) visitExpr(a.body, extend(bound, patternBinders(a.pattern)));
        return;
      default:
        forEachExprChild(e, c => visitExpr(c, bound), s => visitStmts([s], new Set(bound)));
    }
  };
  const visitStmts = (stmts: Stmt[], bound: Set<string>): void => {
    for (const s of stmts) {
      switch (s.kind) {
        case "let": case "let-bind": case "ghostLet": visitExpr(s.value, bound); bound.add(s.name); break;
        case "declare": bound.add(s.name); break;
        case "forin": {
          visitExpr(s.bound, bound);
          const next = extend(bound, [s.idx]);
          s.invariants.forEach(inv => visitExpr(inv, next));
          visitStmts(s.body, next);
          break;
        }
        case "match":
          visitExpr(s.scrutinee, bound);
          for (const a of s.arms) visitStmts(a.body, extend(bound, patternBinders(a.pattern)));
          break;
        case "if":
          visitExpr(s.cond, bound);
          visitStmts(s.then, new Set(bound));
          visitStmts(s.else, new Set(bound));
          break;
        case "while":
          forEachStmtChild(s, e => visitExpr(e, bound));
          visitStmts(s.body, new Set(bound));
          break;
        default:
          forEachStmtChild(s, e => visitExpr(e, bound));
      }
    }
  };
  if (d.kind === "def") {
    const bound = new Set(d.params.map(p => p.name));
    visitExpr(d.body, bound);
    if (d.decreases) visitExpr(d.decreases, bound);
  } else if (d.kind === "extern") {
    const bound = new Set(d.params.map(p => p.name));
    d.requires.forEach(r => visitExpr(r, bound));
    d.ensures.forEach(e => visitExpr(e, bound));
  } else if (d.kind === "method") {
    const bound = new Set(d.params.map(p => p.name));
    d.requires.forEach(r => visitExpr(r, bound));
    d.ensures.forEach(e => visitExpr(e, bound));
    visitStmts(d.body, new Set(bound));
  } else if (d.kind === "const") {
    visitExpr(d.value, new Set());
  }
  return refs;
}

/** Lean requires definition-before-use: order sibling decls so one that
 *  references another is emitted after it. Cycles and duplicate names are left
 *  in place so Lean can report them. */
function orderDeclsByDeps(decls: Decl[], refsOf: (d: Decl) => Iterable<string>): Decl[] {
  const byName = new Map(decls.map(d => [d.name, d]));
  if (byName.size !== decls.length) return decls;
  const deps = new Map<string, string[]>();
  for (const d of decls) {
    deps.set(d.name, [...refsOf(d)].filter(r => r !== d.name && byName.has(r)));
  }
  const sorted: Decl[] = [];
  const done = new Set<string>();
  const onStack = new Set<string>();
  const visit = (name: string) => {
    if (done.has(name) || onStack.has(name)) return;
    onStack.add(name);
    for (const dep of deps.get(name) ?? []) visit(dep);
    onStack.delete(name);
    done.add(name);
    const def = byName.get(name);
    if (def) sorted.push(def);
  };
  for (const d of decls) visit(d.name);
  return sorted;
}

function emitDecl(d: Decl): string {
  switch (d.kind) {
    case "inductive": {
      const indName = escapeName(d.name);
      const lines = [`inductive ${indName} where`];
      for (const c of d.constructors) {
        if (c.fields.length === 0) {
          lines.push(`  | ${leanCtorName(c.name)} : ${indName}`);
        } else {
          const params = c.fields.map(f => `(${escapeName(f.name)} : ${tyToLean(f.type)})`).join(" ");
          lines.push(`  | ${leanCtorName(c.name)} ${params} : ${indName}`);
        }
      }
      return lines.join("\n") + emitDeriving(d.name, d.deriving);
    }

    case "structure": {
      const lines = [`structure ${escapeName(d.name)} where`];
      for (const f of d.fields) lines.push(`  ${escapeName(f.name)} : ${tyToLean(f.type)}`);
      return lines.join("\n") + emitDeriving(d.name, d.deriving);
    }

    case "type-alias": {
      return `abbrev ${escapeName(d.name)} := ${tyToLean(d.target)}`;
    }

    case "opaque-type": {
      // Abstract type — no definition. Never constructed or destructured.
      return `opaque ${escapeName(d.name)} : Type`;
    }

    case "def": {
      const params = d.params.map(p => `(${escapeName(p.name)} : ${tyToLean(p.type)})`).join(" ");
      // A Bool-returning pure function is a computation, not a proposition, so its
      // connectives *may* need the Bool operators (&&/||/!) — but only when a
      // connective has a non-coercible operand (e.g. an inlined union discriminator).
      // A predicate built from decidable atoms (`x ≥ 0 ∧ x < n`) coerces to Bool as
      // a whole and stays in the more proof-friendly Prop form. Other return types
      // only have connectives inside (Decidable) conditions, where Prop is fine.
      return withBound(d.params.map(p => p.name), () => {
        const prevBoolCtx = _boolCtx;
        _boolCtx = d.returnType.kind === "bool" && needsBoolConnectives(d.body);
        const body = emitPureExpr(d.body, 1);
        _boolCtx = prevBoolCtx;
        let out = `def ${escapeName(d.name)} ${params} : ${tyToLean(d.returnType)} :=\n${body}`;
        // A `//@ decreases` on a pure function marks it recursive and names its
        // termination measure — emit it as Lean's `termination_by`. This is
        // required when the recursion is on `arr.slice(...)` (→ `Array.extract`,
        // which Lean cannot see as a structural subterm); for a bare-Nat counter
        // Lean could infer structural recursion on its own, but honoring the
        // clause uniformly is simpler and harmless. Lean's default `decreasing_by`
        // discharges the goal in both cases (it knows `Array.size_extract`), so no
        // explicit tactic is needed.
        if (d.decreases) out += `\ntermination_by ${emitExpr(d.decreases)}`;
        return out;
      });
    }

    case "def-by-method":
      throw new Error("function by method is not supported for Lean backend");

    case "method": {
      const params = d.params.map(p => `(${escapeName(p.name)} : ${tyToLean(p.type)})`).join(" ");
      // Spec clauses are Prop; the `do` body is computational (Bool).
      const prevBoolCtx = _boolCtx;
      _boolCtx = false;
      // Prime the return binder only on a collision within *this method's own*
      // signature/body — `res` is a common identifier module-wide (record
      // fields, unrelated params), so a module-wide check would prime spuriously.
      _resultName = freshNameWhere("res", n =>
        d.params.some(p => escapeName(p.name) === n) ||
        usesNameInDecl(d.requires, d.ensures, d.body, n));
      _invariantIndex = 0;
      _rangeIndex = 0;
      const lines = [`method ${escapeName(d.name)} ${params} returns (${_resultName} : ${tyToLean(d.returnType)})`];
      withBound(d.params.map(p => p.name), () => {
        d.requires.forEach((r, i) => lines.push(`  requires require_${i + 1}: (${emitExpr(r)} : Prop)`));
        d.ensures.forEach((e, i) => lines.push(`  ensures ensures_${i + 1}: (${emitExpr(e)} : Prop)`));
        lines.push("  do");
        _pendingTopDecls.delete(d.name);
        _boolCtx = true;
        lines.push(emitStmts(d.body, 2));
        _boolCtx = prevBoolCtx;
      });
      return lines.join("\n");
    }

    case "namespace": {
      const nsName = escapeName(d.name);
      const lines = [`namespace ${nsName}`];
      const prevInPure = _inPureNs;
      const prevPendingPure = _pendingPureDecls;
      _inPureNs = d.name === "Pure";
      const ordered = orderDeclsByDeps(d.decls, x => declFreeRefs(x, d.name === "Pure"));
      _pendingPureDecls = new Set(ordered.map(x => x.name));
      try {
        for (const inner of ordered) {
          _pendingPureDecls.delete(inner.name);
          lines.push("", emitDecl(inner));
        }
      } finally {
        _inPureNs = prevInPure;
        _pendingPureDecls = prevPendingPure;
      }
      lines.push("", `end ${nsName}`);
      return lines.join("\n");
    }

    case "class":
      throw new Error(`Lean class support not yet implemented: ${d.name}`);

    case "const":
      return `def ${escapeName(d.name)} : ${tyToLean(d.type)} := ${emitExpr(d.value)}`;

    case "extern": {
      const sig = emitExternOpaque(d);
      const axiom = emitExternAxiom(d);
      return axiom ? `${sig}\n${axiom}` : sig;
    }
  }
}

type LeanExternDecl = Extract<Decl, { kind: "extern" }>;

function externTypeParams(d: LeanExternDecl): string {
  return d.typeParams.length > 0 ? ` {${d.typeParams.map(escapeName).join(" ")} : Type}` : "";
}

function emitExternOpaque(d: LeanExternDecl): string {
  if (d.impure) {
    throw new Error(
      "impure extern is not supported in the Lean backend; add //@ pure to this extern or use extern-default: pure",
    );
  }
  // Mirror Dafny's `function {:axiom}`: an uninterpreted total function.
  // In Lean that is an `opaque` declaration (sound — it commits to no body,
  // only to the type being inhabited).
  const tp = externTypeParams(d);
  const params = d.params.map(p => `(${escapeName(p.name)} : ${tyToLean(p.type)})`).join(" ");
  return `opaque ${escapeName(d.name)}${tp}${params ? ` ${params}` : ""} : ${tyToLean(d.returnType)}`;
}

function hasTopLevelForall(e: Expr): boolean {
  return e.kind === "forall" || (e.kind === "implies" && hasTopLevelForall(e.conclusion));
}

function emitExternAxiom(d: LeanExternDecl, bindTypeParams = false): string | null {
  if (d.ensures.length === 0) return null;
  const params = d.params.map(p => `(${escapeName(p.name)} : ${tyToLean(p.type)})`).join(" ");
  return withBound(d.params.map(p => p.name), () => {
    // Any `requires`/`ensures` the source carried become a characterizing `axiom`;
    // `\result` was already replaced by the call expression in the transform, so
    // ensures reference `name args`.
    // Spec axiom: ∀ params, req1 → … → (ens1 ∧ … ∧ ensN). Tagged `@[grind]` so
    // the proof automation can use it, matching the ghost-function convention.
    // Parenthesize each clause: an unwrapped `∀ k, P` would otherwise swallow
    // the following ` ∧ …` conjuncts into its body. When any later premise or
    // conclusion contains `checkedUnwrap`, bind earlier premises dependently via
    // `∀ (_hN : p), ...` so Lean puts them in local proof context for `grind`.
    const hasMatch =
      d.requires.some(e => anyExpr(e, x => x.kind === "match")) ||
      d.ensures.some(e => anyExpr(e, x => x.kind === "match"));
    const conclHasCU = d.ensures.some(e => anyExpr(e, needsDepProof));
    let axBody = d.ensures.map(e => `(${emitExpr(e)})`).join(" ∧ ");
    // When `hasMatch` uses an explicit `grind_pattern => d.name params`, a single
    // top-level `∀` would become an uninstantiated theorem parameter of the axiom.
    // Wrapping in `_root_.id` keeps the `∀` out of the pattern telescope while
    // staying definitionally equal to the original type for direct application.
    if (hasMatch && d.ensures.length === 1 && hasTopLevelForall(d.ensures[0])) {
      axBody = `_root_.id ${axBody}`;
    }
    for (let i = d.requires.length - 1; i >= 0; i--) {
      const req = d.requires[i];
      const tailHasCU = conclHasCU || d.requires.slice(i + 1).some(r => anyExpr(r, needsDepProof));
      if (tailHasCU) {
        const pStr = emitExpr(req);
        const pProp = isPropValued(req) ? pStr : `(${pStr}) = true`;
        const h = freshDepHyp();
        axBody = `∀ (${h} : ${pProp}), ${axBody}`;
      } else {
        axBody = `(${emitExpr(req)}) → ${axBody}`;
      }
    }
    // A preceding declaration (e.g. `opaque T`, `def T`, `structure T`) can
    // shadow an auto-implicit type parameter; bind type parameters explicitly
    // when deferring, colliding, or referenced in an explicit `grind_pattern`.
    const tp = bindTypeParams || hasMatch ? externTypeParams(d) : "";
    const axName = escapeName(`${d.name}_spec`);
    if (hasMatch) {
      const fnHead = d.typeParams.length > 0 ? `@${escapeName(d.name)}` : escapeName(d.name);
      const patArgs = [
        ...d.typeParams.map(escapeName),
        ...d.params.map(p => escapeName(p.name)),
      ];
      const pat = patArgs.length > 0 ? `${fnHead} ${patArgs.join(" ")}` : fnHead;
      return `axiom ${axName}${tp}${params ? ` ${params}` : ""} : ${axBody}\ngrind_pattern ${axName} => ${pat}`;
    }
    return `@[grind] axiom ${axName}${tp}${params ? ` ${params}` : ""} : ${axBody}`;
  });
}

/** Emit a pure expression with indented if/match blocks. */
function emitPureExpr(e: Expr, indent: number): string {
  const pad = "  ".repeat(indent);
  switch (e.kind) {
    case "if": {
      const hasCU = anyExpr(e.then, needsDepProof) || anyExpr(e.else, needsDepProof);
      if (hasCU) {
        const c = emitIfCond(e.cond);
        const condProp = isPropValued(e.cond) ? c : `(${c}) = true`;
        const h = freshDepHyp();
        return `${pad}if ${h} : ${condProp} then\n${emitPureExpr(e.then, indent + 1)}\n${pad}else\n${emitPureExpr(e.else, indent + 1)}`;
      }
      return `${pad}if ${emitIfCond(e.cond)} then\n${emitPureExpr(e.then, indent + 1)}\n${pad}else\n${emitPureExpr(e.else, indent + 1)}`;
    }
    case "match": {
      const lines = [`${pad}match ${emitExpr(e.scrutinee)} with`];
      for (const arm of e.arms) {
        lines.push(`${pad}| ${renderLeanPattern(arm.pattern)} =>`);
        lines.push(withBound(patternBinders(arm.pattern), () => emitPureExpr(arm.body, indent + 1)));
      }
      return lines.join("\n");
    }
    case "let": {
      const val = emitExpr(e.value);
      const body = withBound([e.name], () => emitPureExpr(e.body, indent));
      return `${pad}let ${escapeName(e.name)}${e.type ? ` : ${tyToLean(e.type)}` : ""} := ${val}\n${body}`;
    }
    default:
      return `${pad}${emitExpr(e)}`;
  }
}

// ── File emission ────────────────────────────────────────────

/** Reset per-module emitter state. Call once per module before the types file
 *  (not between types and def — the def file reads the types file's registries). */
export function resetLeanModule(): void {
  _resultName = "res";
  _invariantIndex = 0;
  _rangeIndex = 0;
  _unionDecls.clear();
  _opaqueNames.clear();
  _opaqueNames.add("Unknown");
  _typeRefs.clear();
  _typeAliases.clear();
  _taintedTypes.clear();
  _topDecls.clear();
  _fileBinders = new Set();
  _fileNamespace = null;
  _boundVars.clear();
  _pendingTopDecls = new Set();
  _pendingPureDecls = new Set();
  _inPureNs = false;
  _needsJSString = false;
  _needsNullish = false;
  _needsUnknown = false;
  _unknownEmitted = false;
  _depIfCounter = 0;
  _boolCtx = false;
}

const isTypeDecl = (d: Decl): boolean =>
  d.kind === "inductive" || d.kind === "structure" || d.kind === "type-alias" || d.kind === "opaque-type";

const refsPure = (e: Expr): boolean =>
  anyExpr(e, x =>
    (x.kind === "app" && !x.ctorOf && x.fn.startsWith("Pure.")) ||
    (x.kind === "var" && x.name.startsWith("Pure.")),
  );

function externSpecRefsPure(d: LeanExternDecl): boolean {
  return d.requires.some(refsPure) || d.ensures.some(refsPure);
}

export function emitLeanFile(file: Module): string {
  _needsJSString = false;
  _needsNullish = false;
  _needsUnknown = false;
  _depIfCounter = 0;
  _fileNamespace = file.namespace ?? null;
  _boundVars.clear();
  _inPureNs = false;
  _pendingPureDecls = new Set();
  for (const d of file.decls) {
    if (d.kind !== "namespace") _topDecls.add(d.name);
  }
  _fileBinders = collectBinders(file.decls);
  registerInductives(file.decls);
  // Emit declarations first so _needsJSString / _needsNullish / _needsUnknown are set
  const nonTypeDecls = file.decls.filter(d => !isTypeDecl(d));
  const pureNsIdx = nonTypeDecls.findIndex(d => d.kind === "namespace" && d.name === "Pure");
  // Deferred externs emit only their `opaque` signature before `namespace Pure`
  // and emit their `_spec` axiom after `end Pure`, so their spec references
  // must not constrain pre-Pure opaque ordering.
  const deferredExternSet = new Set(
    pureNsIdx >= 0
      ? nonTypeDecls.slice(0, pureNsIdx).filter((d): d is LeanExternDecl => d.kind === "extern" && externSpecRefsPure(d))
      : [],
  );
  const orderedExterns = orderDeclsByDeps(
    nonTypeDecls.filter(d => d.kind === "extern"),
    d => deferredExternSet.has(d as LeanExternDecl) ? [] : declFreeRefs(d, false),
  );
  const orderedConsts = orderDeclsByDeps(
    nonTypeDecls.filter(d => d.kind === "const"),
    d => declFreeRefs(d, false),
  );
  const orderedMethods = orderDeclsByDeps(
    nonTypeDecls.filter(d => d.kind === "method"),
    d => declFreeRefs(d, false),
  );
  let externIdx = 0;
  let constIdx = 0;
  let methodIdx = 0;
  const orderedNonTypeDecls = nonTypeDecls.map(d =>
    d.kind === "extern" ? orderedExterns[externIdx++]
      : d.kind === "const" ? orderedConsts[constIdx++]
        : d.kind === "method" ? orderedMethods[methodIdx++]
          : d,
  );
  const typeDecls = orderDeclsByDeps(file.decls.filter(isTypeDecl), d => _typeRefs.get(d.name) ?? []);
  const emittedDecls = new Set<string>();
  _pendingTopDecls = new Set(orderedNonTypeDecls.filter(d => d.kind !== "namespace").map(d => d.name));
  const declLines: string[] = [];
  for (const decl of typeDecls) {
    emittedDecls.add(decl.name);
    declLines.push("", emitDecl(decl));
  }
  // Externs whose spec references `Pure.*` emit only their `opaque` signature
  // before `namespace Pure` and defer their `_spec` axiom until after `end Pure`,
  // accommodating bidirectional pure↔extern dependencies with zero churn for
  // modules whose extern axioms do not reference `Pure.*` (#572).
  const deferredExterns: LeanExternDecl[] = [];
  for (let i = 0; i < orderedNonTypeDecls.length; i++) {
    const decl = orderedNonTypeDecls[i];
    if (decl.kind === "extern") {
      emittedDecls.add(decl.name);
      if (i < pureNsIdx && externSpecRefsPure(decl)) {
        declLines.push("", emitExternOpaque(decl));
        _pendingTopDecls.delete(decl.name);
        deferredExterns.push(decl);
      } else {
        const sig = emitExternOpaque(decl);
        _pendingTopDecls.delete(decl.name);
        const axiom = emitExternAxiom(decl, decl.typeParams.some(t => emittedDecls.has(t)));
        declLines.push("", axiom ? `${sig}\n${axiom}` : sig);
      }
    } else {
      emittedDecls.add(decl.name);
      declLines.push("", emitDecl(decl));
      _pendingTopDecls.delete(decl.name);
    }
    if (i === pureNsIdx) {
      for (const ext of deferredExterns) {
        const axiom = emitExternAxiom(ext, true);
        if (axiom) declLines.push("", axiom);
      }
    }
  }
  // The `unknown` carrier must precede every use (Lean is definition-before-use).
  if (_needsUnknown && !_unknownEmitted) {
    declLines.unshift("", "/-- Opaque carrier for `unknown`-typed values (mirrors Dafny's `type Unknown(==, 0)`). -/", "opaque Unknown : Type");
    _unknownEmitted = true;
  }
  const lines: string[] = [];
  if (file.comment) {
    lines.push("/-");
    lines.push(file.comment);
    lines.push("-/");
  }
  for (const imp of file.imports) lines.push(`import ${imp}`);
  if (_needsJSString && !file.imports.includes("LemmaScript.JSString"))
    lines.push("import LemmaScript.JSString");
  if (_needsNullish && !file.imports.includes("LemmaScript.Nullish"))
    lines.push("import LemmaScript.Nullish");
  if (file.options.length > 0) lines.push("");
  for (const opt of file.options) lines.push(`set_option ${opt.key} ${opt.value}`);
  if (file.namespace) {
    const ns = `LS.${leanNsSegment(file.namespace)}`;
    lines.push("", `namespace ${ns}`, ...declLines, "", `end ${ns}`);
  } else {
    lines.push(...declLines);
  }
  return lines.join("\n") + "\n";
}
