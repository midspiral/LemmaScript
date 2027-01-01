/**
 * IR — the intermediate representation between transform and emit.
 *
 * The transform phase produces these types.
 * The emit phase pretty-prints them to backend syntax (Lean or Dafny).
 */

import type { Ty } from "./typedir.js";

// ── Expressions ──────────────────────────────────────────────

export type Expr =
  | { kind: "var"; name: string }
  | { kind: "num"; value: number }
  | { kind: "bigint"; value: string }   // exact integer literal, canonical decimal — emitted verbatim
  | { kind: "bool"; value: boolean }
  | { kind: "str"; value: string }
  | { kind: "constructor"; name: string; type?: string; args: Expr[] }   // .idle / .some x — name is lowercase; emitters capitalize per backend
  | { kind: "binop"; op: string; left: Expr; right: Expr }
  | { kind: "unop"; op: string; expr: Expr }
  | { kind: "app"; fn: string; args: Expr[]; ctorOf?: string; intrinsic?: true }  // f a b; ctorOf set ⇒ fn is a datatype constructor of that (base) type. Dafny takes the bare name `fn(args)`; Lean must qualify it as `ctorOf.fn args`. intrinsic set ⇒ compiler-generated intrinsic app (not a source call).
  | { kind: "field"; obj: Expr; field: string; fromUnion?: string; ctor?: string; intrinsic?: true }   // x.res, arr.size; fromUnion set ⇒ `field` is a destructor of that (base) discriminated-union type. Dafny reads `x.field` directly; Lean must `match` since multi-ctor inductives have no field projections. ctor pins the owning constructor when several variants share the field name. intrinsic set ⇒ compiler-generated collection/string/discriminator property (`|obj|`, `.Keys`, `.size`, `.isSome`), never a user field projection.
  | { kind: "toNat"; expr: Expr }                               // expr.toNat
  | { kind: "toInt"; expr: Expr }                               // nat → int coercion
  | { kind: "toReal"; expr: Expr }                             // int/nat → real coercion
  | { kind: "checkedUnwrap"; expr: Expr }                      // checked Option unwrap (.value / Option.get)
  | { kind: "checkedToNat"; expr: Expr }                       // checked Int → Nat narrowing (requires 0 ≤ expr)
  | { kind: "index"; arr: Expr; idx: Expr }                // arr[idx]!
  | { kind: "stringIndex"; str: Expr; idx: Expr }          // one-element string at idx (in bounds)
  | { kind: "tupleLiteral"; elems: Expr[] }                // (a, b) — heterogeneous tuple literal
  | { kind: "tupleProj"; obj: Expr; index: number; arity: number }  // projection at a 0-based position; arity is needed only by Lean, whose right-nested Prod makes the last slot asymmetric (Dafny just uses `t.index`)
  | { kind: "record"; spread: Expr | null; fields: RecordField[]; ctor?: string; ctorOf?: string }  // ctorOf: the union whose variant `ctor` is, when a datatype update needs renamed destructors
  | { kind: "arrayLiteral"; elems: Expr[] }
  | { kind: "arrayRange"; length: Expr }  // sequence of integer positions [0, length)
  | { kind: "seqDistinct"; expr: Expr }   // insertion-order deduplication ([...new Set(arr)])
  | { kind: "emptyMap" }
  | { kind: "emptySet" }
  | { kind: "mapLiteral"; entries: MapEntry[] }
  | { kind: "methodCall"; obj: Expr; objTy: Ty; method: string; args: Expr[]; monadic: boolean; fnField?: true }
  | { kind: "lambda"; params: Param[]; body: Stmt[]; typedParams?: boolean }
  | { kind: "if"; cond: Expr; then: Expr; else: Expr }
  | { kind: "match"; scrutinee: Expr; arms: MatchArm[] }
  | { kind: "forall"; var: string; type: Ty; body: Expr }
  | { kind: "exists"; var: string; type: Ty; body: Expr }
  | { kind: "implies"; premises: Expr[]; conclusion: Expr }
  | { kind: "let"; name: string; type?: Ty; value: Expr; body: Expr }
  | { kind: "havoc"; type: Ty }
  | { kind: "default"; type: Ty }                              // default value of T (Lean: `(default : T)` via Inhabited). Only produced by the return-in-loop→break rewrite, which is Lean-gated since Dafny keeps native in-loop returns; hence no Dafny producer today.
  | { kind: "doBlock"; type: Ty; body: Stmt[] }                          // Lean `(do ...)` expression block returning a value without requiring `Inhabited`

/** A match-arm pattern. Backend-neutral: `.some x`, `.syn seq`, `.none` are held
 *  structurally and rendered to each backend's constructor syntax by its emitter
 *  (`Some(x)` / `syn(seq)` in Dafny, `.some x` / `.syn seq` in Lean). String
 *  literals are stored decoded and quoted/escaped by the backend emitter. */
export type MatchPattern =
  | { kind: "wild" }                                    // "_"
  | { kind: "ctor"; ctor: string; binders: string[] }   // ".some x" ⇒ {ctor:"some", binders:["x"]}; ".none" ⇒ binders:[]
  | { kind: "literal"; value: string };                 // `"small"` ⇒ {value:"small"}

export const pWild = (): MatchPattern => ({ kind: "wild" });
export const pCtor = (c: string, ...binders: string[]): MatchPattern => ({ kind: "ctor", ctor: c, binders });
export const pLiteral = (value: string): MatchPattern => ({ kind: "literal", value });

// Named payload records for the shapes repeated across IR nodes. Purely
// structural — identical to the object-literal types they replace, so
// construction sites are unaffected.
export interface Param { name: string; type: Ty }
export interface RecordField { name: string; value: Expr }
export interface MapEntry { key: Expr; value: Expr }
export interface CtorInfo { name: string; fields: Param[] }
export interface EmitOption { key: string; value: string }

/** Binder identifiers a pattern introduces (`[]` for wildcard / nullary ctor). */
export function patternBinders(p: MatchPattern): string[] {
  return p.kind === "ctor" ? p.binders : [];
}
export function patternCtor(p: MatchPattern): string | null {
  return p.kind === "ctor" ? p.ctor : null;
}
/** Does the pattern bind `name`? */
export function patternBinds(p: MatchPattern, name: string): boolean {
  return patternBinders(p).includes(name);
}

export interface MatchArm {
  pattern: MatchPattern;
  body: Expr;
}

// ── Statements ──────────────────────────────────────────────

export type Stmt =
  | { kind: "let"; name: string; type: Ty; mutable: boolean; value: Expr }
  | { kind: "declare"; name: string; type: Ty }           // Dafny-only uninitialized local (definite assignment checked by Dafny)
  | { kind: "assign"; target: string; value: Expr }
  | { kind: "bind"; target: string; value: Expr }         // x ← f a b (mutation)
  | { kind: "let-bind"; name: string; value: Expr }       // let x ← f a b (new binding)
  | { kind: "return"; value: Expr }
  | { kind: "break" }
  | { kind: "continue" }
  | { kind: "if"; cond: Expr; then: Stmt[]; else: Stmt[] }
  | { kind: "match"; scrutinee: Expr; arms: StmtMatchArm[]; unionType?: string }
  | { kind: "while"; cond: Expr; invariants: Expr[]; decreasing: Expr | null;
      doneWith: Expr | null; body: Stmt[] }
  | { kind: "forin"; idx: string; bound: Expr; invariants: Expr[]; body: Stmt[] }
  | { kind: "ghostLet"; name: string; type: Ty; value: Expr }
  | { kind: "ghostAssign"; target: string; value: Expr }
  | { kind: "assert"; expr: Expr; assumed?: boolean }

export interface StmtMatchArm {
  pattern: MatchPattern;
  body: Stmt[];
}

// ── Top-level declarations ───────────────────────────────────

export interface Inductive {
  kind: "inductive";
  name: string;
  typeParams?: string[];
  constructors: CtorInfo[];
  deriving: string[];
}

export interface Structure {
  kind: "structure";
  name: string;
  typeParams?: string[];
  fields: Param[];
  deriving: string[];
}

export interface FnDef {
  kind: "def";
  name: string;
  typeParams: string[];
  params: Param[];
  returnType: Ty;
  requires: Expr[];  // used by Dafny backend; Lean backend ignores
  ensures: Expr[];   // used by Dafny backend (inline or companion lemma)
  pureEnsures?: "inline" | "lemma";  // explicit per-function override for Dafny ensures placement
  decreases: Expr | null;
  body: Expr;
}

export interface FnDefByMethod {
  kind: "def-by-method";
  name: string;
  typeParams: string[];
  params: Param[];
  returnType: Ty;
  requires: Expr[];
  ensures: Expr[];
  pureEnsures?: "inline" | "lemma";  // explicit per-function override for Dafny ensures placement
  decreases: Expr | null;
  methodBody: Stmt[];
}

export interface FnMethod {
  kind: "method";
  name: string;
  typeParams: string[];
  params: Param[];
  returnType: Ty;
  requires: Expr[];
  ensures: Expr[];
  decreases: Expr | null;
  body: Stmt[];
}

export interface Namespace {
  kind: "namespace";
  name: string;
  decls: Decl[];
}

export interface ClassDecl {
  kind: "class";
  name: string;
  fields: Param[];
  methods: FnMethod[];
}

export interface ConstDecl {
  kind: "const";
  name: string;
  type: Ty;
  value: Expr;
}

export interface TypeAlias {
  kind: "type-alias";
  name: string;
  target: Ty;
}

/** Opaque abstract type: `type Name(==)` in Dafny. Synthesized for a union LS
 *  can't model as a tagged union (no runtime test maps to a tag). It has no
 *  constructor and no tag predicate, so a value of it can only be passed
 *  through — any attempt to build or type-test it fails to lower. That is the
 *  only sound use of an un-discriminable union, so the opacity is its own guard. */
export interface OpaqueType {
  kind: "opaque-type";
  name: string;
}

/** Externally-declared operation. Pure externs are uninterpreted Dafny
 *  functions; impure externs are body-less methods whose result is an
 *  independent arbitrary value at each call. Any source `requires`/`ensures`
 *  travel with the declaration. */
export interface ExternDecl {
  kind: "extern";
  name: string;                                 // flat name (dots → underscores)
  typeParams: string[];                         // generic type parameters (e.g. ["S", "A"])
  params: Param[];
  returnType: Ty;
  requires: Expr[];
  ensures: Expr[];
  impure: boolean;
}

export type Decl = Inductive | Structure | FnDef | FnDefByMethod | FnMethod | Namespace | ClassDecl | ConstDecl | TypeAlias | OpaqueType | ExternDecl;

export interface Module {
  comment: string;
  imports: string[];
  options: EmitOption[];
  decls: Decl[];
}

// ── Literal queries ──────────────────────────────────────────

/** Expand JavaScript's shortest decimal spelling without exponent syntax. */
export function decimalNumberLiteral(value: number): string {
  if (!Number.isFinite(value)) throw new Error(`Cannot emit non-finite numeric literal: ${value}`);
  const text = String(value);
  const [mantissa, exponent] = text.split("e");
  if (exponent === undefined) return text;
  const negative = mantissa.startsWith("-");
  const [whole, fraction = ""] = (negative ? mantissa.slice(1) : mantissa).split(".");
  const digits = whole + fraction;
  const point = whole.length + Number(exponent);
  const expanded = point <= 0
    ? `0.${"0".repeat(-point)}${digits}`
    : point >= digits.length
      ? digits + "0".repeat(point - digits.length)
      : `${digits.slice(0, point)}.${digits.slice(point)}`;
  return negative ? `-${expanded}` : expanded;
}

/** The exact value of an integer-literal operand (possibly negated), or null
 *  when `e` isn't one. Answers in compiler-side `bigint` so a backend folding a
 *  literal into arithmetic stays exact: JS bitwise operators truncate to 32 bits
 *  and `Math.pow(2, n)` is a double, both of which lie past 2^53. A `num`
 *  outside the safe-integer range has already lost precision, so it is not a
 *  usable answer — hence null. */
export function exactIntegerLiteral(e: Expr): bigint | null {
  if (e.kind === "bigint") return BigInt(e.value);
  if (e.kind === "num") return Number.isSafeInteger(e.value) ? BigInt(e.value) : null;
  // Transform folds `-<num>` into a negative `num`, but leaves a negated
  // `bigint` structural (folding it would coerce the payload through Number).
  if (e.kind === "unop" && e.op === "-") {
    const inner = exactIntegerLiteral(e.expr);
    return inner === null ? null : -inner;
  }
  return null;
}

// ── Traversal ────────────────────────────────────────────────
//
// Canonical one-level child combinators (`forEach*Child` / `map*Children`) plus
// recursive queries and rewrites built on top of them. Every pass delegates its
// structural descent here so adding an IR variant updates one place instead of
// a dozen hand-rolled switches.

/** Visit every direct `Expr` child of `e` (and `Stmt` body children of `lambda`
 *  when `onStmt` is provided). */
export function forEachExprChild(
  e: Expr,
  onExpr: (c: Expr) => void,
  onStmt?: (s: Stmt) => void,
): void {
  switch (e.kind) {
    case "var": case "num": case "bigint": case "bool": case "str":
    case "emptyMap": case "emptySet": case "havoc": case "default": return;
    case "constructor": e.args.forEach(onExpr); return;
    case "binop": onExpr(e.left); onExpr(e.right); return;
    case "unop": case "toNat": case "toInt": case "toReal":
    case "checkedUnwrap": case "checkedToNat": case "seqDistinct":
      onExpr(e.expr); return;
    case "app": e.args.forEach(onExpr); return;
    case "field": case "tupleProj": onExpr(e.obj); return;
    case "index": onExpr(e.arr); onExpr(e.idx); return;
    case "stringIndex": onExpr(e.str); onExpr(e.idx); return;
    case "tupleLiteral": case "arrayLiteral": e.elems.forEach(onExpr); return;
    case "implies": e.premises.forEach(onExpr); onExpr(e.conclusion); return;
    case "record": if (e.spread) onExpr(e.spread); e.fields.forEach(f => onExpr(f.value)); return;
    case "arrayRange": onExpr(e.length); return;
    case "mapLiteral": e.entries.forEach(en => { onExpr(en.key); onExpr(en.value); }); return;
    case "methodCall": onExpr(e.obj); e.args.forEach(onExpr); return;
    case "lambda": case "doBlock": if (onStmt) e.body.forEach(onStmt); return;
    case "if": onExpr(e.cond); onExpr(e.then); onExpr(e.else); return;
    case "match": onExpr(e.scrutinee); e.arms.forEach(a => onExpr(a.body)); return;
    case "forall": case "exists": onExpr(e.body); return;
    case "let": onExpr(e.value); onExpr(e.body); return;
    default: { const _: never = e; void _; }
  }
}

/** Visit every direct `Expr` and `Stmt` child of `s`. */
export function forEachStmtChild(
  s: Stmt,
  onExpr?: (e: Expr) => void,
  onStmt?: (c: Stmt) => void,
  includeSpecs = true,
): void {
  const ex = onExpr ?? (() => {});
  const st = onStmt ?? (() => {});
  switch (s.kind) {
    case "let": case "assign": case "bind": case "let-bind": case "return":
    case "ghostLet": case "ghostAssign": ex(s.value); return;
    case "assert": ex(s.expr); return;
    case "break": case "continue": case "declare": return;
    case "if": ex(s.cond); s.then.forEach(st); s.else.forEach(st); return;
    case "match": ex(s.scrutinee); s.arms.forEach(a => a.body.forEach(st)); return;
    case "while":
      ex(s.cond);
      if (includeSpecs) {
        s.invariants.forEach(ex);
        if (s.decreasing) ex(s.decreasing);
        if (s.doneWith) ex(s.doneWith);
      }
      s.body.forEach(st);
      return;
    case "forin":
      ex(s.bound);
      if (includeSpecs) s.invariants.forEach(ex);
      s.body.forEach(st);
      return;
    default: { const _: never = s; void _; }
  }
}

/** Rebuild `e` by mapping every direct `Expr` child with `onExpr` (and
 *  `lambda` bodies with `onStmts` when provided). */
export function mapExprChildren(
  e: Expr,
  onExpr: (c: Expr) => Expr,
  onStmts?: (ss: Stmt[]) => Stmt[],
): Expr {
  switch (e.kind) {
    case "var": case "num": case "bigint": case "bool": case "str":
    case "emptyMap": case "emptySet": case "havoc": case "default": return e;
    case "constructor": return { ...e, args: e.args.map(onExpr) };
    case "mapLiteral": return { ...e, entries: e.entries.map(en => ({ key: onExpr(en.key), value: onExpr(en.value) })) };
    case "binop": return { ...e, left: onExpr(e.left), right: onExpr(e.right) };
    case "unop": case "toNat": case "toInt": case "toReal":
    case "checkedUnwrap": case "checkedToNat": case "seqDistinct":
      return { ...e, expr: onExpr(e.expr) };
    case "implies": return { ...e, premises: e.premises.map(onExpr), conclusion: onExpr(e.conclusion) };
    case "app": return { ...e, args: e.args.map(onExpr) };
    case "field": case "tupleProj": return { ...e, obj: onExpr(e.obj) };
    case "index": return { ...e, arr: onExpr(e.arr), idx: onExpr(e.idx) };
    case "stringIndex": return { ...e, str: onExpr(e.str), idx: onExpr(e.idx) };
    case "tupleLiteral": case "arrayLiteral": return { ...e, elems: e.elems.map(onExpr) };
    case "record":
      return { ...e, spread: e.spread ? onExpr(e.spread) : null, fields: e.fields.map(fi => ({ ...fi, value: onExpr(fi.value) })) };
    case "arrayRange": return { ...e, length: onExpr(e.length) };
    case "if": return { ...e, cond: onExpr(e.cond), then: onExpr(e.then), else: onExpr(e.else) };
    case "match": return { ...e, scrutinee: onExpr(e.scrutinee), arms: e.arms.map(a => ({ ...a, body: onExpr(a.body) })) };
    case "forall": case "exists": return { ...e, body: onExpr(e.body) };
    case "let": return { ...e, value: onExpr(e.value), body: onExpr(e.body) };
    case "methodCall": return { ...e, obj: onExpr(e.obj), args: e.args.map(onExpr) };
    case "lambda": case "doBlock": return onStmts ? { ...e, body: onStmts(e.body) } : e;
  }
}

/** Rebuild `s` by mapping every direct `Expr` child with `onExpr` and every
 *  child statement block with `onStmts`. */
export function mapStmtChildren(
  s: Stmt,
  onExpr: (e: Expr) => Expr,
  onStmts: (ss: Stmt[]) => Stmt[],
  includeSpecs = true,
): Stmt {
  switch (s.kind) {
    case "let": case "assign": case "bind": case "let-bind": case "return":
    case "ghostLet": case "ghostAssign": return { ...s, value: onExpr(s.value) };
    case "assert": return { ...s, expr: onExpr(s.expr) };
    case "break": case "continue": case "declare": return s;
    case "if": return { ...s, cond: onExpr(s.cond), then: onStmts(s.then), else: onStmts(s.else) };
    case "match": return { ...s, scrutinee: onExpr(s.scrutinee), arms: s.arms.map(a => ({ ...a, body: onStmts(a.body) })) };
    case "while":
      return {
        ...s,
        cond: onExpr(s.cond),
        ...(includeSpecs ? {
          invariants: s.invariants.map(onExpr),
          decreasing: s.decreasing ? onExpr(s.decreasing) : null,
          doneWith: s.doneWith ? onExpr(s.doneWith) : null,
        } : {}),
        body: onStmts(s.body),
      };
    case "forin":
      return {
        ...s,
        bound: onExpr(s.bound),
        ...(includeSpecs ? { invariants: s.invariants.map(onExpr) } : {}),
        body: onStmts(s.body),
      };
  }
}

/** Top-down expression rewrite over `Expr` (does not descend into `lambda`
 *  bodies; callers substituting inside closures handle `lambda` in `f`). */
export function mapExpr(e: Expr, f: (e: Expr) => Expr | null): Expr {
  return f(e) ?? mapExprChildren(e, x => mapExpr(x, f));
}

/** Top-down expression rewrite across a `Stmt` tree. */
export function mapStmt(s: Stmt, f: (e: Expr) => Expr | null): Stmt {
  return mapStmtChildren(s, x => mapExpr(x, f), ss => ss.map(t => mapStmt(t, f)));
}

type ExprPred = (e: Expr) => boolean;

export function anyExpr(e: Expr, pred: ExprPred): boolean {
  if (pred(e)) return true;
  let hit = false;
  forEachExprChild(
    e,
    c => { if (!hit && anyExpr(c, pred)) hit = true; },
    s => { if (!hit && anyExprInStmt(s, pred)) hit = true; },
  );
  return hit;
}

export function anyExprInStmt(s: Stmt, pred: ExprPred): boolean {
  let hit = false;
  forEachStmtChild(
    s,
    e => { if (!hit && anyExpr(e, pred)) hit = true; },
    c => { if (!hit && anyExprInStmt(c, pred)) hit = true; },
  );
  return hit;
}

export function anyExprInStmts(stmts: Stmt[], pred: ExprPred): boolean {
  return stmts.some(s => anyExprInStmt(s, pred));
}

// A name is "used" — such that a synthesized binder of the same name would
// capture or shadow it — iff it appears as a variable reference or a called
// function. These drive the *local* freshness checks for user-facing binders
// (the result out-parameter, comprehension binders): a binder is checked only
// against the expressions/scope it actually wraps, not the whole module.
const _refsName = (name: string): ExprPred =>
  (e: Expr) => (e.kind === "var" && e.name === name) ||
       (e.kind === "app" && e.fn === name) ||
       (e.kind === "constructor" && e.name === name);

export function usesName(e: Expr, name: string): boolean {
  return anyExpr(e, _refsName(name));
}

/** Names referenced free in `e` (excluding names bound by nested `let`,
 *  `match`, `lambda`, `forall`/`exists`, or statement locals). */
export function freeNames(e: Expr, into = new Set<string>()): Set<string> {
  const walkExpr = (x: Expr, bound: ReadonlySet<string>): void => {
    switch (x.kind) {
      case "var": if (!bound.has(x.name)) into.add(x.name); return;
      case "app": if (!bound.has(x.fn)) into.add(x.fn); x.args.forEach(a => walkExpr(a, bound)); return;
      case "let": walkExpr(x.value, bound); walkExpr(x.body, new Set([...bound, x.name])); return;
      case "forall": case "exists": walkExpr(x.body, new Set([...bound, x.var])); return;
      case "match":
        walkExpr(x.scrutinee, bound);
        for (const a of x.arms) walkExpr(a.body, new Set([...bound, ...patternBinders(a.pattern)]));
        return;
      case "lambda": walkStmts(x.body, new Set([...bound, ...x.params.map(p => p.name)])); return;
      case "doBlock": walkStmts(x.body, bound); return;
      default: forEachExprChild(x, c => walkExpr(c, bound)); return;
    }
  };
  const walkStmts = (stmts: Stmt[], outer: ReadonlySet<string>): void => {
    const cur = new Set(outer);
    for (const s of stmts) {
      switch (s.kind) {
        case "let": case "let-bind": case "ghostLet":
          walkExpr(s.value, cur); cur.add(s.name); break;
        case "declare":
          cur.add(s.name); break;
        case "assign": case "bind": case "ghostAssign": {
          const root = s.target.split(".")[0]!;
          if (!cur.has(root)) into.add(root);
          walkExpr(s.value, cur);
          break;
        }
        case "if":
          walkExpr(s.cond, cur); walkStmts(s.then, cur); walkStmts(s.else, cur); break;
        case "match":
          walkExpr(s.scrutinee, cur);
          for (const a of s.arms) walkStmts(a.body, new Set([...cur, ...patternBinders(a.pattern)]));
          break;
        case "while":
          walkExpr(s.cond, cur);
          s.invariants.forEach(inv => walkExpr(inv, cur));
          if (s.decreasing) walkExpr(s.decreasing, cur);
          if (s.doneWith) walkExpr(s.doneWith, cur);
          walkStmts(s.body, cur);
          break;
        case "forin": {
          walkExpr(s.bound, cur);
          const inner = new Set([...cur, s.idx]);
          s.invariants.forEach(inv => walkExpr(inv, inner));
          walkStmts(s.body, inner);
          break;
        }
        default:
          forEachStmtChild(s, c => walkExpr(c, cur), () => {});
          break;
      }
    }
  };
  walkExpr(e, new Set());
  return into;
}

export function usesNameInStmts(stmts: Stmt[], name: string): boolean {
  return anyExprInStmts(stmts, _refsName(name));
}

/** True when `e` contains an inner binder named `name` (`forall`/`exists`,
 *  `let`, `lambda`, or `match` arm pattern) whose scope references `\result`,
 *  so naming an enclosing result binder `name` would be captured. */
export function capturesResult(e: Expr, name: string): boolean {
  return anyExpr(e, x => {
    switch (x.kind) {
      case "forall":
      case "exists":
        return x.var === name && usesName(x.body, "\\result");
      case "let":
        return x.name === name && usesName(x.body, "\\result");
      case "lambda":
        return x.params.some(p => p.name === name) && usesNameInStmts(x.body, "\\result");
      case "match":
        return x.arms.some(a => patternBinds(a.pattern, name) && usesName(a.body, "\\result"));
      default:
        return false;
    }
  });
}

/** Names a statement tree *binds, targets, or introduces* — `let`/`let-bind`/
 *  `ghostLet` names, `assign`/`bind`/`ghostAssign` targets, `for-in` indices,
 *  and `match`-arm pattern binders — recursing through nested blocks. Distinct
 *  from `usesNameInStmts` (expression references only): an unread or assign-only
 *  local still duplicate-declares against a method's out-parameter in Dafny. */
export function bindsNameInStmts(stmts: Stmt[], name: string): boolean {
  let hit = false;
  const checkExpr = (e: Expr): void => {
    if (!hit) e.kind === "doBlock" ? e.body.forEach(check) : forEachExprChild(e, checkExpr);
  };
  const check = (s: Stmt): void => {
    if (hit) return;
    if ((s.kind === "let" || s.kind === "declare" || s.kind === "let-bind" || s.kind === "ghostLet") && s.name === name) { hit = true; return; }
    if ((s.kind === "assign" || s.kind === "bind" || s.kind === "ghostAssign") && s.target === name) { hit = true; return; }
    if (s.kind === "forin" && s.idx === name) { hit = true; return; }
    if (s.kind === "match" && s.arms.some(a => patternBinds(a.pattern, name))) { hit = true; return; }
    forEachStmtChild(s, checkExpr, check, false);
  };
  for (const s of stmts) { check(s); if (hit) return true; }
  return false;
}

/** Every occurrence of `name` a method's out-parameter binder must dodge —
 *  referenced in a spec (requires/ensures) or body, *or* bound/targeted anywhere
 *  in the body (an unread local still duplicate-declares). Both emitters share it. */
export function usesNameInDecl(requires: Expr[], ensures: Expr[], body: Stmt[], name: string): boolean {
  return requires.some(e => usesName(e, name)) || ensures.some(e => usesName(e, name) || capturesResult(e, name))
    || usesNameInStmts(body, name) || bindsNameInStmts(body, name);
}
