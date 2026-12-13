/**
 * Spec expression parser.
 * Parses //@ annotation expressions into RawExpr AST nodes.
 */

import type { RawExpr, RawObjectEntry } from "./rawir.js";
import { foldObjectLiteral, normalizeBigIntLiteral } from "./rawir.js";
import { parseSpecType } from "./spec-type.js";
import type { Ty } from "./typedir.js";
import { collectUserTypes } from "./types.js";
import { decodeSpecStringEscape, isLineTerminatorCode } from "./spec-type-parser.js";

export type Expr = RawExpr;

// ── Tokenizer ────────────────────────────────────────────────

type Token =
  | { type: "num"; value: number }
  | { type: "bigint"; value: string }
  | { type: "str"; value: string }
  | { type: "ident"; value: string }
  | { type: "op"; value: string }
  | { type: "punc"; value: string }
  | { type: "result"; value: undefined };

const MULTI_OPS = ["<==>", "==>", "===", "!==", "==", "!=", ">=", "<=", "&&", "||"];
// Identifiers intercepted as literals, sentinels, or keywords by the spec parser
// or resolver before lexical lookup (binding them would silently miscompile).
const RESERVED_BINDERS = new Set(["true", "false", "null", "undefined", "new", "forall", "exists", "in"]);

/** Numeric literals accepted in specs. BigInts are recognized first so their
 *  exact value never passes through Number; ordinary numbers additionally
 *  allow TypeScript's fractional and exponent forms. */
const BIGINT_LITERAL =
  /^(?:(?:0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*)|(?:0[bB][01](?:_?[01])*)|(?:0[oO][0-7](?:_?[0-7])*)|(?:[0-9](?:_?[0-9])*))n/;
const NUMBER_LITERAL =
  /^(?:(?:0[xX][0-9a-fA-F](?:_?[0-9a-fA-F])*)|(?:0[bB][01](?:_?[01])*)|(?:0[oO][0-7](?:_?[0-7])*)|(?:(?:[0-9](?:_?[0-9])*)(?:\.(?:[0-9](?:_?[0-9])*)?)?|\.(?:[0-9](?:_?[0-9])*))(?:[eE][+-]?(?:[0-9](?:_?[0-9])*))?)/;

function tokenize(input: string, spans?: { start: number; end: number }[]): Token[] {
  const tokens: Token[] = [];
  let i = 0;
  let start = 0;
  const push = (token: Token) => {
    tokens.push(token);
    spans?.push({ start, end: i });
  };
  while (i < input.length) {
    if (/\s/.test(input[i])) { i++; continue; }
    start = i;

    if (input[i] === "\\" && input.slice(i + 1, i + 7) === "result") {
      i += 7;
      push({ type: "result", value: undefined });
      continue;
    }

    if (input[i] === '"' || input[i] === "'") {
      const quote = input[i];
      i++;
      let s = "";
      let closed = false;
      while (i < input.length) {
        const ch = input.charCodeAt(i);
        if (isLineTerminatorCode(ch)) {
          throw new Error(`Unescaped line terminator in string literal at ${i} in: ${input}`);
        }
        if (ch === 92) {
          const decoded = decodeSpecStringEscape(input, i);
          if (decoded.kind === "err") {
            throw new Error(`${decoded.error} at ${i} in: ${input}`);
          }
          s += String.fromCodePoint(decoded.codePoint);
          i = decoded.next;
        } else if (input[i] === quote) {
          i++;
          closed = true;
          break;
        } else {
          s += input[i++];
        }
      }
      if (!closed) {
        throw new Error(`Unterminated string literal at ${start} in: ${input}`);
      }
      push({ type: "str", value: s });
      continue;
    }

    if (/[0-9]/.test(input[i]) || (input[i] === "." && /[0-9]/.test(input[i + 1]))) {
      const rest = input.slice(i);
      const bigintMatch = rest.match(BIGINT_LITERAL);
      const match = bigintMatch ?? rest.match(NUMBER_LITERAL);
      if (!match) throw new Error(`Invalid numeric literal at ${i} in: ${input}`);
      const text = match[0];
      i += text.length;
      // The `n` suffix is meaningful, not noise: a BigInt keeps its exact value
      // as a decimal string instead of being rounded into a double.
      if (bigintMatch) push({ type: "bigint", value: normalizeBigIntLiteral(text) });
      else push({ type: "num", value: Number(text.replace(/_/g, "")) });
      continue;
    }

    if (/[a-zA-Z_]/.test(input[i])) {
      let id = "";
      while (i < input.length && /[a-zA-Z_0-9]/.test(input[i])) id += input[i++];
      push({ type: "ident", value: id });
      continue;
    }

    if (input.slice(i, i + 3) === "...") {
      i += 3;
      push({ type: "punc", value: "..." });
      continue;
    }

    let matched = false;
    for (const op of MULTI_OPS) {
      if (input.slice(i, i + op.length) === op) {
        i += op.length;
        push({ type: "op", value: op });
        matched = true;
        break;
      }
    }
    if (matched) continue;

    const ch = input[i];
    i++;
    if ("+-*/%><!?".includes(ch)) {
      push({ type: "op", value: ch });
    } else if ("()[],:.{}".includes(ch)) {
      push({ type: "punc", value: ch });
    } else {
      throw new Error(`Unexpected '${ch}' at ${i - 1} in: ${input}`);
    }
  }
  return tokens;
}

// ── Parser ───────────────────────────────────────────────────

class Parser {
  pos = 0;
  private bound = new Set<string>();
  constructor(
    private tokens: Token[],
    private onFreeVariable?: (name: string, index: number, shorthand?: boolean) => void,
    private onTypeRef?: (ty: Ty) => void,
  ) {}

  peek() { return this.tokens[this.pos]; }
  peekAt(offset: number) { return this.tokens[this.pos + offset]; }
  advance() { return this.tokens[this.pos++]; }
  expect(type: string, value?: string) {
    const t = this.advance();
    if (!t || t.type !== type || (value !== undefined && t.value !== value))
      throw new Error(`Expected ${type}${value ? ` '${value}'` : ""}, got ${t ? JSON.stringify(t) : "EOF"}`);
    return t;
  }
  match(type: string, value?: string) {
    const t = this.peek();
    if (t && t.type === type && (value === undefined || t.value === value)) {
      this.pos++;
      return true;
    }
    return false;
  }

  parse(): Expr {
    const r = this.parseIff();
    if (this.pos < this.tokens.length) throw new Error(`Unexpected: ${JSON.stringify(this.peek())}`);
    return r;
  }

  // <==> binds loosest (Dafny precedence: a ==> b <==> c is (a ==> b) <==> c),
  // right-associative like ==> — immaterial semantically, iff is associative.
  parseIff(): Expr {
    const left = this.parseImplies();
    if (this.match("op", "<==>")) return { kind: "binop", op: "<==>", left, right: this.parseIff() };
    return left;
  }

  parseImplies(): Expr {
    const left = this.parseTernary();
    if (this.match("op", "==>")) return { kind: "binop", op: "==>", left, right: this.parseImplies() };
    return left;
  }

  parseTernary(): Expr {
    const cond = this.parseOr();
    if (this.match("op", "?")) {
      const then_ = this.parseIff();
      this.expect("punc", ":");
      const else_ = this.parseIff();
      return { kind: "conditional", cond, then: then_, else: else_ };
    }
    return cond;
  }

  parseOr(): Expr {
    let left = this.parseAnd();
    while (this.match("op", "||")) left = { kind: "binop", op: "||", left, right: this.parseAnd() };
    return left;
  }

  parseAnd(): Expr {
    let left = this.parseCmp();
    while (this.match("op", "&&")) left = { kind: "binop", op: "&&", left, right: this.parseCmp() };
    return left;
  }

  parseCmp(): Expr {
    const left = this.parseAdd();
    const t = this.peek();
    // 'in' as infix membership operator (set/seq/map): x in S
    if (t?.type === "ident" && t.value === "in") {
      this.advance();
      return { kind: "binop", op: "in", left, right: this.parseAdd() };
    }
    if (t?.type === "op" && ["===", "!==", "==", "!=", ">=", "<=", ">", "<"].includes(t.value)) {
      this.advance();
      const right = this.parseAdd();
      const isNullishAtom = (x: Expr) => x.kind === "var" && (x.name === "null" || x.name === "undefined");
      // Keep loose `==` / `!=` distinct when comparing against `null`/`undefined`
      // so `//@ ensures x == null` checks both sentinels on `Nullish<T>` (#304),
      // while non-nullish spec equalities (`a == b`) continue normalizing to `===`.
      const keepLoose = (t.value === "==" || t.value === "!=") && (isNullishAtom(left) || isNullishAtom(right));
      const op = keepLoose ? t.value : t.value === "==" ? "===" : t.value === "!=" ? "!==" : t.value;
      return { kind: "binop", op, left, right };
    }
    return left;
  }

  parseAdd(): Expr {
    let left = this.parseMul();
    while (this.peek()?.type === "op" && ["+", "-"].includes(this.peek()!.value as string)) {
      const op = this.advance().value as string;
      left = { kind: "binop", op, left, right: this.parseMul() };
    }
    return left;
  }

  parseMul(): Expr {
    let left = this.parseUnary();
    while (this.peek()?.type === "op" && ["*", "/", "%"].includes(this.peek()!.value as string)) {
      const op = this.advance().value as string;
      left = { kind: "binop", op, left, right: this.parseUnary() };
    }
    return left;
  }

  parseUnary(): Expr {
    if (this.match("op", "!")) return { kind: "unop", op: "!", expr: this.parseUnary() };
    if (this.peek()?.type === "op" && this.peek()!.value === "-") {
      const prev = this.pos > 0 ? this.tokens[this.pos - 1] : undefined;
      if (!prev || prev.type === "op" || (prev.type === "punc" && prev.value !== ")")) {
        this.advance();
        return { kind: "unop", op: "-", expr: this.parseUnary() };
      }
    }
    return this.parsePostfix();
  }

  parsePostfix(): Expr {
    let expr = this.parseAtom();
    while (true) {
      if (this.match("punc", ".")) {
        expr = { kind: "field", obj: expr, field: (this.expect("ident").value as string) };
      } else if (this.match("punc", "[")) {
        const idx = this.parseIff();
        this.expect("punc", "]");
        expr = { kind: "index", obj: expr, idx };
      } else if (this.match("punc", "(")) {
        const args: Expr[] = [];
        if (!this.match("punc", ")")) {
          args.push(this.parseIff());
          while (this.match("punc", ",")) args.push(this.parseIff());
          this.expect("punc", ")");
        }
        expr = { kind: "call", fn: expr, args };
      } else break;
    }
    return expr;
  }

  private isNextQuantifierBinder(): boolean {
    const t0 = this.peek();
    const t1 = this.peekAt(1);
    return t0?.type === "ident" && t1?.type === "punc" && (t1.value === "," || t1.value === ":");
  }

  private parseQuantifierBinder(): { var: string; varType: string } {
    const v = this.expect("ident").value as string;
    if (RESERVED_BINDERS.has(v)) throw new Error(`Invalid quantifier binder name '${v}'`);
    let varType: string = "int";
    if (this.match("punc", ":")) {
      varType = this.expect("ident").value as string;
      this.onTypeRef?.(parseSpecType(varType));
    }
    this.expect("punc", ",");
    return { var: v, varType };
  }

  parseAtom(): Expr {
    const t = this.peek();
    if (!t) throw new Error("Unexpected end of expression");
    if (t.type === "result") { this.advance(); return { kind: "result" }; }
    if (t.type === "num") { this.advance(); return { kind: "num", value: t.value }; }
    if (t.type === "bigint") { this.advance(); return { kind: "bigint", value: t.value }; }
    if (t.type === "str") { this.advance(); return { kind: "str", value: t.value }; }
    if (t.type === "ident") {
      if (t.value === "true") { this.advance(); return { kind: "bool", value: true }; }
      if (t.value === "false") { this.advance(); return { kind: "bool", value: false }; }
      // Preserve `null` distinctly from `undefined` (#304).
      if (t.value === "null") { this.advance(); return { kind: "var", name: "null" }; }
      // new Set<T>() / new Map<K,V>()
      if (t.value === "new") {
        this.advance();
        const name = this.expect("ident").value as string;
        if (name !== "Set" && name !== "Map") throw new Error(`Unsupported constructor: new ${name}`);
        // Skip <T> or <K,V> type arguments
        let tsType = name;
        if (this.match("op", "<")) {
          let depth = 1;
          let typeArgs = "";
          while (depth > 0) {
            const next = this.advance();
            if (next.value === "<") depth++;
            else if (next.value === ">") { depth--; if (depth === 0) break; }
            typeArgs += next.value;
          }
          tsType = `${name}<${typeArgs}>`;
        }
        this.expect("punc", "(");
        this.expect("punc", ")");
        const parsedType = parseSpecType(tsType);
        this.onTypeRef?.(parsedType);
        return { kind: "emptyCollection", collectionType: name as "Set" | "Map", tsType, type: parsedType, fromSpec: true };
      }
      if (t.value === "forall" || t.value === "exists") {
        const q = t.value as "forall" | "exists";
        this.advance();
        this.expect("punc", "(");
        const binders: { var: string; varType: string }[] = [];
        const seen = new Set<string>();
        do {
          const b = this.parseQuantifierBinder();
          if (seen.has(b.var)) throw new Error(`Duplicate quantifier binder '${b.var}'`);
          seen.add(b.var);
          binders.push(b);
        } while (this.isNextQuantifierBinder());
        const outer = this.bound;
        this.bound = new Set([...outer, ...seen]);
        const body = this.parseIff();
        this.bound = outer;
        this.expect("punc", ")");
        let result: Expr = body;
        for (let i = binders.length - 1; i >= 0; i--) {
          result = { kind: q, var: binders[i].var, varType: binders[i].varType, body: result };
        }
        return result;
      }
      if (!this.bound.has(t.value)) this.onFreeVariable?.(t.value, this.pos);
      this.advance();
      return { kind: "var", name: t.value };
    }
    if (t.type === "punc" && t.value === "(") {
      this.advance();
      const expr = this.parseIff();
      this.expect("punc", ")");
      return expr;
    }
    if (t.type === "punc" && t.value === "[") {
      this.advance();
      const elems: Expr[] = [];
      if (!this.match("punc", "]")) {
        elems.push(this.parseIff());
        while (this.match("punc", ",")) elems.push(this.parseIff());
        this.expect("punc", "]");
      }
      return { kind: "arrayLiteral", elems };
    }
    if (t.type === "punc" && t.value === "{") {
      this.advance();
      if (this.match("punc", "}")) {
        return { kind: "record", spread: null, fields: [] };
      }
      const entries: RawObjectEntry[] = [];
      const parseEntry = () => {
        if (this.match("punc", "...")) {
          entries.push({ kind: "spread", expr: this.parseIff() });
          return;
        }
        const namePos = this.pos;
        const name = this.expect("ident").value as string;
        if (this.match("punc", ":")) {
          entries.push({ kind: "field", name, value: this.parseIff() });
        } else {
          // Shorthand property: `{ text }` means `{ text: text }`.
          if (!this.bound.has(name)) this.onFreeVariable?.(name, namePos, true);
          entries.push({ kind: "field", name, value: { kind: "var", name } });
        }
      };
      parseEntry();
      while (this.match("punc", ",")) {
        if (this.peek()?.type === "punc" && this.peek()!.value === "}") break;
        parseEntry();
      }
      this.expect("punc", "}");
      return foldObjectLiteral(entries);
    }
    throw new Error(`Unexpected: ${JSON.stringify(t)}`);
  }
}

export function parseExpr(input: string): Expr {
  return new Parser(tokenize(input)).parse();
}

function collectFreeRefs(
  e: Expr,
  bound: ReadonlySet<string>,
  freeVars: Set<string>,
  qualifiedCalls: Set<string>,
): void {
  switch (e.kind) {
    case "var":
      if (!bound.has(e.name)) freeVars.add(e.name);
      return;
    case "call":
      if (e.fn.kind === "field" && e.fn.obj.kind === "var") {
        if (!bound.has(e.fn.obj.name)) qualifiedCalls.add(`${e.fn.obj.name}.${e.fn.field}`);
      } else {
        collectFreeRefs(e.fn, bound, freeVars, qualifiedCalls);
      }
      for (const a of e.args) collectFreeRefs(a, bound, freeVars, qualifiedCalls);
      return;
    case "field":
      collectFreeRefs(e.obj, bound, freeVars, qualifiedCalls);
      return;
    case "index":
      collectFreeRefs(e.obj, bound, freeVars, qualifiedCalls);
      collectFreeRefs(e.idx, bound, freeVars, qualifiedCalls);
      return;
    case "binop":
      collectFreeRefs(e.left, bound, freeVars, qualifiedCalls);
      collectFreeRefs(e.right, bound, freeVars, qualifiedCalls);
      return;
    case "unop":
      collectFreeRefs(e.expr, bound, freeVars, qualifiedCalls);
      return;
    case "conditional":
      collectFreeRefs(e.cond, bound, freeVars, qualifiedCalls);
      collectFreeRefs(e.then, bound, freeVars, qualifiedCalls);
      collectFreeRefs(e.else, bound, freeVars, qualifiedCalls);
      return;
    case "arrayLiteral":
      for (const el of e.elems) collectFreeRefs(el, bound, freeVars, qualifiedCalls);
      return;
    case "record":
      if (e.spread) collectFreeRefs(e.spread, bound, freeVars, qualifiedCalls);
      for (const f of e.fields) collectFreeRefs(f.value, bound, freeVars, qualifiedCalls);
      return;
    case "recordMerge":
      collectFreeRefs(e.base, bound, freeVars, qualifiedCalls);
      collectFreeRefs(e.override, bound, freeVars, qualifiedCalls);
      return;
    case "forall":
    case "exists":
      collectFreeRefs(e.body, new Set([...bound, e.var]), freeVars, qualifiedCalls);
      return;
    default:
      return;
  }
}

/** Collect unique free variable names, namespace-qualified calls (`ns.fn(...)`),
 *  and user-defined type references in a spec expression. Returns `null` on
 *  malformed input so downstream spec resolution reports the syntax error. */
export function analyzeSpecReferences(
  input: string,
): { freeVars: string[]; qualifiedCalls: string[]; userTypes: string[] } | null {
  const freeVars = new Set<string>();
  const qualifiedCalls = new Set<string>();
  const userTypes = new Set<string>();
  try {
    const ast = new Parser(
      tokenize(input),
      undefined,
      ty => { collectUserTypes(ty, userTypes); },
    ).parse();
    collectFreeRefs(ast, new Set(), freeVars, qualifiedCalls);
  } catch {
    return null;
  }
  return { freeVars: [...freeVars], qualifiedCalls: [...qualifiedCalls], userTypes: [...userTypes] };
}

/** Rewrite only free variable tokens, preserving annotation spelling and
 *  leaving fields, record keys, literals, types, and quantifier binders alone. */
export function renameSpecVariables(input: string, rename: (name: string) => string): string {
  const spans: { start: number; end: number }[] = [];
  const tokens = tokenize(input, spans);
  const edits: { start: number; end: number; text: string }[] = [];
  new Parser(tokens, (name, index, shorthand) => {
    const replacement = rename(name);
    if (replacement !== name) {
      edits.push({ ...spans[index], text: shorthand ? `${name}: ${replacement}` : replacement });
    }
  }).parse();
  for (const edit of edits.reverse()) input = input.slice(0, edit.start) + edit.text + input.slice(edit.end);
  return input;
}
