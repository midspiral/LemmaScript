/**
 * Quint contract emitter (`--backend=quint`).
 *
 * Emits a Quint module from LemmaScript's Typed IR (`TModule`):
 *   - Type declarations (records, discriminated unions + tag/field helpers)
 *   - Pure non-recursive helpers lowered from definitional postconditions
 *     (`\result === E`) or verified structural list folds (`count*`, repeat,
 *     map, range-slice update)
 *   - Precondition predicates (`<fn>_requires`) from `//@ requires`
 *   - Postcondition relations (`<fn>_ensures`) from `//@ ensures`
 *   - Bounded nondeterministic contract oracles (`<fn>_valid`) for functions
 *     whose `//@ ensures` pins `\result` into a finite integer/bool domain
 *
 * Because Quint forbids general recursion, this backend deliberately exports
 * the *contracts* (and bounded declarative predicates) rather than imperative
 * or recursive TS function bodies — letting Quint check whether your
 * LemmaScript contracts are strong enough to sustain system-level invariants.
 *
 * Emission is strict by default: any unsupported `//@ requires` / `//@ ensures`
 * clause, unsupported type in an exported contract, or call to an unemitted
 * local function produces a structured error diagnostic rather than silently
 * omitting clauses.
 */

import path from "path";
import type { TExpr, TFunction, TModule, TParam, TStmt, Ty } from "./typedir.js";
import type { TypeDeclInfo, VariantInfo } from "./types.js";

export interface QuintDiagnostic {
  severity: "error" | "warning";
  fn?: string;
  section: "type" | "requires" | "ensures" | "helper";
  message: string;
}

export interface QuintEmitOptions {
  moduleName?: string;
  /** When true (default), `emitQuintFile` throws `QuintEmitError` on any error diagnostic. */
  strict?: boolean;
  /** Optional allowlist of function names to export (plus local dependencies). */
  include?: string[];
}

export interface QuintEmitResult {
  code: string;
  moduleName: string;
  diagnostics: QuintDiagnostic[];
  emitted: {
    types: string[];
    helpers: string[];
    requires: string[];
    ensures: string[];
    oracles: string[];
  };
}

export class QuintEmitError extends Error {
  constructor(
    public readonly sourceName: string,
    public readonly diagnostics: QuintDiagnostic[],
  ) {
    const details = diagnostics
      .filter(d => d.severity === "error")
      .map(d => `  - ${d.fn ? `${d.fn} (${d.section})` : d.section}: ${d.message}`)
      .join("\n");
    super(`Quint contract emission failed for ${sourceName}:\n${details}`);
    this.name = "QuintEmitError";
  }
}

interface UnionMeta {
  decl: TypeDeclInfo;
  discriminant: string;
  ctorName: Map<string, string>; // variant name -> PascalCase Quint constructor
  variantByName: Map<string, VariantInfo>;
  fieldOwners: Map<string, { variant: VariantInfo; ctor: string; ty: Ty }[]>;
}

const QUINT_RESERVED = new Set([
  "all", "any", "and", "or", "not", "iff", "implies", "if", "else", "match",
  "val", "var", "def", "pure", "action", "temporal", "run", "type", "const",
  "module", "import", "export", "from", "as", "nondet", "oneOf", "in",
  "item", "result", "List", "Set", "Map", "int", "bool", "str",
]);

const QUINT_BINOPS: Record<string, string> = {
  "===": "==",
  "==": "==",
  "!==": "!=",
  "!=": "!=",
  "<": "<",
  "<=": "<=",
  ">": ">",
  ">=": ">=",
  "+": "+",
  "-": "-",
  "*": "*",
  "/": "/",
  "%": "%",
  "&&": "and",
  "||": "or",
  "==>": "implies",
  "<==>": "iff",
};

function pascalCase(s: string): string {
  const cleaned = s.replace(/[^A-Za-z0-9_]/g, "_");
  if (!cleaned) return "V";
  return cleaned[0].toUpperCase() + cleaned.slice(1);
}

function sanitizeIdent(s: string): string {
  const cleaned = s.replace(/[^A-Za-z0-9_]/g, "_");
  if (!cleaned) return "_x";
  return /^[0-9]/.test(cleaned) ? `_${cleaned}` : cleaned;
}

function safeParamName(name: string): string {
  if (name === "item") return "_item";
  return QUINT_RESERVED.has(name) ? `_${name}` : name;
}

function defaultExprForTy(
  ty: Ty,
  unions: Map<string, UnionMeta>,
  records: Map<string, TypeDeclInfo>,
  seen = new Set<string>(),
): string {
  switch (ty.kind) {
    case "bool": return "false";
    case "int":
    case "nat": return "0";
    case "string": return '""';
    case "array": return "[]";
    case "set": return "Set()";
    case "map": return "Map()";
    case "tuple": return `(${ty.elems.map(e => defaultExprForTy(e, unions, records, seen)).join(", ")})`;
    case "user": {
      if (seen.has(ty.name)) {
        throw new Error(`Recursive user type '${ty.name}' cannot synthesize a default Quint value`);
      }
      const nextSeen = new Set(seen);
      nextSeen.add(ty.name);
      const u = unions.get(ty.name);
      if (u && u.decl.variants && u.decl.variants.length > 0) {
        const v0 = u.decl.variants[0];
        const ctor = u.ctorName.get(v0.name)!;
        if (v0.fields.length === 0) return ctor;
        const fields = v0.fields
          .map(f => `${f.name}: ${defaultExprForTy(f.type ?? { kind: "int" }, unions, records, nextSeen)}`)
          .join(", ");
        return `${ctor}({ ${fields} })`;
      }
      const r = records.get(ty.name);
      if (r && r.fields) {
        const fields = r.fields
          .map(f => `${f.name}: ${defaultExprForTy(f.type ?? { kind: "int" }, unions, records, nextSeen)}`)
          .join(", ");
        return `{ ${fields} }`;
      }
      throw new Error(`Cannot synthesize default Quint value for user type '${ty.name}'`);
    }
    default:
      throw new Error(`Unsupported type '${ty.kind}' in Quint default expression`);
  }
}

class QuintEmitter {
  private unions = new Map<string, UnionMeta>();
  private records = new Map<string, TypeDeclInfo>();
  private localFnNames = new Set<string>();
  private emittedPureFns = new Set<string>();
  private emittedTypes: string[] = [];
  private emittedRequires: string[] = [];
  private emittedEnsures: string[] = [];
  private emittedOracles: string[] = [];
  private diagnostics: QuintDiagnostic[] = [];
  private renameStack: Map<string, string>[] = [];
  private emittedLocalRefs: { fn: string; section: "requires" | "ensures" | "helper"; callee: string }[] = [];

  constructor(private mod: TModule, private options: QuintEmitOptions = {}) {
    for (const fn of mod.functions) {
      this.localFnNames.add(fn.name);
    }
    for (const td of mod.typeDecls) {
      if (td.kind === "discriminated-union" && td.variants) {
        const ctorName = new Map<string, string>();
        const variantByName = new Map<string, VariantInfo>();
        const fieldOwners = new Map<string, { variant: VariantInfo; ctor: string; ty: Ty }[]>();
        const usedCtors = new Set<string>();
        for (const v of td.variants) {
          let c = pascalCase(v.name);
          if (usedCtors.has(c)) c = `${pascalCase(td.name)}_${c}`;
          usedCtors.add(c);
          ctorName.set(v.name, c);
          variantByName.set(v.name, v);
          for (const f of v.fields) {
            const list = fieldOwners.get(f.name) ?? [];
            list.push({ variant: v, ctor: c, ty: f.type ?? { kind: "int" } });
            fieldOwners.set(f.name, list);
          }
        }
        this.unions.set(td.name, {
          decl: td,
          discriminant: td.discriminant ?? "tag",
          ctorName,
          variantByName,
          fieldOwners,
        });
      } else if (td.kind === "record") {
        this.records.set(td.name, td);
      }
    }
  }

  private lookupVar(name: string): string {
    for (let i = this.renameStack.length - 1; i >= 0; i--) {
      const hit = this.renameStack[i].get(name);
      if (hit !== undefined) return hit;
    }
    return safeParamName(name);
  }

  private withRenames<T>(map: Record<string, string>, fn: () => T): T {
    this.renameStack.push(new Map(Object.entries(map)));
    try {
      return fn();
    } finally {
      this.renameStack.pop();
    }
  }

  private emitTy(ty: Ty): string {
    switch (ty.kind) {
      case "bool": return "bool";
      case "int":
      case "nat": return "int";
      case "string": return "str";
      case "array": return `List[${this.emitTy(ty.elem)}]`;
      case "set": return `Set[${this.emitTy(ty.elem)}]`;
      case "map": return `${this.emitTy(ty.key)} -> ${this.emitTy(ty.value)}`;
      case "tuple": return `(${ty.elems.map(e => this.emitTy(e)).join(", ")})`;
      case "user": return ty.name;
      case "real":
        throw new Error("Type 'real' is not supported in Quint contracts (Quint only supports exact integers)");
      default:
        throw new Error(`Type '${ty.kind}' is not supported in Quint contracts`);
    }
  }

  private emitTypeDecls(): string[] {
    const out: string[] = [];
    for (const td of this.mod.typeDecls) {
      try {
        if (td.kind === "record" && td.fields) {
          const lines: string[] = [`  type ${td.name} = {`];
          for (const f of td.fields) {
            lines.push(`    ${f.name}: ${this.emitTy(f.type ?? { kind: "int" })},`);
          }
          lines.push(`  }`);
          lines.push("");
          out.push(...lines);
          this.emittedTypes.push(td.name);
        } else if (td.kind === "discriminated-union" && td.variants) {
          const meta = this.unions.get(td.name)!;
          const lines: string[] = [`  type ${td.name} =`];
          for (const v of td.variants) {
            const ctor = meta.ctorName.get(v.name)!;
            if (v.fields.length === 0) {
              lines.push(`    | ${ctor}`);
            } else {
              const payload = v.fields
                .map(f => `${f.name}: ${this.emitTy(f.type ?? { kind: "int" })}`)
                .join(", ");
              lines.push(`    | ${ctor}({ ${payload} })`);
            }
          }
          lines.push("");
          // Tag-test predicates: Seat_is_free, Seat_is_held, ...
          for (const v of td.variants) {
            const ctor = meta.ctorName.get(v.name)!;
            const pat = v.fields.length === 0 ? ctor : `${ctor}(_)`;
            lines.push(
              `  pure def ${td.name}_is_${sanitizeIdent(v.name)}(x: ${td.name}): bool = match x { | ${pat} => true | _ => false }`,
            );
          }
          // Total field projections across variants carrying that field
          for (const [fname, owners] of meta.fieldOwners) {
            const fty = owners[0].ty;
            const arms = owners.map(o => `| ${o.ctor}(v) => v.${fname}`).join(" ");
            const needsWild = owners.length < td.variants.length;
            const wild = needsWild ? ` | _ => ${defaultExprForTy(fty, this.unions, this.records)}` : "";
            lines.push(
              `  pure def ${td.name}_${sanitizeIdent(fname)}(x: ${td.name}): ${this.emitTy(fty)} = match x { ${arms}${wild} }`,
            );
          }
          lines.push("");
          out.push(...lines);
          this.emittedTypes.push(td.name);
        } else if (td.kind === "string-union") {
          out.push(`  type ${td.name} = str`);
          out.push("");
          this.emittedTypes.push(td.name);
        } else if (td.kind === "alias" && td.aliasOfTy) {
          out.push(`  type ${td.name} = ${this.emitTy(td.aliasOfTy)}`);
          out.push("");
          this.emittedTypes.push(td.name);
        } else if (td.kind === "opaque") {
          out.push(`  type ${td.name} = int`);
          out.push("");
          this.emittedTypes.push(td.name);
        }
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        this.diagnostics.push({
          severity: "error",
          fn: td.name,
          section: "type",
          message: msg,
        });
        out.push(`  // Note: type ${td.name} omitted (${msg})`);
        out.push("");
      }
    }
    return out;
  }

  // ── Expression helpers & emission ──────────────────────────

  /** Recognize `x.tag === "variant"` or `x.tag !== "variant"` on a discriminated union. */
  private tryEmitDiscriminantTest(e: Extract<TExpr, { kind: "binop" }>): string | null {
    if (e.op !== "===" && e.op !== "==" && e.op !== "!==" && e.op !== "!=") return null;
    const check = (lhs: TExpr, rhs: TExpr): string | null => {
      if (lhs.kind === "field" && rhs.kind === "str" && lhs.obj.ty.kind === "user") {
        const meta = this.unions.get(lhs.obj.ty.name);
        if (meta && lhs.field === meta.discriminant && meta.variantByName.has(rhs.value)) {
          const call = `${meta.decl.name}_is_${sanitizeIdent(rhs.value)}(${this.emitExpr(lhs.obj)})`;
          return e.op === "===" || e.op === "==" ? call : `not(${call})`;
        }
      }
      return null;
    };
    return check(e.left, e.right) ?? check(e.right, e.left);
  }

  /** Split a boolean expression into top-level `&&` conjuncts. */
  private splitAnd(e: TExpr): TExpr[] {
    if (e.kind === "binop" && e.op === "&&") {
      return [...this.splitAnd(e.left), ...this.splitAnd(e.right)];
    }
    return [e];
  }

  private isVarNamed(e: TExpr, v: string): boolean {
    return e.kind === "var" && e.name === v;
  }

  private isNumLit(e: TExpr, val: number): boolean {
    return e.kind === "num" && e.value === val;
  }

  private isLengthZeroCheck(cond: TExpr, xsName: string): boolean {
    if (cond.kind !== "binop" || (cond.op !== "===" && cond.op !== "==")) return false;
    const isLen = (e: TExpr) => e.kind === "field" && e.field === "length" && this.isVarNamed(e.obj, xsName);
    return (isLen(cond.left) && this.isNumLit(cond.right, 0))
      || (this.isNumLit(cond.left, 0) && isLen(cond.right));
  }

  private isVarZeroCheck(cond: TExpr, name: string): boolean {
    if (cond.kind !== "binop" || (cond.op !== "===" && cond.op !== "==")) return false;
    return (this.isVarNamed(cond.left, name) && this.isNumLit(cond.right, 0))
      || (this.isNumLit(cond.left, 0) && this.isVarNamed(cond.right, name));
  }

  private isSlice1(e: TExpr, xsName: string): boolean {
    return (
      e.kind === "call" &&
      e.fn.kind === "field" &&
      e.fn.field === "slice" &&
      this.isVarNamed(e.fn.obj, xsName) &&
      e.args.length === 1 &&
      this.isNumLit(e.args[0], 1)
    );
  }

  private isSubNum(e: TExpr, varName: string, delta: number): boolean {
    return (
      e.kind === "binop" &&
      e.op === "-" &&
      this.isVarNamed(e.left, varName) &&
      this.isNumLit(e.right, delta)
    );
  }

  private matchesUnchangedParams(args: TExpr[], params: TParam[], fromIdx: number): boolean {
    if (args.length !== params.length) return false;
    for (let j = fromIdx; j < params.length; j++) {
      if (!this.isVarNamed(args[j], params[j].name)) return false;
    }
    return true;
  }

  private mentionsVar(e: TExpr, v: string): boolean {
    switch (e.kind) {
      case "var": return e.name === v;
      case "num": case "bigint": case "str": case "bool": case "havoc": return false;
      case "binop": return this.mentionsVar(e.left, v) || this.mentionsVar(e.right, v);
      case "unop": case "checkedUnwrap": return this.mentionsVar(e.expr, v);
      case "index": return this.mentionsVar(e.obj, v) || this.mentionsVar(e.idx, v);
      case "field": return this.mentionsVar(e.obj, v);
      case "call": return this.mentionsVar(e.fn, v) || e.args.some(a => this.mentionsVar(a, v));
      case "conditional": return this.mentionsVar(e.cond, v) || this.mentionsVar(e.then, v) || this.mentionsVar(e.else, v);
      case "arrayLiteral": return e.elems.some(x => this.mentionsVar(x, v));
      case "record": return (e.spread ? this.mentionsVar(e.spread, v) : false) || e.fields.some(f => this.mentionsVar(f.value, v));
      case "forall": case "exists": return e.var !== v && this.mentionsVar(e.body, v);
      default: return true;
    }
  }

  private collectLocalCalls(e: TExpr, out: Set<string>): void {
    switch (e.kind) {
      case "call":
        if (e.fn.kind === "var" && this.localFnNames.has(e.fn.name)) {
          out.add(e.fn.name);
        } else {
          this.collectLocalCalls(e.fn, out);
        }
        for (const a of e.args) this.collectLocalCalls(a, out);
        break;
      case "binop":
        this.collectLocalCalls(e.left, out);
        this.collectLocalCalls(e.right, out);
        break;
      case "unop":
      case "checkedUnwrap":
        this.collectLocalCalls(e.expr, out);
        break;
      case "index":
        this.collectLocalCalls(e.obj, out);
        this.collectLocalCalls(e.idx, out);
        break;
      case "field":
        this.collectLocalCalls(e.obj, out);
        break;
      case "conditional":
        this.collectLocalCalls(e.cond, out);
        this.collectLocalCalls(e.then, out);
        this.collectLocalCalls(e.else, out);
        break;
      case "arrayLiteral":
        for (const x of e.elems) this.collectLocalCalls(x, out);
        break;
      case "record":
        if (e.spread) this.collectLocalCalls(e.spread, out);
        for (const f of e.fields) this.collectLocalCalls(f.value, out);
        break;
      case "forall":
      case "exists":
        this.collectLocalCalls(e.body, out);
        break;
      default:
        break;
    }
  }

  private recordLocalCalls(fn: string, section: "requires" | "ensures" | "helper", exprs: TExpr[]): void {
    const calls = new Set<string>();
    for (const e of exprs) this.collectLocalCalls(e, calls);
    for (const callee of calls) {
      this.emittedLocalRefs.push({ fn, section, callee });
    }
  }

  /**
   * Extract a finite Quint `Set[int]` domain for variable `v` from a guard formula.
   * Preserves EVERY secondary/redundant bound in `extra` so no predicate is ever dropped.
   * Supports:
   *   - `lo <= v && v < hi`        -> `lo.to(hi - 1)`
   *   - `lo <= v && v <= hi`       -> `lo.to(hi)`
   *   - `lo <= v && v + c <= hi`   -> `lo.to(hi - c)`
   *   - `lo <= v && v + c < hi`    -> `lo.to(hi - c - 1)`
   *   - `v === val`                -> `Set(val)`
   *   - `G1 || G2`                 -> `dom(G1).union(dom(G2))`
   */
  private extractIntDomain(v: string, guard: TExpr): { domain: string; extra: TExpr[] } | null {
    if (guard.kind === "binop" && guard.op === "||") {
      const d1 = this.extractIntDomain(v, guard.left);
      const d2 = this.extractIntDomain(v, guard.right);
      if (d1 && d2) {
        const extra = (d1.extra.length === 0 && d2.extra.length === 0) ? [] : [guard];
        return { domain: `${d1.domain}.union(${d2.domain})`, extra };
      }
      return null;
    }

    const conjuncts = this.splitAnd(guard);
    let lo: string | null = null;
    let loExpr: TExpr | null = null;
    let hi: string | null = null;
    let hiExpr: TExpr | null = null;
    let eqVal: string | null = null;
    let eqExpr: TExpr | null = null;
    const extra: TExpr[] = [];

    for (const c of conjuncts) {
      if (c.kind === "binop") {
        // v === e or e === v
        if ((c.op === "===" || c.op === "==") && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          if (eqVal === null) {
            eqVal = this.emitExpr(c.right);
            eqExpr = c;
          } else {
            extra.push(c);
          }
          continue;
        }
        if ((c.op === "===" || c.op === "==") && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          if (eqVal === null) {
            eqVal = this.emitExpr(c.left);
            eqExpr = c;
          } else {
            extra.push(c);
          }
          continue;
        }
        // Lower bounds on v (keep any secondary lower bound in `extra`)
        if (c.op === "<=" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          if (lo === null) { lo = this.emitExpr(c.left); loExpr = c; } else extra.push(c);
          continue;
        }
        if (c.op === "<" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          if (lo === null) { lo = `(${this.emitExpr(c.left)} + 1)`; loExpr = c; } else extra.push(c);
          continue;
        }
        if (c.op === ">=" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          if (lo === null) { lo = this.emitExpr(c.right); loExpr = c; } else extra.push(c);
          continue;
        }
        if (c.op === ">" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          if (lo === null) { lo = `(${this.emitExpr(c.right)} + 1)`; loExpr = c; } else extra.push(c);
          continue;
        }
        // Upper bounds on v (keep any secondary upper bound in `extra`)
        if (c.op === "<" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          if (hi === null) { hi = `(${this.emitExpr(c.right)} - 1)`; hiExpr = c; } else extra.push(c);
          continue;
        }
        if (c.op === "<=" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          if (hi === null) { hi = this.emitExpr(c.right); hiExpr = c; } else extra.push(c);
          continue;
        }
        if (c.op === ">" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          if (hi === null) { hi = `(${this.emitExpr(c.left)} - 1)`; hiExpr = c; } else extra.push(c);
          continue;
        }
        if (c.op === ">=" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          if (hi === null) { hi = this.emitExpr(c.left); hiExpr = c; } else extra.push(c);
          continue;
        }
        // Shifted upper bounds: v + offset <= hi or v + offset < hi
        if ((c.op === "<=" || c.op === "<") && c.left.kind === "binop" && c.left.op === "+" && !this.mentionsVar(c.right, v)) {
          let offset: TExpr | null = null;
          if (this.isVarNamed(c.left.left, v) && !this.mentionsVar(c.left.right, v)) offset = c.left.right;
          else if (this.isVarNamed(c.left.right, v) && !this.mentionsVar(c.left.left, v)) offset = c.left.left;
          if (offset) {
            if (hi === null) {
              const base = `(${this.emitExpr(c.right)} - ${this.emitExpr(offset)})`;
              hi = c.op === "<=" ? base : `(${base} - 1)`;
              hiExpr = c;
            } else {
              extra.push(c);
            }
            continue;
          }
        }
      }
      extra.push(c);
    }

    if (eqVal !== null) {
      // Preserve any lower/upper bounds that were also part of the conjunction!
      const preserved: TExpr[] = [];
      if (loExpr) preserved.push(loExpr);
      if (hiExpr) preserved.push(hiExpr);
      preserved.push(...extra);
      return { domain: `Set(${eqVal})`, extra: preserved };
    }
    if (lo !== null && hi !== null) {
      return { domain: `${lo}.to(${hi})`, extra };
    }
    // Unused eqExpr kept solely to satisfy symmetry
    void eqExpr;
    return null;
  }

  private emitQuantifier(kind: "forall" | "exists", v: string, body: TExpr): string {
    const qv = safeParamName(v);
    if (kind === "forall" && body.kind === "binop" && body.op === "==>") {
      const dom = this.extractIntDomain(v, body.left);
      if (dom) {
        const rhs = this.withRenames({ [v]: qv }, () => {
          const concl = this.emitExpr(body.right);
          if (dom.extra.length === 0) return concl;
          const extraCond = dom.extra.map(x => `(${this.emitExpr(x)})`).join(" and ");
          return `((${extraCond}) implies (${concl}))`;
        });
        return `${dom.domain}.forall(${qv} => ${rhs})`;
      }
    }
    if (kind === "exists") {
      const dom = this.extractIntDomain(v, body);
      if (dom) {
        const pred = this.withRenames({ [v]: qv }, () => {
          if (dom.extra.length === 0) return "true";
          return dom.extra.map(x => `(${this.emitExpr(x)})`).join(" and ");
        });
        return `${dom.domain}.exists(${qv} => ${pred})`;
      }
    }
    throw new Error(`Cannot lower unbounded quantifier '${kind}(${v}, ...)' to finite Quint domain`);
  }

  private emitExpr(e: TExpr): string {
    if (e.ty.kind === "real") {
      throw new Error("Real-valued expression is not supported in Quint contracts (Quint only supports exact integers)");
    }
    switch (e.kind) {
      case "var":
        return this.lookupVar(e.name);
      case "num":
        if (!Number.isInteger(e.value)) {
          throw new Error(`Non-integer numeric literal '${e.value}' is not supported in Quint contracts`);
        }
        return String(e.value);
      case "bigint":
        return e.value;
      case "bool":
        return e.value ? "true" : "false";
      case "str":
        return JSON.stringify(e.value);
      case "unop": {
        const inner = this.emitExpr(e.expr);
        if (e.op === "!") return `not(${inner})`;
        if (e.op === "-") return `(-${inner})`;
        if (e.op === "+") return inner;
        throw new Error(`Unsupported unary operator '${e.op}' in Quint contract emitter`);
      }
      case "binop": {
        const disc = this.tryEmitDiscriminantTest(e);
        if (disc !== null) return disc;
        if (e.op === "in") {
          const l = this.emitExpr(e.left);
          const r = this.emitExpr(e.right);
          if (e.right.ty.kind === "set") return `${l}.in(${r})`;
          if (e.right.ty.kind === "map") return `${l}.in(${r}.keys())`;
          if (e.right.ty.kind === "array") return `${r}.indices().exists(_idx => (${r}[_idx] == ${l}))`;
          throw new Error(`Unsupported 'in' target type '${e.right.ty.kind}' in Quint contract emitter`);
        }
        const op = QUINT_BINOPS[e.op];
        if (!op) {
          throw new Error(`Unsupported binary operator '${e.op}' in Quint contract emitter`);
        }
        const l = this.emitExpr(e.left);
        const r = this.emitExpr(e.right);
        return `(${l} ${op} ${r})`;
      }
      case "conditional":
        return `(if (${this.emitExpr(e.cond)}) ${this.emitExpr(e.then)} else ${this.emitExpr(e.else)})`;
      case "index":
        return `${this.emitExpr(e.obj)}[${this.emitExpr(e.idx)}]`;
      case "field": {
        const objStr = this.emitExpr(e.obj);
        if (e.field === "length" && e.obj.ty.kind === "array") {
          return `${objStr}.length()`;
        }
        if (e.field === "size" && (e.obj.ty.kind === "set" || e.obj.ty.kind === "map")) {
          return `${objStr}.size()`;
        }
        if (e.obj.ty.kind === "user") {
          const meta = this.unions.get(e.obj.ty.name);
          if (meta && meta.fieldOwners.has(e.field)) {
            return `${meta.decl.name}_${sanitizeIdent(e.field)}(${objStr})`;
          }
        }
        return `${objStr}.${e.field}`;
      }
      case "call": {
        const args = e.args.map(a => this.emitExpr(a)).join(", ");
        if (e.fn.kind === "var") {
          return `${e.fn.name}(${args})`;
        }
        return `${this.emitExpr(e.fn)}(${args})`;
      }
      case "arrayLiteral":
        return `[${e.elems.map(x => this.emitExpr(x)).join(", ")}]`;
      case "record": {
        if (e.ty.kind === "user") {
          const meta = this.unions.get(e.ty.name);
          if (meta) {
            const discField = e.fields.find(f => f.name === meta.discriminant);
            if (discField && discField.value.kind === "str") {
              const ctor = meta.ctorName.get(discField.value.value);
              if (ctor) {
                const rest = e.fields.filter(f => f.name !== meta.discriminant);
                if (rest.length === 0) return ctor;
                const payload = rest.map(f => `${f.name}: ${this.emitExpr(f.value)}`).join(", ");
                return `${ctor}({ ${payload} })`;
              }
            }
          }
        }
        if (e.spread) {
          const baseStr = this.emitExpr(e.spread);
          if (e.fields.length === 0) return baseStr;
          const fields = e.fields.map(f => `${f.name}: ${this.emitExpr(f.value)}`).join(", ");
          return `{ ...${baseStr}, ${fields} }`;
        }
        const fields = e.fields.map(f => `${f.name}: ${this.emitExpr(f.value)}`).join(", ");
        return `{ ${fields} }`;
      }
      case "forall":
        return this.emitQuantifier("forall", e.var, e.body);
      case "exists":
        return this.emitQuantifier("exists", e.var, e.body);
      default:
        throw new Error(`Unsupported expression kind in Quint contract emitter: ${e.kind}`);
    }
  }

  // ── Pure-helper lowering (non-recursive Quint) ─────────────

  /**
   * Pattern 1: Definitional postcondition `\result === E` (where E does not
   * reference `\result` or `fn.name`). Emits a pure Quint def straight from the contract!
   */
  private tryExtractDefinitionalSpec(fn: TFunction): TExpr | null {
    for (const ens of fn.ensures) {
      if (ens.kind === "binop" && (ens.op === "===" || ens.op === "==")) {
        let rhs: TExpr | null = null;
        if (ens.left.kind === "var" && ens.left.name === "\\result") rhs = ens.right;
        else if (ens.right.kind === "var" && ens.right.name === "\\result") rhs = ens.left;
        if (rhs && !this.mentionsVar(rhs, "\\result") && !this.mentionsVar(rhs, fn.name)) {
          return rhs;
        }
      }
    }
    return null;
  }

  /**
   * Rewrite `xs[0]` to `_el` inside an expression tree. Returns `null` if any
   * remaining mention of `xsName` or `fnName` survives (fail-closed soundness).
   */
  private rewriteHeadStrict(e: TExpr, xsName: string, fnName: string): TExpr | null {
    const rewrite = (node: TExpr): TExpr | null => {
      if (node.kind === "index" && this.isVarNamed(node.obj, xsName) && this.isNumLit(node.idx, 0)) {
        return { kind: "var", name: "_el", ty: node.ty };
      }
      if (node.kind === "var") {
        if (node.name === xsName || node.name === fnName) return null;
        return node;
      }
      switch (node.kind) {
        case "num": case "bigint": case "str": case "bool": return node;
        case "binop": {
          const left = rewrite(node.left);
          const right = rewrite(node.right);
          return left && right ? { ...node, left, right } : null;
        }
        case "unop": {
          const expr = rewrite(node.expr);
          return expr ? { ...node, expr } : null;
        }
        case "field": {
          const obj = rewrite(node.obj);
          return obj ? { ...node, obj } : null;
        }
        case "index": {
          const obj = rewrite(node.obj);
          const idx = rewrite(node.idx);
          return obj && idx ? { ...node, obj, idx } : null;
        }
        case "conditional": {
          const cond = rewrite(node.cond);
          const thenE = rewrite(node.then);
          const elseE = rewrite(node.else);
          return cond && thenE && elseE ? { ...node, cond, then: thenE, else: elseE } : null;
        }
        case "call": {
          const fnE = rewrite(node.fn);
          if (!fnE) return null;
          const args: TExpr[] = [];
          for (const a of node.args) {
            const ra = rewrite(a);
            if (!ra) return null;
            args.push(ra);
          }
          return { ...node, fn: fnE, args };
        }
        case "record": {
          const spread = node.spread ? rewrite(node.spread) : null;
          if (node.spread && !spread) return null;
          const fields: { name: string; value: TExpr }[] = [];
          for (const f of node.fields) {
            const rv = rewrite(f.value);
            if (!rv) return null;
            fields.push({ name: f.name, value: rv });
          }
          return { ...node, spread, fields };
        }
        case "arrayLiteral": {
          const elems: TExpr[] = [];
          for (const el of node.elems) {
            const re = rewrite(el);
            if (!re) return null;
            elems.push(re);
          }
          return { ...node, elems };
        }
        default:
          return null;
      }
    };
    return rewrite(e);
  }

  /**
   * Pattern 2: Structural list-sum recursion:
   *   if (xs.length === 0) return base
   *   [const s = xs[0]; const here = ...;]
   *   return term + fn(xs.slice(1), p1, ...)
   * Lowers cleanly to `xs.foldl(base, (_acc, _el) => _acc + term)`.
   */
  private tryEmitStructuralFold(fn: TFunction): string | null {
    if (fn.returnTy.kind !== "int" && fn.returnTy.kind !== "nat") return null;
    if (fn.params.length === 0 || fn.params[0].ty.kind !== "array") return null;
    const xsName = fn.params[0].name;
    const stmts = fn.body;
    if (stmts.length < 2) return null;

    // First stmt: if (xs.length === 0) return <base>
    const s0 = stmts[0];
    if (s0.kind !== "if" || s0.else.length !== 0 || s0.then.length !== 1 || s0.then[0].kind !== "return") return null;
    if (!this.isLengthZeroCheck(s0.cond, xsName)) return null;
    const baseExpr = s0.then[0].value;
    if (this.mentionsVar(baseExpr, xsName) || this.mentionsVar(baseExpr, fn.name)) return null;

    // Collect intermediate `const` lets before final `return`
    const lets: { name: string; init: TExpr }[] = [];
    for (let i = 1; i < stmts.length - 1; i++) {
      const st = stmts[i];
      if (st.kind !== "let" || st.mutable) return null;
      const rewritten = this.rewriteHeadStrict(st.init, xsName, fn.name);
      if (!rewritten) return null;
      lets.push({ name: st.name, init: rewritten });
    }
    const last = stmts[stmts.length - 1];
    if (last.kind !== "return" || last.value.kind !== "binop" || last.value.op !== "+") return null;

    const isExactTailRec = (e: TExpr): boolean =>
      e.kind === "call" &&
      e.fn.kind === "var" &&
      e.fn.name === fn.name &&
      e.args.length === fn.params.length &&
      this.isSlice1(e.args[0], xsName) &&
      this.matchesUnchangedParams(e.args, fn.params, 1);

    let term: TExpr | null = null;
    if (isExactTailRec(last.value.right)) term = last.value.left;
    else if (isExactTailRec(last.value.left)) term = last.value.right;
    if (!term) return null;

    const rewrittenTerm = this.rewriteHeadStrict(term, xsName, fn.name);
    if (!rewrittenTerm) return null;

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);

    try {
      return this.withRenames(paramRenames, () => {
        const baseStr = this.emitExpr(baseExpr);
        const letLines = lets.map(l => `      val ${safeParamName(l.name)} = ${this.emitExpr(l.init)}`);
        const termStr = this.emitExpr(rewrittenTerm);
        const xsParam = safeParamName(xsName);
        if (letLines.length === 0) {
          return `${xsParam}.foldl(${baseStr}, (_acc, _el) => _acc + (${termStr}))`;
        }
        return `${xsParam}.foldl(${baseStr}, (_acc, _el) => {\n${letLines.join("\n")}\n      _acc + (${termStr})\n    })`;
      });
    } catch {
      return null;
    }
  }

  /** Helper: extract `elem` from `[elem] arrayConcat <rhs>` where rhs satisfies predicate. */
  private matchCons(e: TExpr, isTail: (rhs: TExpr) => boolean): TExpr | null {
    if (
      e.kind === "binop" &&
      e.op === "arrayConcat" &&
      e.left.kind === "arrayLiteral" &&
      e.left.elems.length === 1 &&
      isTail(e.right)
    ) {
      return e.left.elems[0];
    }
    return null;
  }

  /**
   * Pattern 3: Repeat-list constructor (`makeFreeSeats`):
   *   if (n === 0) return []
   *   return [elem, ...fn(n - 1)]
   */
  private tryEmitRepeatList(fn: TFunction): string | null {
    if (fn.returnTy.kind !== "array" || fn.params.length !== 1) return null;
    const nName = fn.params[0].name;
    if (fn.params[0].ty.kind !== "int" && fn.params[0].ty.kind !== "nat") return null;
    if (fn.body.length !== 2) return null;
    const [s0, s1] = fn.body;
    if (
      s0.kind !== "if" ||
      s0.else.length !== 0 ||
      s0.then.length !== 1 ||
      s0.then[0].kind !== "return" ||
      s0.then[0].value.kind !== "arrayLiteral" ||
      s0.then[0].value.elems.length !== 0 ||
      !this.isVarZeroCheck(s0.cond, nName)
    ) {
      return null;
    }
    if (s1.kind !== "return") return null;
    const elem = this.matchCons(
      s1.value,
      rhs =>
        rhs.kind === "call" &&
        rhs.fn.kind === "var" &&
        rhs.fn.name === fn.name &&
        rhs.args.length === 1 &&
        this.isSubNum(rhs.args[0], nName, 1),
    );
    if (!elem || this.mentionsVar(elem, nName) || this.mentionsVar(elem, fn.name)) return null;
    const nParam = safeParamName(nName);
    try {
      return `range(0, ${nParam}).foldl([], (_acc, _i) => _acc.append(${this.emitExpr(elem)}))`;
    } catch {
      return null;
    }
  }

  /**
   * Pattern 4: Structural list-map (`confirmSeats`, `releaseSeats`):
   *   if (xs.length === 0) return []
   *   const s = xs[0]; const rest = fn(xs.slice(1), p1, ...)
   *   [if (c) return [e1, ...rest]]*
   *   return [e2, ...rest]
   */
  private tryEmitStructuralListMap(fn: TFunction): string | null {
    if (fn.returnTy.kind !== "array" || fn.params.length === 0 || fn.params[0].ty.kind !== "array") return null;
    const xsName = fn.params[0].name;
    const stmts = fn.body;
    if (stmts.length < 3) return null;
    const s0 = stmts[0];
    if (
      s0.kind !== "if" ||
      s0.else.length !== 0 ||
      s0.then.length !== 1 ||
      s0.then[0].kind !== "return" ||
      s0.then[0].value.kind !== "arrayLiteral" ||
      s0.then[0].value.elems.length !== 0 ||
      !this.isLengthZeroCheck(s0.cond, xsName)
    ) {
      return null;
    }

    let headAlias: string | null = null;
    let restAlias: string | null = null;
    let i = 1;
    while (i < stmts.length && stmts[i].kind === "let") {
      const st = stmts[i] as Extract<TStmt, { kind: "let" }>;
      if (
        headAlias === null &&
        st.init.kind === "index" &&
        this.isVarNamed(st.init.obj, xsName) &&
        this.isNumLit(st.init.idx, 0)
      ) {
        headAlias = st.name;
      } else if (
        restAlias === null &&
        st.init.kind === "call" &&
        st.init.fn.kind === "var" &&
        st.init.fn.name === fn.name &&
        st.init.args.length === fn.params.length &&
        this.isSlice1(st.init.args[0], xsName) &&
        this.matchesUnchangedParams(st.init.args, fn.params, 1)
      ) {
        restAlias = st.name;
      } else {
        return null;
      }
      i++;
    }
    if (!headAlias || !restAlias) return null;

    const isRest = (rhs: TExpr): boolean => this.isVarNamed(rhs, restAlias!);
    const isElementPure = (e: TExpr): boolean =>
      !this.mentionsVar(e, xsName) && !this.mentionsVar(e, restAlias!) && !this.mentionsVar(e, fn.name);

    const branches: { cond: TExpr; elem: TExpr }[] = [];
    while (i < stmts.length - 1) {
      const st = stmts[i];
      if (st.kind !== "if" || st.else.length !== 0 || st.then.length !== 1 || st.then[0].kind !== "return") return null;
      const elem = this.matchCons(st.then[0].value, isRest);
      if (!elem || !isElementPure(st.cond) || !isElementPure(elem)) return null;
      branches.push({ cond: st.cond, elem });
      i++;
    }
    const last = stmts[stmts.length - 1];
    if (last.kind !== "return") return null;
    const defaultElem = this.matchCons(last.value, isRest);
    if (!defaultElem || !isElementPure(defaultElem)) return null;

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    paramRenames[headAlias] = safeParamName(headAlias);

    try {
      return this.withRenames(paramRenames, () => {
        let exprStr = this.emitExpr(defaultElem);
        for (let b = branches.length - 1; b >= 0; b--) {
          exprStr = `(if (${this.emitExpr(branches[b].cond)}) ${this.emitExpr(branches[b].elem)} else ${exprStr})`;
        }
        const xsParam = safeParamName(xsName);
        const elParam = safeParamName(headAlias!);
        return `${xsParam}.foldl([], (_acc, ${elParam}) => _acc.append(${exprStr}))`;
      });
    } catch {
      return null;
    }
  }

  /**
   * Pattern 5: Slice/range update (`holdBlock`):
   *   if (xs.length === 0) return []
   *   if (start === 0) { if (k === 0) return xs; return [newElem, ...fn(xs.slice(1), 0, k - 1, p3...)] }
   *   return [xs[0], ...fn(xs.slice(1), start - 1, k, p3...)]
   */
  private tryEmitSliceUpdate(fn: TFunction): string | null {
    if (fn.returnTy.kind !== "array" || fn.params.length < 3) return null;
    if (fn.params[0].ty.kind !== "array") return null;
    if (fn.params[1].ty.kind !== "int" && fn.params[1].ty.kind !== "nat") return null;
    if (fn.params[2].ty.kind !== "int" && fn.params[2].ty.kind !== "nat") return null;
    const xsName = fn.params[0].name;
    const startName = fn.params[1].name;
    const kName = fn.params[2].name;
    if (fn.body.length !== 3) return null;
    const [s0, s1, s2] = fn.body;

    if (
      s0.kind !== "if" ||
      s0.else.length !== 0 ||
      s0.then.length !== 1 ||
      s0.then[0].kind !== "return" ||
      s0.then[0].value.kind !== "arrayLiteral" ||
      s0.then[0].value.elems.length !== 0 ||
      !this.isLengthZeroCheck(s0.cond, xsName)
    ) return null;

    if (
      s1.kind !== "if" ||
      s1.else.length !== 0 ||
      s1.then.length !== 2 ||
      !this.isVarZeroCheck(s1.cond, startName)
    ) return null;

    const [s1a, s1b] = s1.then;
    if (
      s1a.kind !== "if" ||
      s1a.else.length !== 0 ||
      s1a.then.length !== 1 ||
      s1a.then[0].kind !== "return" ||
      !this.isVarNamed(s1a.then[0].value, xsName) ||
      !this.isVarZeroCheck(s1a.cond, kName)
    ) return null;

    if (s1b.kind !== "return" || s2.kind !== "return") return null;

    const isActiveRec = (rhs: TExpr): boolean =>
      rhs.kind === "call" &&
      rhs.fn.kind === "var" &&
      rhs.fn.name === fn.name &&
      rhs.args.length === fn.params.length &&
      this.isSlice1(rhs.args[0], xsName) &&
      this.isNumLit(rhs.args[1], 0) &&
      this.isSubNum(rhs.args[2], kName, 1) &&
      this.matchesUnchangedParams(rhs.args, fn.params, 3);

    const isSkipRec = (rhs: TExpr): boolean =>
      rhs.kind === "call" &&
      rhs.fn.kind === "var" &&
      rhs.fn.name === fn.name &&
      rhs.args.length === fn.params.length &&
      this.isSlice1(rhs.args[0], xsName) &&
      this.isSubNum(rhs.args[1], startName, 1) &&
      this.isVarNamed(rhs.args[2], kName) &&
      this.matchesUnchangedParams(rhs.args, fn.params, 3);

    const newElem = this.matchCons(s1b.value, isActiveRec);
    const keepElem = this.matchCons(s2.value, isSkipRec);
    if (!newElem || !keepElem) return null;
    if (
      this.mentionsVar(newElem, xsName) ||
      this.mentionsVar(newElem, startName) ||
      this.mentionsVar(newElem, kName) ||
      this.mentionsVar(newElem, fn.name)
    ) {
      return null;
    }
    if (keepElem.kind !== "index" || !this.isVarNamed(keepElem.obj, xsName) || !this.isNumLit(keepElem.idx, 0)) {
      return null;
    }

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    try {
      return this.withRenames(paramRenames, () => {
        const xsP = safeParamName(xsName);
        const stP = safeParamName(startName);
        const kP = safeParamName(kName);
        return `range(0, ${xsP}.length()).foldl([], (_acc, _i) => if (${stP} <= _i and _i < ${stP} + ${kP}) _acc.append(${this.emitExpr(newElem)}) else _acc.append(${xsP}[_i]))`;
      });
    } catch {
      return null;
    }
  }

  /** Try to extract a finite candidate set for `\result` from `fn.ensures`. */
  private extractResultDomain(fn: TFunction): string | null {
    if (fn.returnTy.kind === "bool") return "Set(true, false)";
    if (fn.returnTy.kind !== "int" && fn.returnTy.kind !== "nat") return null;
    // Pass 1: look for a single clause that tightly pins `\result` (e.g. `res == -1 || (0 <= res && res < n)`)
    let fallback: string | null = null;
    for (const ens of fn.ensures) {
      const dom = this.extractIntDomain("\\result", ens);
      if (dom) {
        if (dom.extra.length === 0) return dom.domain;
        if (fallback === null) fallback = dom.domain;
      }
    }
    if (fallback !== null) return fallback;
    // Pass 2: combine separate `//@ ensures` bounds (e.g. `0 <= \result` and `\result <= n`)
    if (fn.ensures.length > 1) {
      const combined = fn.ensures.reduce((acc, e): TExpr => ({
        kind: "binop",
        op: "&&",
        left: acc,
        right: e,
        ty: { kind: "bool" },
      }));
      const dom = this.extractIntDomain("\\result", combined);
      if (dom) return dom.domain;
    }
    return null;
  }

  private emitParams(params: TParam[]): string {
    return params.map(p => `${safeParamName(p.name)}: ${this.emitTy(p.ty)}`).join(", ");
  }

  /** Compute the closure of functions to emit when `options.include` is set. */
  private selectFunctions(): TFunction[] {
    if (!this.options.include || this.options.include.length === 0) {
      return this.mod.functions;
    }
    const byName = new Map(this.mod.functions.map(f => [f.name, f]));
    const wanted = new Set<string>();
    const queue: string[] = [];
    for (const name of this.options.include) {
      if (!byName.has(name)) {
        this.diagnostics.push({
          severity: "error",
          fn: name,
          section: "helper",
          message: `Included function '${name}' does not exist in module`,
        });
        continue;
      }
      if (!wanted.has(name)) {
        wanted.add(name);
        queue.push(name);
      }
    }
    while (queue.length > 0) {
      const cur = byName.get(queue.shift()!)!;
      const refs = new Set<string>();
      for (const r of cur.requires) this.collectLocalCalls(r, refs);
      for (const e of cur.ensures) this.collectLocalCalls(e, refs);
      for (const ref of refs) {
        if (!wanted.has(ref) && byName.has(ref)) {
          wanted.add(ref);
          queue.push(ref);
        }
      }
    }
    return this.mod.functions.filter(f => wanted.has(f.name));
  }

  private emitFunctions(): string[] {
    const out: string[] = [];
    const targetFunctions = this.selectFunctions();

    for (const fn of targetFunctions) {
      const hasContracts = fn.requires.length > 0 || fn.ensures.length > 0;
      const paramRenames: Record<string, string> = {};
      for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);

      let paramSig: string;
      let retTy: string;
      try {
        paramSig = this.emitParams(fn.params);
        retTy = this.emitTy(fn.returnTy);
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err);
        if (hasContracts || this.options.include?.includes(fn.name)) {
          this.diagnostics.push({
            severity: "error",
            fn: fn.name,
            section: "type",
            message: msg,
          });
          out.push(`  // Note: ${fn.name} omitted (${msg})`);
          out.push("");
        }
        continue;
      }
      const paramCall = fn.params.map(p => safeParamName(p.name)).join(", ");

      // 1. Precondition predicate: <fn>_requires
      if (fn.requires.length > 0) {
        try {
          const reqStr = this.withRenames(paramRenames, () =>
            fn.requires.map(r => `(${this.emitExpr(r)})`).join(" and "),
          );
          out.push(`  pure def ${fn.name}_requires(${paramSig}): bool =`);
          out.push(`    ${reqStr}`);
          out.push("");
          this.emittedRequires.push(fn.name);
          this.recordLocalCalls(fn.name, "requires", fn.requires);
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({
            severity: "error",
            fn: fn.name,
            section: "requires",
            message: msg,
          });
          out.push(`  // Note: ${fn.name}_requires omitted (${msg})`);
          out.push("");
        }
      }

      // 2. Pure non-recursive helper (definitional postcondition OR verified structural list fold)
      const defSpec = this.tryExtractDefinitionalSpec(fn);
      if (defSpec) {
        try {
          const bodyStr = this.withRenames(paramRenames, () => this.emitExpr(defSpec));
          out.push(`  pure def ${fn.name}(${paramSig}): ${retTy} =`);
          out.push(`    ${bodyStr}`);
          out.push("");
          this.emittedPureFns.add(fn.name);
          this.recordLocalCalls(fn.name, "helper", [defSpec]);
        } catch {
          // Will be diagnosed cleanly when emitting `<fn>_ensures` below
        }
      } else {
        const foldBody =
          this.tryEmitStructuralFold(fn) ??
          this.tryEmitRepeatList(fn) ??
          this.tryEmitStructuralListMap(fn) ??
          this.tryEmitSliceUpdate(fn);
        if (foldBody) {
          out.push(`  pure def ${fn.name}(${paramSig}): ${retTy} =`);
          out.push(`    ${foldBody}`);
          out.push("");
          this.emittedPureFns.add(fn.name);
        }
      }

      // 3. Postcondition relation: <fn>_ensures(..., res)
      if (fn.ensures.length > 0) {
        const resName = fn.params.some(p => p.name === "res") ? "_res" : "res";
        try {
          const ensStr = this.withRenames({ ...paramRenames, "\\result": resName }, () =>
            fn.ensures.map(e => `(${this.emitExpr(e)})`).join(" and\n    "),
          );
          const ensParams = paramSig ? `${paramSig}, ${resName}: ${retTy}` : `${resName}: ${retTy}`;
          out.push(`  pure def ${fn.name}_ensures(${ensParams}): bool =`);
          out.push(`    ${ensStr}`);
          out.push("");
          this.emittedEnsures.push(fn.name);
          this.recordLocalCalls(fn.name, "ensures", fn.ensures);

          // 4. Bounded contract oracle: <fn>_valid(...) -> Set[retTy]
          const resDomain = this.withRenames(paramRenames, () => this.extractResultDomain(fn));
          if (resDomain) {
            const callWithR = paramCall ? `${paramCall}, _r` : "_r";
            out.push(`  // Nondeterministic oracle: ALL return values permitted by ${fn.name}'s LemmaScript contract`);
            out.push(`  pure def ${fn.name}_valid(${paramSig}): Set[${retTy}] =`);
            out.push(`    ${resDomain}.filter(_r => ${fn.name}_ensures(${callWithR}))`);
            out.push("");
            this.emittedOracles.push(fn.name);

            // If not already emitted as a pure helper, emit a deterministic selector
            // backed by the contract oracle so downstream contracts can reference fn(...)!
            if (!this.emittedPureFns.has(fn.name) && (fn.returnTy.kind === "int" || fn.returnTy.kind === "nat")) {
              out.push(`  // Contract-backed selector (unique when ${fn.name}'s contract is uniquely determining)`);
              out.push(`  pure def ${fn.name}(${paramSig}): ${retTy} =`);
              out.push(`    ${fn.name}_valid(${paramCall}).fold(-1, (_acc, _r) => _r)`);
              out.push("");
              this.emittedPureFns.add(fn.name);
            }
          }
        } catch (err) {
          const msg = err instanceof Error ? err.message : String(err);
          this.diagnostics.push({
            severity: "error",
            fn: fn.name,
            section: "ensures",
            message: msg,
          });
          out.push(`  // Note: ${fn.name}_ensures omitted (${msg})`);
          out.push("");
        }
      }
    }

    // Verify that every local function called by an emitted contract/helper was emitted.
    const reportedMissing = new Set<string>();
    for (const ref of this.emittedLocalRefs) {
      if (!this.emittedPureFns.has(ref.callee)) {
        const key = `${ref.fn}:${ref.section}:${ref.callee}`;
        if (reportedMissing.has(key)) continue;
        reportedMissing.add(key);
        this.diagnostics.push({
          severity: "error",
          fn: ref.fn,
          section: ref.section,
          message: `Contract references local function '${ref.callee}', which has no non-recursive Quint lowering`,
        });
      }
    }

    return out;
  }

  emit(sourceName: string): QuintEmitResult {
    const base = path.basename(sourceName, ".ts");
    const modName = this.options.moduleName ?? `${sanitizeIdent(base)}_contracts`;
    const lines: string[] = [
      `// Generated by LemmaScript (--backend=quint) from ${sourceName}`,
      `// Regenerate with: lsc gen --backend=quint ${sourceName}`,
      `module ${modName} {`,
      "",
      ...this.emitTypeDecls(),
      ...this.emitFunctions(),
      "}",
      "",
    ];
    return {
      code: lines.join("\n"),
      moduleName: modName,
      diagnostics: [...this.diagnostics],
      emitted: {
        types: [...this.emittedTypes],
        helpers: [...this.emittedPureFns],
        requires: [...this.emittedRequires],
        ensures: [...this.emittedEnsures],
        oracles: [...this.emittedOracles],
      },
    };
  }
}

export function emitQuint(mod: TModule, sourceName: string, options: QuintEmitOptions = {}): QuintEmitResult {
  return new QuintEmitter(mod, options).emit(sourceName);
}

export function emitQuintFile(
  mod: TModule,
  sourceName: string,
  optionsOrModuleName?: string | QuintEmitOptions,
): string {
  const options: QuintEmitOptions = typeof optionsOrModuleName === "string"
    ? { moduleName: optionsOrModuleName }
    : (optionsOrModuleName ?? {});
  const result = emitQuint(mod, sourceName, options);
  const strict = options.strict !== false;
  if (strict && result.diagnostics.some(d => d.severity === "error")) {
    throw new QuintEmitError(sourceName, result.diagnostics);
  }
  return result.code;
}
