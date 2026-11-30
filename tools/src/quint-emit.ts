/**
 * Quint contract emitter (`--backend=quint`).
 *
 * Emits a Quint module from LemmaScript's Typed IR (`TModule`):
 *   - Type declarations (records, discriminated unions + tag/field helpers)
 *   - Pure non-recursive helpers lowered from definitional postconditions
 *     (`\result === E`) or structural list-sum folds (`count*`)
 *   - Precondition predicates (`<fn>_requires`) from `//@ requires`
 *   - Postcondition relations (`<fn>_ensures`) from `//@ ensures`
 *   - Bounded nondeterministic contract oracles (`<fn>_valid`) for functions
 *     whose `//@ ensures` pins `\result` into a finite integer/bool domain
 *
 * Because Quint forbids general recursion, this backend deliberately exports
 * the *contracts* (and bounded declarative predicates) rather than imperative
 * or recursive TS function bodies — letting Quint check whether your
 * LemmaScript contracts are strong enough to sustain system-level invariants.
 */

import path from "path";
import type { TExpr, TFunction, TModule, TParam, TStmt, Ty } from "./typedir.js";
import type { TypeDeclInfo, VariantInfo } from "./types.js";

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

function defaultExprForTy(ty: Ty, unions: Map<string, UnionMeta>, records: Map<string, TypeDeclInfo>): string {
  switch (ty.kind) {
    case "bool": return "false";
    case "int":
    case "nat":
    case "real": return "0";
    case "string": return '""';
    case "array": return "[]";
    case "set": return "Set()";
    case "map": return "Map()";
    case "tuple": return `(${ty.elems.map(e => defaultExprForTy(e, unions, records)).join(", ")})`;
    case "user": {
      const u = unions.get(ty.name);
      if (u && u.decl.variants && u.decl.variants.length > 0) {
        const v0 = u.decl.variants[0];
        const ctor = u.ctorName.get(v0.name)!;
        if (v0.fields.length === 0) return ctor;
        const fields = v0.fields.map(f => `${f.name}: ${defaultExprForTy(f.type ?? { kind: "int" }, unions, records)}`).join(", ");
        return `${ctor}({ ${fields} })`;
      }
      const r = records.get(ty.name);
      if (r && r.fields) {
        const fields = r.fields.map(f => `${f.name}: ${defaultExprForTy(f.type ?? { kind: "int" }, unions, records)}`).join(", ");
        return `{ ${fields} }`;
      }
      return "0";
    }
    default: return "0";
  }
}

class QuintEmitter {
  private unions = new Map<string, UnionMeta>();
  private records = new Map<string, TypeDeclInfo>();
  private emittedPureFns = new Set<string>();
  private renameStack: Map<string, string>[] = [];

  constructor(private mod: TModule) {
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
      case "nat":
      case "real": return "int";
      case "string": return "str";
      case "array": return `List[${this.emitTy(ty.elem)}]`;
      case "set": return `Set[${this.emitTy(ty.elem)}]`;
      case "map": return `${this.emitTy(ty.key)} -> ${this.emitTy(ty.value)}`;
      case "tuple": return `(${ty.elems.map(e => this.emitTy(e)).join(", ")})`;
      case "user": return ty.name;
      default: return "int";
    }
  }

  private emitTypeDecls(): string[] {
    const out: string[] = [];
    for (const td of this.mod.typeDecls) {
      if (td.kind === "record" && td.fields) {
        out.push(`  type ${td.name} = {`);
        for (const f of td.fields) {
          out.push(`    ${f.name}: ${this.emitTy(f.type ?? { kind: "int" })},`);
        }
        out.push(`  }`);
        out.push("");
      } else if (td.kind === "discriminated-union" && td.variants) {
        const meta = this.unions.get(td.name)!;
        out.push(`  type ${td.name} =`);
        for (const v of td.variants) {
          const ctor = meta.ctorName.get(v.name)!;
          if (v.fields.length === 0) {
            out.push(`    | ${ctor}`);
          } else {
            const payload = v.fields
              .map(f => `${f.name}: ${this.emitTy(f.type ?? { kind: "int" })}`)
              .join(", ");
            out.push(`    | ${ctor}({ ${payload} })`);
          }
        }
        out.push("");
        // Tag-test predicates: Seat_is_free, Seat_is_held, ...
        for (const v of td.variants) {
          const ctor = meta.ctorName.get(v.name)!;
          const pat = v.fields.length === 0 ? ctor : `${ctor}(_)`;
          out.push(
            `  pure def ${td.name}_is_${sanitizeIdent(v.name)}(x: ${td.name}): bool = match x { | ${pat} => true | _ => false }`,
          );
        }
        // Total field projections across variants carrying that field
        for (const [fname, owners] of meta.fieldOwners) {
          const fty = owners[0].ty;
          const arms = owners.map(o => `| ${o.ctor}(v) => v.${fname}`).join(" ");
          const defVal = defaultExprForTy(fty, this.unions, this.records);
          const needsWild = owners.length < td.variants.length;
          const wild = needsWild ? ` | _ => ${defVal}` : "";
          out.push(
            `  pure def ${td.name}_${sanitizeIdent(fname)}(x: ${td.name}): ${this.emitTy(fty)} = match x { ${arms}${wild} }`,
          );
        }
        out.push("");
      } else if (td.kind === "string-union") {
        out.push(`  type ${td.name} = str`);
        out.push("");
      } else if (td.kind === "alias" && td.aliasOfTy) {
        out.push(`  type ${td.name} = ${this.emitTy(td.aliasOfTy)}`);
        out.push("");
      } else if (td.kind === "opaque") {
        out.push(`  type ${td.name} = int`);
        out.push("");
      }
    }
    return out;
  }

  // ── Expression emission ────────────────────────────────────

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

  /**
   * Extract a finite Quint `Set[int]` domain for variable `v` from a guard formula.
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
      if (d1 && d2 && d1.extra.length === 0 && d2.extra.length === 0) {
        return { domain: `${d1.domain}.union(${d2.domain})`, extra: [] };
      }
      return null;
    }

    const conjuncts = this.splitAnd(guard);
    let lo: string | null = null;
    let hi: string | null = null;
    let eqVal: string | null = null;
    const extra: TExpr[] = [];

    for (const c of conjuncts) {
      if (c.kind === "binop") {
        // v === e or e === v
        if ((c.op === "===" || c.op === "==") && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          eqVal = this.emitExpr(c.right);
          continue;
        }
        if ((c.op === "===" || c.op === "==") && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          eqVal = this.emitExpr(c.left);
          continue;
        }
        // Lower bounds on v
        if (c.op === "<=" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          lo = this.emitExpr(c.left);
          continue;
        }
        if (c.op === "<" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          lo = `(${this.emitExpr(c.left)} + 1)`;
          continue;
        }
        if (c.op === ">=" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          lo = this.emitExpr(c.right);
          continue;
        }
        if (c.op === ">" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          lo = `(${this.emitExpr(c.right)} + 1)`;
          continue;
        }
        // Upper bounds on v
        if (c.op === "<" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          hi = `(${this.emitExpr(c.right)} - 1)`;
          continue;
        }
        if (c.op === "<=" && this.isVarNamed(c.left, v) && !this.mentionsVar(c.right, v)) {
          hi = this.emitExpr(c.right);
          continue;
        }
        if (c.op === ">" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          hi = `(${this.emitExpr(c.left)} - 1)`;
          continue;
        }
        if (c.op === ">=" && this.isVarNamed(c.right, v) && !this.mentionsVar(c.left, v)) {
          hi = this.emitExpr(c.left);
          continue;
        }
        // Shifted upper bounds: v + offset <= hi or v + offset < hi
        if ((c.op === "<=" || c.op === "<") && c.left.kind === "binop" && c.left.op === "+" && !this.mentionsVar(c.right, v)) {
          let offset: TExpr | null = null;
          if (this.isVarNamed(c.left.left, v) && !this.mentionsVar(c.left.right, v)) offset = c.left.right;
          else if (this.isVarNamed(c.left.right, v) && !this.mentionsVar(c.left.left, v)) offset = c.left.left;
          if (offset) {
            const base = `(${this.emitExpr(c.right)} - ${this.emitExpr(offset)})`;
            hi = c.op === "<=" ? base : `(${base} - 1)`;
            continue;
          }
        }
      }
      extra.push(c);
    }

    if (eqVal !== null) {
      return { domain: `Set(${eqVal})`, extra };
    }
    if (lo !== null && hi !== null) {
      return { domain: `${lo}.to(${hi})`, extra };
    }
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
    switch (e.kind) {
      case "var":
        return this.lookupVar(e.name);
      case "num":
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
        return `(${e.op}${inner})`;
      }
      case "binop": {
        const disc = this.tryEmitDiscriminantTest(e);
        if (disc !== null) return disc;
        const l = this.emitExpr(e.left);
        const r = this.emitExpr(e.right);
        const opMap: Record<string, string> = {
          "===": "==",
          "==": "==",
          "!==": "!=",
          "!=": "!=",
          "&&": "and",
          "||": "or",
          "==>": "implies",
        };
        const op = opMap[e.op] ?? e.op;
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
        const fields = e.fields.map(f => `${f.name}: ${this.emitExpr(f.value)}`).join(", ");
        if (e.spread) return `{ ...${this.emitExpr(e.spread)}, ${fields} }`;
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
   * Pattern 2: Structural list-sum recursion:
   *   if (xs.length === 0) return 0
   *   [const s = xs[0]; const here = ...;]
   *   return term + fn(xs.slice(1), ...)
   * Lowers cleanly to `xs.foldl(0, (acc, _el) => acc + term)`!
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
    const baseExpr = s0.then[0].value;
    if (
      s0.cond.kind !== "binop" ||
      (s0.cond.op !== "===" && s0.cond.op !== "==") ||
      s0.cond.left.kind !== "field" ||
      s0.cond.left.field !== "length" ||
      !this.isVarNamed(s0.cond.left.obj, xsName) ||
      s0.cond.right.kind !== "num" ||
      s0.cond.right.value !== 0
    ) {
      return null;
    }

    // Collect intermediate `const` lets before final `return`
    const lets: { name: string; init: TExpr }[] = [];
    for (let i = 1; i < stmts.length - 1; i++) {
      const st = stmts[i];
      if (st.kind !== "let" || st.mutable) return null;
      lets.push({ name: st.name, init: st.init });
    }
    const last = stmts[stmts.length - 1];
    if (last.kind !== "return" || last.value.kind !== "binop" || last.value.op !== "+") return null;

    const isRecCall = (e: TExpr): boolean =>
      e.kind === "call" && e.fn.kind === "var" && e.fn.name === fn.name;

    let term: TExpr | null = null;
    if (isRecCall(last.value.right)) term = last.value.left;
    else if (isRecCall(last.value.left)) term = last.value.right;
    if (!term) return null;

    // Rewrite `xs[0]` to `_el`
    const rewriteHead = (e: TExpr): TExpr => {
      if (e.kind === "index" && this.isVarNamed(e.obj, xsName) && e.idx.kind === "num" && e.idx.value === 0) {
        return { kind: "var", name: "_el", ty: e.ty };
      }
      switch (e.kind) {
        case "binop": return { ...e, left: rewriteHead(e.left), right: rewriteHead(e.right) };
        case "unop": return { ...e, expr: rewriteHead(e.expr) };
        case "field": return { ...e, obj: rewriteHead(e.obj) };
        case "index": return { ...e, obj: rewriteHead(e.obj), idx: rewriteHead(e.idx) };
        case "conditional": return { ...e, cond: rewriteHead(e.cond), then: rewriteHead(e.then), else: rewriteHead(e.else) };
        case "call": return { ...e, fn: rewriteHead(e.fn), args: e.args.map(rewriteHead) };
        default: return e;
      }
    };

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);

    return this.withRenames(paramRenames, () => {
      const baseStr = this.emitExpr(baseExpr);
      const letLines = lets.map(l => `      val ${safeParamName(l.name)} = ${this.emitExpr(rewriteHead(l.init))}`);
      const termStr = this.emitExpr(rewriteHead(term!));
      const xsParam = safeParamName(xsName);
      if (letLines.length === 0) {
        return `${xsParam}.foldl(${baseStr}, (_acc, _el) => _acc + (${termStr}))`;
      }
      return `${xsParam}.foldl(${baseStr}, (_acc, _el) => {\n${letLines.join("\n")}\n      _acc + (${termStr})\n    })`;
    });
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
      s0.cond.kind !== "binop" ||
      (s0.cond.op !== "===" && s0.cond.op !== "==") ||
      !this.isVarNamed(s0.cond.left, nName) ||
      s0.cond.right.kind !== "num" ||
      s0.cond.right.value !== 0
    ) {
      return null;
    }
    if (s1.kind !== "return") return null;
    const elem = this.matchCons(
      s1.value,
      rhs => rhs.kind === "call" && rhs.fn.kind === "var" && rhs.fn.name === fn.name,
    );
    if (!elem || this.mentionsVar(elem, nName)) return null;
    const nParam = safeParamName(nName);
    return `range(0, ${nParam}).foldl([], (_acc, _i) => _acc.append(${this.emitExpr(elem)}))`;
  }

  /**
   * Pattern 4: Structural list-map (`confirmSeats`, `releaseSeats`):
   *   if (xs.length === 0) return []
   *   const s = xs[0]; const rest = fn(xs.slice(1), ...)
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
      s0.cond.kind !== "binop" ||
      (s0.cond.op !== "===" && s0.cond.op !== "==") ||
      s0.cond.left.kind !== "field" ||
      s0.cond.left.field !== "length" ||
      !this.isVarNamed(s0.cond.left.obj, xsName) ||
      s0.cond.right.kind !== "num" ||
      s0.cond.right.value !== 0
    ) {
      return null;
    }

    let headAlias: string | null = null;
    let restAlias: string | null = null;
    let i = 1;
    while (i < stmts.length && stmts[i].kind === "let") {
      const st = stmts[i] as Extract<TStmt, { kind: "let" }>;
      if (st.init.kind === "index" && this.isVarNamed(st.init.obj, xsName) && st.init.idx.kind === "num" && st.init.idx.value === 0) {
        headAlias = st.name;
      } else if (st.init.kind === "call" && st.init.fn.kind === "var" && st.init.fn.name === fn.name) {
        restAlias = st.name;
      } else {
        return null;
      }
      i++;
    }
    if (!headAlias || !restAlias) return null;

    const isRest = (rhs: TExpr): boolean => this.isVarNamed(rhs, restAlias!);
    const branches: { cond: TExpr; elem: TExpr }[] = [];
    while (i < stmts.length - 1) {
      const st = stmts[i];
      if (st.kind !== "if" || st.else.length !== 0 || st.then.length !== 1 || st.then[0].kind !== "return") return null;
      const elem = this.matchCons(st.then[0].value, isRest);
      if (!elem) return null;
      branches.push({ cond: st.cond, elem });
      i++;
    }
    const last = stmts[stmts.length - 1];
    if (last.kind !== "return") return null;
    const defaultElem = this.matchCons(last.value, isRest);
    if (!defaultElem) return null;

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    paramRenames[headAlias] = safeParamName(headAlias);

    return this.withRenames(paramRenames, () => {
      let exprStr = this.emitExpr(defaultElem);
      for (let b = branches.length - 1; b >= 0; b--) {
        exprStr = `(if (${this.emitExpr(branches[b].cond)}) ${this.emitExpr(branches[b].elem)} else ${exprStr})`;
      }
      const xsParam = safeParamName(xsName);
      const elParam = safeParamName(headAlias!);
      return `${xsParam}.foldl([], (_acc, ${elParam}) => _acc.append(${exprStr}))`;
    });
  }

  /**
   * Pattern 5: Slice/range update (`holdBlock`):
   *   if (xs.length === 0) return []
   *   if (start === 0) { if (k === 0) return xs; return [newElem, ...fn(xs.slice(1), 0, k - 1, ...)] }
   *   return [xs[0], ...fn(xs.slice(1), start - 1, k, ...)]
   */
  private tryEmitSliceUpdate(fn: TFunction): string | null {
    if (fn.returnTy.kind !== "array" || fn.params.length < 3) return null;
    if (fn.params[0].ty.kind !== "array") return null;
    const xsName = fn.params[0].name;
    const startName = fn.params[1].name;
    const kName = fn.params[2].name;
    if (fn.body.length !== 3) return null;
    const [s0, s1, s2] = fn.body;

    if (
      s0.kind !== "if" || s0.then.length !== 1 || s0.then[0].kind !== "return" ||
      s0.then[0].value.kind !== "arrayLiteral" || s0.then[0].value.elems.length !== 0
    ) return null;

    if (
      s1.kind !== "if" || s1.else.length !== 0 || s1.then.length !== 2 ||
      s1.cond.kind !== "binop" || (s1.cond.op !== "===" && s1.cond.op !== "==") ||
      !this.isVarNamed(s1.cond.left, startName) || s1.cond.right.kind !== "num" || s1.cond.right.value !== 0
    ) return null;

    const [s1a, s1b] = s1.then;
    if (
      s1a.kind !== "if" || s1a.then.length !== 1 || s1a.then[0].kind !== "return" ||
      !this.isVarNamed(s1a.then[0].value, xsName) ||
      s1a.cond.kind !== "binop" || (s1a.cond.op !== "===" && s1a.cond.op !== "==") ||
      !this.isVarNamed(s1a.cond.left, kName) || s1a.cond.right.kind !== "num" || s1a.cond.right.value !== 0
    ) return null;

    if (s1b.kind !== "return" || s2.kind !== "return") return null;
    const isRec = (rhs: TExpr) => rhs.kind === "call" && rhs.fn.kind === "var" && rhs.fn.name === fn.name;
    const newElem = this.matchCons(s1b.value, isRec);
    const keepElem = this.matchCons(s2.value, isRec);
    if (!newElem || !keepElem) return null;
    if (keepElem.kind !== "index" || !this.isVarNamed(keepElem.obj, xsName) || keepElem.idx.kind !== "num" || keepElem.idx.value !== 0) {
      return null;
    }

    const paramRenames: Record<string, string> = {};
    for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
    return this.withRenames(paramRenames, () => {
      const xsP = safeParamName(xsName);
      const stP = safeParamName(startName);
      const kP = safeParamName(kName);
      return `range(0, ${xsP}.length()).foldl([], (_acc, _i) => if (${stP} <= _i and _i < ${stP} + ${kP}) _acc.append(${this.emitExpr(newElem)}) else _acc.append(${xsP}[_i]))`;
    });
  }

  /** Try to extract a finite candidate set for `\result` from `fn.ensures`. */
  private extractResultDomain(fn: TFunction): string | null {
    if (fn.returnTy.kind === "bool") return "Set(true, false)";
    if (fn.returnTy.kind !== "int" && fn.returnTy.kind !== "nat") return null;
    for (const ens of fn.ensures) {
      const dom = this.extractIntDomain("\\result", ens);
      if (dom && dom.extra.length === 0) {
        return dom.domain;
      }
    }
    return null;
  }

  private emitParams(params: TParam[]): string {
    return params.map(p => `${safeParamName(p.name)}: ${this.emitTy(p.ty)}`).join(", ");
  }

  private emitFunctions(): string[] {
    const out: string[] = [];

    for (const fn of this.mod.functions) {
      const paramRenames: Record<string, string> = {};
      for (const p of fn.params) paramRenames[p.name] = safeParamName(p.name);
      const paramSig = this.emitParams(fn.params);
      const paramCall = fn.params.map(p => safeParamName(p.name)).join(", ");
      const retTy = this.emitTy(fn.returnTy);

      // Skip helper recursion if it's unreferenced & can't emit cleanly; try every function
      // 1. Precondition predicate: <fn>_requires
      if (fn.requires.length > 0) {
        try {
          const reqStr = this.withRenames(paramRenames, () =>
            fn.requires.map(r => `(${this.emitExpr(r)})`).join(" and "),
          );
          out.push(`  pure def ${fn.name}_requires(${paramSig}): bool =`);
          out.push(`    ${reqStr}`);
          out.push("");
        } catch {
          // Leave a clear comment if a precondition uses an unsupported construct
          out.push(`  // Note: ${fn.name}_requires omitted (contains construct outside finite Quint subset)`);
          out.push("");
        }
      }

      // 2. Pure non-recursive helper (definitional postcondition OR structural list fold)
      const defSpec = this.tryExtractDefinitionalSpec(fn);
      if (defSpec) {
        try {
          const bodyStr = this.withRenames(paramRenames, () => this.emitExpr(defSpec));
          out.push(`  pure def ${fn.name}(${paramSig}): ${retTy} =`);
          out.push(`    ${bodyStr}`);
          out.push("");
          this.emittedPureFns.add(fn.name);
        } catch {
          // fall through to ensures relation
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

      // 3. Postcondition relation: <fn>_ensures(..., _result)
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

          // 4. Bounded contract oracle: <fn>_valid(...) -> Set[retTy]
          const resDomain = this.withRenames(paramRenames, () => this.extractResultDomain(fn));
          if (resDomain) {
            const callWithR = paramCall ? `${paramCall}, _r` : "_r";
            out.push(`  // Nondeterministic oracle: ALL return values permitted by ${fn.name}'s LemmaScript contract`);
            out.push(`  pure def ${fn.name}_valid(${paramSig}): Set[${retTy}] =`);
            out.push(`    ${resDomain}.filter(_r => ${fn.name}_ensures(${callWithR}))`);
            out.push("");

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
          out.push(`  // Note: ${fn.name}_ensures omitted (${msg})`);
          out.push("");
        }
      }
    }

    return out;
  }

  emit(sourceName: string, moduleName?: string): string {
    const base = path.basename(sourceName, ".ts");
    const modName = moduleName ?? `${sanitizeIdent(base)}_contracts`;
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
    return lines.join("\n");
  }
}

export function emitQuintFile(mod: TModule, sourceName: string, moduleName?: string): string {
  return new QuintEmitter(mod).emit(sourceName, moduleName);
}
