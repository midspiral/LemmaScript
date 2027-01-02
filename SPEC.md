# LemmaScript — Implementation Specification

**Version:** 0.6.28
**Date:** January 2027

Backend-specific details:
- [SPEC_LEAN.md](SPEC_LEAN.md) — Lean backend (Velvet 2, four-file scheme, proof workflow)
- [SPEC_DAFNY.md](SPEC_DAFNY.md) — Dafny backend (two-file scheme, regen workflow)

For modeling assumptions and trust boundaries, see [MODEL.md](MODEL.md).

---

## 1. Overview

LemmaScript is a verification toolchain for TypeScript. The user writes TypeScript with `//@ ` specification annotations. The toolchain generates formal verification artifacts; a backend prover (Lean or Dafny) checks them.

The toolchain has two components:
1. **`lsc` CLI** (Node.js) — parses TS, generates verification artifacts for the selected backend
2. **Backend-specific libraries** — Lean: LemmaScript Lean library (re-exports Velvet 2 and supporting Mathlib imports). Dafny: helper preambles auto-injected.

---

## 2. The `//@ ` Annotation Language

### 2.1 Annotation Kinds

Annotations are TypeScript comments of the form `//@ <keyword> <expression>`.

| Keyword | Placement | Meaning |
|---------|-----------|---------|
| `backend` | Top of file | Restrict file to a specific backend (see §2.6) |
| `guarded` | Top of file | Select file for the `lemmascript-guard` manifest sweep; accepted by the compiler without changing the verification model |
| `option <key> <value>` | Top of file | Override an eligible `lemmascript.json` option for this file (see §7.6) |
| `safe-slice` | Top of file | Legacy alias for `option safe-slice true` (see §2.7) |
| `verify` | Before first statement of function/method body | Mark function for verification (see §2.5) |
| `requires` | Before first statement of function body | Precondition |
| `ensures` | Before first statement of function body | Postcondition (`\result` refers to return value) |
| `contract` | Before first statement of function body | Natural-language description of intent — prover-ignored; surfaced by `lsc extract` for vetting against the formal `requires`/`ensures` (see §2.13) |
| `invariant` | Before first statement of loop body | Loop invariant |
| `decreases` | Before first statement of loop or function body | Termination metric |
| `done_with` | Before first statement of loop body | Post-loop condition (see §5.2) |
| `type` | Before first statement of function body | Type override for a variable (see §2.4) |
| `ghost let x = e` | Inside a block, or trailing on a non-terminating statement | Ghost variable (proof-only, not runtime). See §2.3. |
| `ghost x = e` | Inside a block, or trailing on a non-terminating statement | Ghost variable reassignment. |
| `assert e` | Inside a block, or trailing on a non-terminating statement | Assertion (`assertGadget` in Lean, `assert` in Dafny). |
| `assume e` | Inside a block, or trailing on a non-terminating statement | Trusted assumption — emits `assume e;` in Dafny. Dafny backend only. See §2.3. |
| `pure` | Before function declaration | Force function to be pure — required to call from another function's `requires`/`ensures`. Dafny: `function by method` if body can't auto-convert (see §5.1). |
| `inline-ensures` | Before or inside pure function | Emit `//@ ensures` as checked `ensures` clauses on the Dafny `function` declaration (omitting `<fn>_ensures`), overriding `pure-ensures: lemma`. Dafny only; rejected on `//@ extern` or impure methods. |
| `lemma-ensures` | Before or inside pure function | Emit `//@ ensures` as a companion `<fn>_ensures` lemma, overriding `pure-ensures: inline`. Dafny only; rejected on `//@ extern` or impure methods. |
| `havoc` | Before a variable declaration | Nondeterministic value — skip init expression (see §2.9). |
| `havoc <key>` | Before a variable declaration | Nondeterministic subexpression — replace calls matching `<key>` (see §2.10). |
| `declare-type N { f: T, ... }` | Before any statement | Declare a record type for cross-file types (see §2.5). |
| `extern` | Before function declaration | Treat function as a body-less axiom — extract signature only, skip body (see §2.11). `//@ extern NS.method` registers it under a dotted name. |
| `impure` | Alongside `extern`, or on a cross-file source declaration | Model each call with an independent arbitrary result instead of a deterministic function (see §2.9–2.11). Dafny only. |
| `autohavoc` | File-level, or before a `//@ verify` function | Abstract every unmodellable expression to a nondeterministic value, so verification rests only on declared contracts (see §2.12). Dafny only. |
| `skip` | Before a statement or top-level value declaration | Omit it from the verification model (for side-effect-only code or an intentionally unsupported declaration). |

`lsc` reports a `//@` comment it does not read: a malformed one, an unknown keyword, a `requires`, `ensures`, `contract`, `invariant`, `decreases`, `done_with`, `type`, `assert`, `assume`, or `ghost` placed where nothing takes it, or a leading-only directive placed trailing on a code line. Placement is not checked inside declarations left out on purpose (unselected, `extern` or `skip`), and TypeScript's own `//@ts-…` comments are left alone. The `unread-annotations` option (§7.6) sets what a report does: `warn`, the default, prints `warning: <file>:<line>: …` to stderr and continues; `error` stops `lsc`; `off` skips the check. `<file>` is relative to the current directory.

### 2.2 Spec Expression Grammar

At top level, `//@ skip` may precede a function, class, or `const` declaration;
the declaration is omitted entirely. Use `//@ extern` instead when verified
callers still need its signature and contract. Extraction or emission failure
for a selected declaration is fatal; `lsc` does not implicitly skip it.

The expression language is a subset of TypeScript with verification extensions.

```
expr     := iff
iff      := implies ('<==>' iff)?        // right-associative; binds loosest
implies  := or ('==>' implies)?          // right-associative
or       := and ('||' and)*
and      := compare ('&&' compare)*
compare  := add (cmpOp add)?
cmpOp    := '===' | '!==' | '==' | '!=' | '>=' | '<=' | '>' | '<' | 'in'
add      := mul (('+' | '-') mul)*
mul      := unary (('*' | '/' | '%') unary)*
unary    := '!' unary | '-' unary | postfix
postfix  := atom ('.' ident | '[' expr ']' | '(' args ')')*
atom     := NUMBER | BIGINT | STRING | IDENT | 'true' | 'false' | 'null' | 'undefined' | '\result'
          | 'forall' '(' binder (',' binder)* ',' expr ')'
          | 'exists' '(' binder (',' binder)* ',' expr ')'
          | 'perm' '(' expr ',' expr ')'        // permutation predicate (spec-only; Dafny backend)
          | '(' expr ')'
          | '[' (expr ',')* expr? ']'
          | '{' (IDENT ':' expr ',')* IDENT ':' expr '}'
binder   := IDENT (':' TYPE)?
TYPE     := IDENT                             // 'nat', 'int', 'string', user types
```

`NUMBER` includes decimal integers and fractions (`12`, `0.6`, `.5`, `1.`),
exponent notation (`1.2e-3`), hexadecimal, binary, and octal integers, and
numeric separators. Non-integral numeric literals resolve as `real`. `BIGINT`
is described in §6.1.1.

**`\result`** refers to the function's return value (following Frama-C/ACSL convention). It is only valid in `ensures` annotations. The `\` prefix distinguishes it from any TS variable named `result`.

**`forall(k, P)`** accepts an optional explicit type annotation, which may be **any** type — `forall(k: nat, …)`, `forall(s: string, …)`, `forall(x: MyType, …)`. When `k` is unannotated, its type is inferred: if `k` is used as a collection key or element (e.g., `k in arr`, `map.has(k)`, `set.has(k)`, `arr.includes(k)`) → the collection's key/element type; otherwise `Int`/`int`. Multiple comma-separated binders (`forall(r: int, u: int, P)`) are shorthand for directly adjacent nested quantifiers (`forall(r: int, forall(u: int, P))`); duplicate names within one binder list are rejected. In Dafny, directly adjacent same-kind quantifiers collapse into a single joint quantifier (`forall r: int, u: int :: …`), allowing multi-argument terms like `cell(n, r, u)` to act as a joint trigger without `{:trigger}` attributes — prefer `forall(r: int, u: int, guard1 && guard2 ==> body)` over `forall(r: int, guard1 ==> forall(u: int, guard2 ==> body))`, where the intervening guard prevents merging and can produce missing-trigger warnings. Same for `exists`.

**`perm(a, b)`** is a spec-only predicate holding iff arrays `a` and `b` are reorderings of each other (equal as multisets); both must be arrays of the same equality-supporting element type. It has no runtime counterpart, so it is rejected outside `//@` annotations. It lowers to Dafny's `multiset(a) == multiset(b)` (a transparent `Perm<T(==)>` predicate, so companion `.dfy` proofs can reason with `multiset` directly). **Dafny backend only** (`//@ backend dafny`). Canonical use: lifting a count's concatenation-homomorphism to permutation invariance. See [`examples/perm.ts`](examples/perm.ts).

### 2.3 Ghost Variables and Assertions

Ghost annotations introduce proof-only state that does not exist at runtime:

```typescript
//@ ghost let enqueued = new Set<string>()   // ghost variable declaration
//@ ghost enqueued = enqueued.add(id)        // ghost assignment
//@ assert !enqueued.has(id)                 // assertion
```

Ghost `let` declarations become mutable bindings in both backends (since they are typically reassigned). Ghost assignments become regular assignments. Assertions become `assertGadget` in Lean and `assert` in Dafny.

The init expression in `ghost let` supports `new Set<T>()` and `new Map<K,V>()` constructors, as well as any spec expression. An optional type annotation is supported: `//@ ghost let x: type = expr`.

**`//@ assume P`** is the trusted form of `//@ assert P` — emits `assume P;` in Dafny, not supported in the Lean backend. Canonical use is to constrain a `//@ havoc`'d value (see §2.10) inline in TS instead of post-hoc in the generated `.dfy` file.

### 2.4 Type Annotations

`lsc` reads TS types from ts-morph and maps them to the backend's type system. For `number` variables, the default mapping is `Int`/`int`. The `type` annotation overrides this to `Nat`/`nat`:

```
//@ type <varname> nat
```

Use `nat` for non-negative loop counters and array indices.

**Scoping and sibling reuse:** A function-level `//@ type <varname> <ty>` applies to the binding of `<varname>` that keeps its source name and to non-shadowing bindings in disjoint sibling scopes (such as sequential `for (let i = 0; ...)` loops or sibling blocks, including locals renamed to avoid a lowering collision or a module/global name clash). It does **not** carry onto bindings that lexically shadow a parameter or enclosing local (including an inner `for (let i = ...)` in a block that also declares an outer `let i`, regardless of source order), onto callback parameters, or onto `for...in` key bindings (which always resolve as `string`). To share one `//@ type` override across multiple loops, declare each loop's counter in a disjoint sibling scope (or use distinct names).

For generic functions that compare values with `===`, the Dafny backend needs an equality constraint on the type parameter. Annotate with:

```
//@ type T (==)
```

Example:
```typescript
export function linearSearch<T>(s: T[], x: T): number {
  //@ type T (==)
  let i = 0
  while (i < s.length) {
    if (s[i] === x) return i
    i = i + 1
  }
  return -1
}
```

This emits `method linearSearch<T(==)>(...)` in Dafny. Without it, Dafny rejects `==` on values of unconstrained type `T`.

Note: `arr.includes(x)` and `arr.indexOf(x)` are supported natively — no manual helpers needed. The compiler emits `(x in arr)` and `SeqIndexOf(arr, x)` respectively.

User-defined types (string literal unions, discriminated unions) are generated automatically with the same name as the TS type. No annotation needed or supported for these.

String-literal union members become datatype constructors. LemmaScript's Dafny backend sanitizes punctuation while caching names by the original literals, appending primes (`'`) when different literals would otherwise produce the same name. Operator literals such as `"==" | "!="` therefore work directly (see [`examples/operatorUnion.ts`](examples/operatorUnion.ts)).

When a variable is Nat-typed:
- Lean: `arr[i]!` instead of `arr[i.toNat]!`
- Dafny: no difference (Dafny handles `nat` natively)
- Ghost function calls pass the variable directly

Type aliases can be overridden with a leading `//@ type <ty>` annotation. For example, choose `nat` for a union of nonnegative numeric literals:

```typescript
//@ type nat
export type PresetMinutes = 5 | 15 | 30 | 45 | 60;
```

emits `type PresetMinutes = nat`. Any reference to `PresetMinutes` (parameters, fields, `PresetMinutes[]`) then resolves through the alias.

Interface fields and class properties can also be overridden with a trailing annotation on the same line:

```typescript
export interface Model {
  memberCount: number; //@ type nat
  expenses: Expense[];
}
```

Class properties remain present in the verification model. A trailing `//@ type unknown` makes an irrelevant field opaque without extracting its original type's dependencies; accesses that require that hidden structure still need a suitable model. A named override can refer to a local `//@ declare-type` projection. Type overrides are trusted: the compiler does not check correspondence with the original TypeScript type. The projection must preserve the observations and mutations used by the selected code, including any relevant aliasing or identity.

### 2.5 Type Declarations: `//@ declare-type`

When imported types can't be resolved by ts-morph (e.g., in monorepos with bundler module resolution), declare them manually:

```typescript
//@ declare-type Box { x: number, y: number, x2: number, y2: number }
//@ declare-type Rect { x: number, y: number, width: number, height: number }
```

Each `declare-type` generates a Dafny `datatype` (or Lean `structure`) with the given fields. Fields separate on `,` or `;` (TS object types accept either). Field types use TS syntax (`number`, `string`, `boolean`, `T[]`, etc.) and are mapped through the standard type rules (§6.1).

Place `declare-type` annotations before the first function that uses the type. They can appear as leading comments on any statement. `declare-type` takes precedence over any type/interface of the same name in the source file, and is never filtered out by brownfield mode.

An **alias form** `//@ declare-type Name = TsType` declares `Name` as an alias for a TS type expression (e.g., `Ruleset = Rule[]`). Dotted references like `Namespace.Name` resolve via last-segment fallback, so `//@ declare-type Info { ... }` matches a reference to `Agent.Info`. Aliases whose target is structural (array/map/set/optional/another user type) are expanded at use sites; primitive-targeted aliases (`type TaskId = number`) stay nominal so the generated Dafny preserves the alias name.

### 2.6 Selective Verification: `//@ verify`

By default, `lsc` extracts and verifies every function in the file. In brownfield codebases where most functions are outside the supported fragment, add `//@ verify` to opt in individual functions:

```typescript
function isEmptyResult(result: string): boolean {
  //@ verify
  //@ ensures result.trim() === '' ==> \result === true
  if (!result) return true;
  const trimmed = result.trim();
  // ...
}
```

**Behavior:** If any function in the file has `//@ verify`, `lsc` switches to selective mode and only extracts functions marked with `//@ verify`. Functions without it are silently skipped. Type declarations, interface declarations, and module-level `const` declarations are always extracted (they may be needed by verified functions).

If no function in the file has `//@ verify`, all functions are extracted as before. This keeps existing LemmaScript projects (where every function is in-fragment) working without changes.

### 2.7 Backend Restriction: `//@ backend`

A file-level directive that restricts the file to a specific backend:

```typescript
//@ backend dafny
```

When `lsc` runs with a different backend (e.g., `--backend=lean`), the file is silently skipped. This is used for features only supported in one backend, such as class methods (Dafny only).

The `safe-slice` option selects JS-clamping semantics for array and string `.slice(lo, hi)` and `.slice(lo)`: the emitted Dafny goes through a `SafeSlice` helper that clamps both bounds to `[0, |s|]` rather than producing a direct `s[lo..hi]` (which Dafny requires `0 <= lo <= hi <= |s|`). The one-argument form passes `|s|` as `hi`, and the zero-argument form returns `s` unchanged. It is off by default and can be enabled project-wide in `lemmascript.json` or per file with `//@ option safe-slice true`. The older top-of-file `//@ safe-slice` spelling remains an alias. A file can override a project default with `//@ option safe-slice false` when its bounds are proved.

### 2.8 Classes

Class methods can be verified with `//@ verify`. The class fields become Dafny class fields, and `this.field` references work directly.

```typescript
export class Counter {
  private count: number;
  private max: number;

  increment(): number {
    //@ verify
    //@ requires this.count < this.max
    //@ ensures this.count <= this.max
    const old = this.count;
    this.count = this.count + 1;
    return old;
  }
}
```

generates (Dafny):

```dafny
class Counter {
  var count: int
  var max: int

  method increment() returns (res: int)
    requires (this.count < this.max)
    ensures (this.count <= this.max)
  {
    var old_ := this.count;
    this.count := (this.count + 1);
    return old_;
  }
}
```

Selected methods participate in type and constant dependency discovery, including their signatures, bodies, specifications, and modeled class fields. Unselected methods remain outside verification; all class properties are retained, with the field type overrides from §2.4 available for irrelevant or projected state.

**`modifies this` / `reads this`:** Not generated automatically. Add as proof-level additions in the `.dfy` file. Dafny will report an error if they're missing.

**Array-field mutation — length-preservation ensures:** When a method mutates an array-typed field via `this.arr[i] = v` (desugared to `this.arr = this.arr.with(i, v)`, emitted in Dafny as `this.arr := this.arr[i := v]`), `ensures` clauses that index into the field (e.g., `ensures this.arr[i] == v`) will fail Dafny's index-range check, because Dafny cannot automatically prove that the length was preserved across the modification. Add `ensures |this.arr| == old(|this.arr|)` to the `.dfy` file for each array field mutated this way. (An automated emission is not yet supported.)

**`old()` in ensures:** For mutating methods, `this.field` in `ensures` refers to the post-state. Use `old(this.field)` in the `.dfy` file to refer to the pre-state. (A `//@ old` spec expression is not yet supported.)

**Lean:** Class support is Dafny-only. Use `//@ backend dafny` on files with classes.

### 2.9 Cross-File Calls

A call to a symbol declared in another `.ts` file (resolved via ts-morph) is emitted by default as `function {:axiom} <flat>(...): T` — opaque, uninterpreted, deterministic, and extensional. Any `//@ requires` / `//@ ensures` on the source declaration are lifted onto the axiom so callers reason against the same contract the source verified; the lift is transitive through nested cross-file references. Only symbols *actually called* are externed; `.d.ts` declarations are skipped (covered by built-in dispatch, §3.8). No annotation is required. A project's `extern-default: impure` changes unmarked externs to the method model described next; `//@ pure` on the source declaration restores deterministic behavior for one extern.

Mark an effectful or nondeterministic source declaration `//@ impure` to emit its auto-extern as a body-less Dafny `method {:axiom}` instead. Every invocation then receives an independent arbitrary result satisfying that invocation's lifted contract, so two calls with equal arguments are not assumed equal. An impure call makes its caller a method and cannot appear in a specification or lambda. This models call-varying results, not shared heap effects; it is Dafny-only.

### 2.10 Havoc: `//@ havoc`

Marks a variable declaration *or assignment* as nondeterministic — the RHS
expression is discarded and the target receives an arbitrary value of its
declared type:

```typescript
//@ havoc
const cleaned = text.replace(/[^a-z]/g, '');
// later in the same scope
//@ havoc
cleaned = cleaned.replace(/\s+/g, ' ');
```

generates (Dafny):

```dafny
var cleaned: string := *;
cleaned := *;
```

For assignments, the type is taken from the LHS variable (already declared);
`//@ havoc : Type` may still override. Only plain `x = e` is supported —
compound assigns (`x += e`), element assigns (`arr[i] = v`), and `x++` fall
through to normal extraction.

The verifier makes no assumptions about `cleaned`'s value. Code after the
havoc is verified for ALL possible values of the havoced variable.

#### Subexpression havoc: `//@ havoc <key>`

When a key is given, only calls whose function or method name matches the
key are replaced with a nondeterministic value. The rest of the expression
is preserved:

```typescript
//@ havoc encrypt
const msg = sign(encrypt(data, key), cert);
```

generates (Dafny):

```dafny
var _t0: EncryptedData := *;
var msg := sign(_t0, cert);
```

The `encrypt(...)` call is replaced with `*` (lifted to its own variable
since Dafny's `*` only appears in declaration/assignment positions), while
`sign(...)` is preserved and verified normally.

**Use case:** When a variable is initialized by an expression outside the
LS fragment (regex, JSON.parse, crypto, etc.), `//@ havoc` lets you skip
the unsupported expression while still verifying the logic that uses the
result. Properties that hold regardless of the havoced value are proved
sound.

**Backend support:** Havoc is supported in the Dafny backend only.

**Purity:** Functions containing havoced variables are classified as impure and emitted as Dafny `method`s (not `function`s), since Dafny's `*` is only valid in methods.

**Destructuring:** `//@ havoc` on a destructured declaration emits each named binding as a separate havoced variable. Types are inferred from the RHS when possible.

**Typed havoc:** `//@ havoc : Type` overrides the inferred type. For destructuring with multiple bindings, provide comma-separated types:

```typescript
//@ havoc : string, unknown
const { id: oldEdgeId, ...rest } = oldEdge;
// → var oldEdgeId: string := *;
// → var rest: int := *;
```

For single variables, `//@ havoc : EdgeBase | undefined` produces `Option<EdgeBase>`:

```typescript
//@ havoc : EdgeBase | undefined
const foundEdge = edges.find((e) => e.id === oldEdge.id) as EdgeType;
// → var foundEdge: Option<EdgeBase> := *;
```

**Axioms:** To constrain a havoced variable (e.g., `|cleaned| <= |text|`),
add a `//@ assume` immediately after the `//@ havoc` declaration. The
assume flows through to `.dfy.gen` and survives `lsc regen`.

### 2.11 Same-File Extern: `//@ extern`

Mark a function declaration as an opaque axiom — signature (with any `//@ requires` / `//@ ensures`) is extracted, body is skipped:

```typescript
//@ extern
export function match(str: string, pattern: string): boolean { ... }  // regex, out of model
```

→ Dafny: `function {:axiom} match_(str: string, pattern: string): bool`

Same machinery as cross-file auto-extern (§2.9): registered in the same externs map, lifted contract, name-escaped at emission so Dafny-keyword collisions (`match` → `match_`) resolve consistently. The difference from auto-extern is the trigger — cross-file fires automatically, in-file requires the explicit annotation.

**Use case:** the function is outside LS's model (regex, IO, parser) but callers should still verify *parametric over its behavior*. The axiom is deterministic and extensional, so proofs that depend on `f(x) == f(x)` go through. Unlike `//@ havoc`, which is nondeterministic at each call site and defeats determinism-dependent proofs.

For an extern whose result may vary between calls, add a separate `//@ impure` line next to `//@ extern`, or set `extern-default: impure` in `lemmascript.json`. Dafny emits `method {:axiom} ... returns (res: T)` and applies any `requires`/`ensures` per invocation. Cross-file auto-externs use the same effective default and inherit `//@ pure` / `//@ impure` overrides from their source declaration (§2.9); writing both markers is an error.

In brownfield `//@ verify` mode (§2.6), `//@ extern` declarations are still extracted as externs; only their bodies are skipped.

Bare-name deterministic `//@ extern` calls are classified as pure (since they emit as `function {:axiom}`), so they are not lifted out of enclosing expressions by the method-call-lifting pass (§3.6). This means a deterministic bare-name extern call can appear inside a lambda body without producing a multi-statement lambda. Dotted deterministic externs (cross-file `NS.method` calls) go through a separate dispatch and are also pure. Impure extern calls are lifted and therefore cannot occur inside a lambda.

**Dotted name.** Write `//@ extern fs.readFileSync` to give the extern a dotted name. A real `fs.readFileSync(...)` call in the code then resolves to this extern (§2.9) and is checked against its contract — so you can contract a library function directly, without writing a wrapper. Use a body-less `declare function` to carry the signature and the `//@ requires`/`//@ ensures`. (A function defined in the current file always wins over a same-named one in another file.)

### 2.12 Auto-havoc: `//@ autohavoc`

To verify a function, LemmaScript translates its whole body to the backend. That fails when the body mixes the property you care about (say, a path-traversal guard) with code that is out of model: framework I/O (`res.status()`, `req.query`), parsing (`JSON.parse`), env access (`process.env.X ?? y`), `uuidv4()`, anonymous object literals.

`//@ autohavoc` makes such a function verifiable by replacing each out-of-model expression with an arbitrary value of its type (a `//@ havoc`, §2.10). The verifier then assumes nothing about those values and checks only what remains — the control flow and the contracts of the functions called. So it proves the property while ignoring the surrounding plumbing. It is the complement of `//@ extern` (§2.11): `extern` gives an out-of-model function a contract to reason *against*; `autohavoc` discards out-of-model code *entirely*.

Enable it file-wide (a `//@ autohavoc` line at column 0) or on one function (next to its `//@ verify`). Dafny only (havoc is Dafny-only).

```typescript
app.get("/x", async (req, res) => {
  //@ verify
  //@ autohavoc
  const id: string = req.query.id;                       // out of model → arbitrary string
  const filePath = "./data/" + id + ".json";
  if (!validPath(filePath)) return res.status(400);      // guard: kept and checked
  return res.status(200).send(readFileSafe(filePath));   // readFileSafe contracted; its requires checked
});
```

Here `req.query.id` and the `res.status(...).send(...)` calls are havoc'd away; the one thing verified is that `validPath` guards the contracted `readFileSafe` call.

Three properties make this safe and useful:

- **It cannot hide a failure.** Havoc over-approximates — the verifier considers *every* value an abstracted expression could take — so a proof can only *fail* under autohavoc, never spuriously pass. (The pass only havocs; it never `assume`s.)
- **Contracts are still enforced.** A call to a function or extern with a `//@ requires` (a *sink*) is never discarded, even inside a havoc'd expression: it is pulled out to a `var _ := sink(...)` statement so its precondition is still checked, at any nesting depth.
- **Discarded calls are reported**, so a sink you forgot to contract can't vanish silently. The pass prints every out-of-model call it abstracted — `autohavoc: get_x abstracts 2 external call(s) — confirm none is an unguarded sink: JSON.parse, uuidv4` — where a raw `fs.readFileSync` on a user path would show up for review.

**Trust boundary:** the guarantee is "every *contracted* sink is reached only under its guard," not "every dangerous call is contracted." An out-of-model call with no contract is havoc'd (and reported); giving it a contract (§2.11) brings it under verification.

### 2.13 Informal Contracts: `//@ contract`

`//@ contract <text>` attaches a plain-English description of what a function is *meant* to do, beside its formal `//@ requires`/`//@ ensures`:

```ts
//@ contract Clamps x into the inclusive range [lo, hi]; the result never falls outside it.
//@ requires lo <= hi
//@ ensures \result >= lo && \result <= hi
export function clamp(x: number, lo: number, hi: number): number { ... }
```

The text is natural language, not a spec expression: the provers ignore it entirely (it never reaches the generated Dafny or Lean). `lsc extract` surfaces it per function in the Raw IR (`RawFunction.contract`); multiple `//@ contract` lines are collected in order, like `//@ requires`. Its purpose is to catch the gap between *intent* and *proof* — a spec can be verified yet guarantee less, or other, than the prose claims. The external [`lemmascript-claimcheck`](https://github.com/midspiral/lemmascript-claimcheck) tool checks `//@ contract` against the formal `//@ ensures` by an LLM round-trip.

---

## 3. Spec Expression Translation

The translation is largely syntactic, but also type-driven: lowerings such as truthiness coercion, `||` defaulting, and `/` (real vs integer division) are chosen from the operand's inferred type.

### 3.1 Operator Mapping

| Spec | Lean | Dafny |
|------|------|-------|
| `===` / `==` | `=` | `==` |
| `!==` / `!=` | `≠` | `!=` |
| `>=` | `≥` | `>=` |
| `<=` | `≤` | `<=` |
| `>`, `<` | `>`, `<` | `>`, `<` |
| `&&` | `∧` | `&&` |
| `\|\|` | `∨` | `\|\|` |
| `!` | `¬` | `!` |
| `==>` | `→` | `==>` |
| `<==>` | `↔` | `<==>` |
| `+`, `-`, `*`, `/`, `%` | `+`, `-`, `*`, `/`, `%` | `+`, `-`, `*`, `/`, `%` |

No normalization of operators. Both backends handle all comparison directions.

**Strict vs. loose equality on nullable types:**
- On non-nullable values, `==`/`!=` in specs behave identically to `===`/`!==`.
- On `Option<T>` (`T | undefined` or `T | null`) and `Nullish<T>` (`T | null | undefined`), strict `===`/`!==` distinguishes `null` from `undefined` (for example, `null === undefined` is `false`, and comparing `x: T | undefined` with `=== null` is always `false`), while loose `== null`, `== undefined`, `!= null`, and `!= undefined` treat `null` and `undefined` as equivalent — both in TypeScript code and in `//@ ` specs.
- When an executable optional or nullish comparison (`===`, `!==`, `<`, `<=`, `>`, `>=`) has a precondition-bearing non-nullable operand (calls, indexing, checked reads, `/`, `%`), `transform.ts` evaluates that operand into a `let _cmpN` binding before matching so its preconditions are checked even when the nullable side is absent. Spec clauses skip this hoisting.

**Truthiness coercion:** `!expr` is translated based on the operand's type:
- `string`: `!s` → `s == ""` (empty string is falsy)
- `optional` / `nullish`: `!opt` → absent (`None` / `Null` / `Undefined`) negates to `true`; present values test falsiness of the inner payload (`0`, `""`, `false` are falsy; arrays/records/maps/sets are always truthy)
- `bool`: `!b` → `¬b` (standard negation)
- `array` / object (user type) / `map` / `set`: always truthy in JS, so `!x` → `false`

`!!expr` works naturally: the inner `!` coerces to bool, the outer `!` negates.

The same coercion applies to non-bool conditions in `if`/`while`/`?:` positions: `n` (number) → `n != 0` (every nonzero number is truthy, including negatives), `xs` (array), an object (user type), a `map`, or a `set` → `true` (all truthy in JS, even `[]`/`{}`), `s` (string) → `|s| > 0`. Optional conditions are handled separately (see Optional narrowing).

### 3.2 Special Forms

The collection rows show the default `dafny-library: stdlib` setting.
With `local`, `SeqFilter` and `SeqAll` replace the corresponding
`Std.Collections.Seq` helpers (§7.6).

| Spec / TS | Lean | Dafny |
|-----------|------|-------|
| `arr.length` | `arr.size` | `\|arr\|` |
| `arr[e]` (Nat index) | `arr[e]!` | `arr[e]` |
| `arr[e]` (Int index) | `arr[e.toNat]!` | `arr[e]` |
| [`arr.at(i)`](examples/atMethod.ts) | — (rejected) | `SeqAt(arr, i)` (`Some` in bounds, counting from end for negative `i`; `None` out of range) |
| `f(a, b)` | `f a b` | `f(a, b)` |
| `x = f(a, b)` (method call) | `x ← f a b` | `x := f(a, b);` |
| `Math.floor(a / b)` | `a / b` (Lean int div floors) | `JSFloorDiv(a, b)` |
| `Math.floor(x)` (real arg) | — | `FloorReal(x)` → `x.Floor` |
| `Math.ceil(x)` (real arg) | — | `CeilReal(x)` → `x.Floor + 1` if non-integer |
| `Math.floor(n)` (int arg) | identity | identity |
| `Math.ceil(n)` (int arg) | identity | identity |
| `Math.trunc(a / b)` (int args) | `Int.tdiv a b` | `JSTruncDiv(a, b)` |
| `Math.trunc(x)` (real arg) | — | `TruncReal(x)` (toward zero) |
| `Math.round(x)` (real arg) | — | `FloorReal(x + 0.5)` |
| `Math.trunc(n)` / `Math.round(n)` (int arg) | identity | identity |
| `Math.abs(x)` (int arg) | `MathAbs(x)` | `MathAbs(x)` (preamble: `if x >= 0 then x else -x`) |
| `Math.min(a, b)` (int args) | `Min.min a b` (also supports nat) | `MathMin(a, b)` (preamble: `if a <= b then a else b`) |
| `Math.max(a, b)` (int args) | `Max.max a b` (also supports nat) | `MathMax(a, b)` (preamble: `if a >= b then a else b`) |
| `Math.min(a)` / `Math.max(a)` | Identity (int/nat) | Identity (numeric, non-bigint operand) |
| `Math.min(a, b, c, ...)` / `Math.max(a, b, c, ...)` | Left fold through native min/max; mixed nat/int operands become `Int` | Left fold through binary helpers; result is `real` if any operand is real, `nat` if all are nat, otherwise `int` |
| `Math.min()` / `Math.max()`, or any bigint operand | Rejected | Rejected: infinities are outside the numeric model; JavaScript throws on bigint operands |
| `Math.abs(x)` (real arg) | — | `MathAbsReal(x)` → `real` |
| `Math.min(a, b)` / `Math.max(a, b)` (either arg real) | — | `MathMinReal(a, b)` / `MathMaxReal(a, b)` → `real`; int/nat operands coerced with `as real` |
| `Number.isSafeInteger(n)` (integer arg) | `-9007199254740991 ≤ n ∧ n ≤ 9007199254740991` | `-9007199254740991 <= n && n <= 9007199254740991`; `false` for a bigint argument; real arguments are rejected |
| `c ? a : b` | `if c then a else b` | `if c then a else b` |
| `opt ? f(opt) : undefined` | match on Some/None | `match opt { case Some(v) => Some(f(v)) case None => None }` |
| `s.indexOf(sub)` | `JSString.indexOf s sub` | `StringIndexOf(s, sub)` |
| [`s[i]`](examples/stringIndex.ts) (string, in bounds) | `JSString.index s i` | `[s[i]]` (one-element string) |
| `s.indexOf(sub, from)` (integer `from`; use `from ?? 0` for `number \| undefined`) | `JSString.indexOfFrom s sub from`; position clamps to `[0, s.length]` | `StringIndexOfFrom(s, sub, StringSearchPosition(s, from))`; position clamps to `[0, \|s\|]` |
| `s.lastIndexOf(sub)` | — (rejected) | `StringLastIndexOf(s, sub)` (preamble: `-1` or a match, with no match starting later) |
| `s.lastIndexOf(sub, from)` | — (rejected) | `StringLastIndexOfFrom(s, sub, StringSearchPosition(s, from))`; position clamps to `[0, \|s\|]` |
| `s.slice(start, end)` | `JSString.slice s start end` | `s[start..end]` |
| `s.substring(start)` / `s.substring(start, end)` | — | `s[start..]` / `s[start..end]` |
| [`s.charAt(i)`](examples/stringCharAt.ts) | — (rejected) | `StringCharAt(s, i)` (preamble: `[s[i]]` in bounds, `""` out of bounds) |
| `s.charCodeAt(i)` | — | `(s[i] as int)` |
| [`s.at(i)`](examples/atMethod.ts) | — (rejected) | `StringAt(s, i)` (`Some` one-element string in bounds, counting from end for negative `i`; `None` out of range) |
| `s.trim()` | — | `StringTrim(s)` |
| `s.trimEnd()` / `s.trimStart()` | — | `StringTrimRight(s)` / `StringTrimLeft(s)` |
| `s.split(d)` (requires `\|d\| > 0`) | — | `StringSplit(s, d)` (axiomatic preamble: `1 <= \|res\| <= \|s\| + 1`) |
| [`s.toLowerCase()`](examples/asciiCase.ts) | — | `StringToLower(s)` (axiomatic preamble: specified only for ASCII `s`) |
| [`s.toUpperCase()`](examples/asciiCase.ts) | — | `StringToUpper(s)` (axiomatic preamble: specified only for ASCII `s`) |
| `s.includes(sub)` | — | `StringIndexOf(s, sub) >= 0` |
| [`s.replace(search, rep)`](examples/stringReplace.ts) (string args only) | — (rejected) | `StringReplace(s, search, rep)` (first match with JS `$$`/`$&`/`$\``/`$'` substitution via `StringSubst`; `$`-free literal replacements use `StringReplaceLiteral`) |
| `s.startsWith(p)` | — | `\|s\| >= \|p\| && s[..\|p\|] == p` |
| `s.endsWith(p)` | — | `\|s\| >= \|p\| && s[\|s\|-\|p\|..] == p` |
| `s.includes(sub, from)` | — | Search from the clamped position, including an empty needle at the end |
| `s.startsWith(p, from)` | — | `StringStartsWithAt(s, p, from)`; position clamps to `[0, \|s\|]` |
| `s.endsWith(p, end)` | — | `StringEndsWithAt(s, p, end)`; exclusive end clamps to `[0, \|s\|]` |
| `s.length` | `s.length` | `\|s\|` |
| `Math.max(...s)` / `Math.min(...s)` | Checked `LemmaScript.maxOfArray` / `minOfArray`; combined int/nat input must be nonempty | `MaxOfSeq(s)` / `MinOfSeq(s)` (requires `\|s\| > 0`) |
| `Math.max(a, ...s, ...)` / `Math.min(a, ...s, ...)` (any real operand/segment) | — | `MaxOfSeqReal` / `MinOfSeqReal` over concatenated sequences; integral segments converted elementwise to real; only the combined sequence must be nonempty |
| `perm(a, b)` (spec-only) | — | `Perm(a, b)` (preamble: `predicate Perm<T(==)>(a, b) { multiset(a) == multiset(b) }`) |
| `arr.map((x) => e)` | `arr.map (fun x => e)` | `seq(\|arr\|, i requires 0 <= i < \|arr\| => var x := arr[i]; e)` (§3.7) |
| `arr.filter((x) => e)` | `arr.filter (fun x => e)` | `Std.Collections.Seq.Filter((x) => e, arr)` |
| `arr.every((x) => e)` | `arr.all (fun x => e)` | `Std.Collections.Seq.All(arr, (x) => e)` |
| `arr.some((x) => e)` | `arr.any (fun x => e)` | `exists x :: x in arr && e` |
| `arr.includes(x)` | `arr.contains x` | `(x in arr)` |
| `arr.indexOf(x)` | — | `SeqIndexOf(arr, x)` (preamble) |
| `arr.find((x) => e)` | `arr.find? (fun x => e)` | `SeqFind(arr, (x) => e)` (preamble) |
| `arr.findIndex((x) => e)` | — | `SeqFindIndex(arr, (x) => e)` (preamble: `-1 ⇔ no match`, `≥0 ⇔ first match with no earlier match`) |
| `arr.findLast((x) => e)` | — | `SeqFindLast(arr, (x) => e)` (preamble) |
| `arr.findLastIndex((x) => e)` | — | `SeqFindLastIndex(arr, (x) => e)` (preamble: `-1 ⇔ no match`, `≥0 ⇔ last match with no later match`) |
| `arr.flat()` | — | `SeqFlatten(arr)` (preamble) |
| `arr.join(sep)` | `(String.intercalate sep arr.toList)` | `SeqJoin(arr, sep)` (preamble) |
| `arr.shift()` | — | `arr[0]` + `arr := arr[1..]` |
| `arr.pop()` | — | `(if \|arr\|>0 then Some(arr[\|arr\|-1]) else None)` + `arr := (if \|arr\|>0 then arr[..\|arr\|-1] else arr)` |
| `arr.unshift(e)` | `(#[e] ++ arr)` (mutating → reassignment) | `([e] + arr)` (mutating → reassignment) |
| `arr.splice(s, d, ...xs)` | — | `SeqSplice(arr, s, d, [xs])` + removed = `SeqSpliceRemoved(arr, s, d)` (statement / let / assign / return) |
| `arr.sort(cmp)` | — | `SeqSortBy(arr, cmp)` (preamble axiom: permutation + length-preserving + sorted; mutating; `requires` cmp a total preorder) |
| `arr.sort()` (no comparator) | — | `SeqSort(arr)` (preamble axiom: permutation + length-preserving only — JS default order is type-dependent) |
| `arr.slice(start)` | `arr.extract start arr.size` | `arr[start..]` |
| `arr.slice(start, end)` | `arr.extract start end` | `arr[start..end]` |
| `expr!` (non-null) | unwrap Option or Nullish | unwrap Option or Nullish / direct map access |
| `expr \|\| default` (on optional) | match Some/None | `match { Some(v) => v, None => default }` |
| `expr \|\| undefined` (on optional) | identity | identity (no-op) |
| `expr \|\| default` (on string) | if non-empty | `if \|expr\| > 0 then expr else default` |
| `expr \|\| default` (on number) | if nonzero | `if expr != 0 then expr else default` |
| `expr \|\| default` (on array) | `expr` (arrays are always truthy) | `expr` (arrays are always truthy) |
| `expr?.method(args)` | — | `if key in map { ... }` |
| `expr as T` | stripped | Preserves named union types on tagged record literals; otherwise stripped ([example](examples/taggedRecordComparisons.ts)) |
| `null` | `none` | `None` (same as `undefined`) |
| `//@ skip` (before statement) | — | statement omitted from model |
| `new Map(arr.map(fn))` | — | loop building `map[]` |
| `[a, b, c]` | `#[a, b, c]` | `[a, b, c]` |
| `[...arr, e]` | `Array.push arr e` | `(arr + [e])` |
| `[a, ...b, c]` | `[a] + b + [c]` | `([a] + b + [c])` (general spread) |
| `arr.concat(other)` (T[] arg) | `arr ++ other` | `(arr + other)` |
| `arr.concat(elem)` (T arg) | `Array.push arr elem` | `(arr + [elem])` |
| `{ ...obj, f: v }` | `{ obj with f := v }` | `obj.(f := v)` |
| `{ ...map, [k]: v }` | — | `map[k := v]` (desugared to `.set()` in extract) |
| `{ [k]: v }` | — | `map[][k := v]` (desugared to `{}.set()` in extract) |
| `const { [k]: _, ...rest } = map` | — | `var rest := (map k' \| k' in map && k' != k :: map[k'])` (desugared to `.delete()` in extract) |
| `const [a, , c, ...rest] = arr` | — | `var a := arr[0]; var c := arr[2]; var rest := arr[3..]` (omits skipped, rest emits as slice) |
| `arr.with(i, v)` | `arr.set! i v` | `arr[i := v]` |
| `` `${a}/${b}` `` (template literal) | `toString a ++ "/" ++ toString b` | `IntToString(a) + "/" + IntToString(b)` |
| `{ k1: v1, ... }: Record<K,V>` | — | `map["k1" := v1, ...]` |
| `new Map<K,V>()` | `Std.HashMap.empty` | `map[]` |
| `Object.fromEntries(m)` | identity | identity |
| `m.get(k)` (in code) | `m.get? k` | `if k in m then Some(m[k]) else None` |
| `m.get(k)` (in spec) | `m.get! k` | `m[k]` |
| `m.set(k, v)` | `m := m.insert k v` | `m := m[k := v]` |
| `m.has(k)` | `m.contains k` | `(k in m)` |
| `m.delete(k)` | `m := m.erase k` | `m := (map k' \| k' in m && k' != k :: m[k'])` |
| `m.size` | `m.size` | `\|m\|` |
| `new Set<T>()` | `Std.HashSet.empty` | `{}` |
| `new Set(arr)` | `Std.HashSet.ofList arr.toList` | `(set x \| x in arr)` |
| `[...new Set(arr)]` | `arr.toList.eraseDups.toArray` | `SeqDistinct(arr)` |
| `s.has(x)` | `s.contains x` | `(x in s)` |
| `x in S` | `x ∈ S` | `(x in S)` |
| `s.add(x)` | `s := s.insert x` | `s := (s + {x})` |
| `s.delete(x)` | `s := s.erase x` | `s := (s - {x})` |
| `s.size` | `s.size` | `\|s\|` |
| `for (const x of s)` | `.toArray` + for-in | `SetToSeq` + while |
| `for (const [k, v] of Object.entries(m))` | `.toArray` + for-in | `SetToSeq(m.Keys)` + while |
| `for (const v of Object.values(m))` | `.toArray` + for-in | `SetToSeq(m.Keys)` + while |
| `v !== undefined` | `if h : v.isSome then ... else ...` | `match v { case Some(...) => ... }` |
| `\result` | `res` | `res` |
| `"foo"` (enum context) | `.foo` | `Type.foo` |
| `"foo"` (string context) | `"foo"` | `"foo"` |
| `x.tag === "foo"` | `match` arm | `x.foo?` |
| `forall(k1, ..., kn, P)` | `∀ k1 : T1, ..., ∀ kn : Tn, P'` | `forall k1, ..., kn :: P'` |
| `exists(k1, ..., kn, P)` | `∃ k1 : T1, ..., ∃ kn : Tn, P'` | `exists k1, ..., kn :: P'` |

### 3.3 Nat-Typing Rules

An expression is Nat-typed if:
- It's a variable declared with `//@ type <v> nat`
- It's a quantified variable with `: nat` in the quantifier
- It's `arr.length` (i.e., `arr.size` / `|arr|`)
- It's an arithmetic expression where both operands are Nat-typed
- It's a non-negative numeric literal

The Nat-typing determines whether `.toNat` is needed for array indexing in Lean. Dafny handles `nat` natively.

### 3.4 Implication Flattening

`(A && B) ==> C` is emitted as curried implication: `A → B → C` (Lean) or `A ==> B ==> C` (Dafny).

### 3.5 Conjunction Splitting

Top-level `&&` in `requires`, `ensures`, and `invariant` annotations is split into separate clauses:

```
//@ ensures \result >= -1 && \result < arr.length
```

generates (Lean):

```lean
ensures res ≥ -1
ensures res < arr.size
```

generates (Dafny):

```dafny
  ensures res >= -1
  ensures res < |arr|
```

### 3.6 Method-Call Lifting

When a method call appears embedded inside a larger expression (not at the top level of an assignment), the transform lifts it into a separate statement before the enclosing statement. This is needed because method calls are statements in both target languages — they cannot appear inline in expressions.

```typescript
return sumTo(arr, n - 1) + arr[n - 1];
```

generates (Lean):

```lean
let _t0 ← sumTo arr (n - 1)
return _t0 + arr[n - 1]!
```

generates (Dafny):

```dafny
var _t0 := sumTo(arr, n - 1);
return _t0 + arr[n - 1];
```

**Rules:**
- Lift from arithmetic, comparisons, function arguments — left-to-right, depth-first
- `if` expressions: lift from the condition only, not from branches (branches are separate blocks)
- Top-level method calls in assignments remain as direct binds
- Fresh names use the pattern `_t0`, `_t1`, etc.

Note: lifting from `&&`/`||` loses short-circuit semantics (both sides execute). This matches Lean's behavior and is acceptable for verification.

In Lean, lifted calls use monadic `←` binds with specific WPGen semantics. See [SPEC_LEAN.md §2](SPEC_LEAN.md) for details.

### 3.7 Higher-Order Functions and Lambdas

Arrow functions extract as lambdas:

```typescript
arr.map((x) => x * 2)    // → Lean: arr.map (fun x => x * 2)
arr.filter((x) => x > 0) // → Lean: arr.filter (fun x => x > 0)
arr.every((x) => x > 0)  // → Lean: arr.all (fun x => x > 0)
arr.some((x) => x < 0)   // → Lean: arr.any (fun x => x < 0)
```

Lambda bodies can be expressions (`(x) => x + 1`) or statement blocks (`(x) => { ... }`). A block body is flattened to a single expression when its control flow allows — `if`/`let`/`return` shapes and a `switch` (lowered to a `match`-expression); bodies that can't reduce (loops, bare side effects) stay as statements, which the Dafny backend rejects (its lambdas are expression-only). A record literal returned from a callback is typed by the callback's return annotation, so `(x): Out => ({ ... })` constructs `Out(...)`, not an anonymous tuple.

A closure capturing a `let` or `const` declared later in an enclosing local scope is rejected during extraction. JavaScript initializes that binding before a later invocation, but the backends cannot construct the closure before its captured local exists. Callback parameter defaults retain their separate initialization rules below.

Flat object destructuring in a lambda parameter is supported, including aliases (`({ id, hidden: isHidden }) => ...`). It remains one callback parameter and lowers to immutable field bindings inside the lambda. Array patterns, nested object patterns, defaults, and rest properties are rejected during extraction with an explicit unsupported-pattern error.

**Callback arguments.** Inline array callbacks receive JavaScript's actual arguments: `(element, index, array)` for `map`, `filter`, `some`, `every`, and the `find` family; `(acc, element, index, array)` for `reduce` with an initial value; `(a, b)` for sort comparators. Unused trailing parameters cost nothing; only callbacks that read the index or array are lowered to iterate over positions (Dafny's `CallbackIndices`, [SPEC_DAFNY.md §4](SPEC_DAFNY.md#4-helper-preambles)). A rest parameter is symbolic: `rest.length` and `rest[k]` for constant `k` resolve against the argument list, including inside nested closures, but returning, passing, or mutating the rest array is rejected. A default runs only when JavaScript omits the argument. All parameters are in scope in default initializers, and a literal default closure may capture a later parameter. Rest/default parameters outside these callback positions, and defaults on optional-typed slots (which would need an `undefined` check), are rejected.

```ts
a.every((x, i) => x <= b[i]);                 // i is the position
[7].map((value, ...tail) => tail.length);     // 2: the index and the array
```

**filterMap.** `xs.map(x => ... | undefined).filter((x): x is T => x !== undefined)` drops the `undefined`s *and* unwraps to `seq<T>` — lowered to the proven `SeqFilterSome` preamble (a plain `Map(.value, Filter(.Some?, ...))` wouldn't verify, since `.value` is partial).

**`.map` (Dafny).** Lowered to a `seq` comprehension with the element access inlined (`var x := arr[i]; e`), not `Seq.Map`. `Seq.Map` hides the element behind a closure, so a recursive rebuild walker (`Node(kids.map(walk))`) fails Dafny's termination check — the obligation gets quantified over the lambda's parameter instead of anchored at `kids[i]`. Applying a lambda inside the comprehension fails the same way, hence the inlining.

**Monadic callbacks (Lean):** When the callback calls a method, the HOF call uses the monadic variant (e.g., `arr.mapM f`). Pure callbacks use the non-monadic variant (`arr.map f`). The transform checks the transformed lambda body for monadic binds and selects the variant accordingly.

| Pure | Monadic | When |
|------|---------|------|
| `arr.map f` | `arr.mapM f` | callback calls a method |
| `arr.filter f` | `arr.filterM f` | callback calls a method |
| `arr.all f` | `arr.allM f` | callback calls a method |
| `arr.any f` | `arr.anyM f` | callback calls a method |

**Pure calls in lambdas (Lean):** Inside lambda bodies, calls to pure same-file functions are classified as `spec-pure` (emitted as `Pure.fnName`, no `←`). This keeps the lambda pure so it can be passed to non-monadic HOFs.

### 3.8 Method Dispatch

The transform uses two strategies for translating `receiver.method(args)`:

1. **Helper-function methods**: TS name → semantic function name, emitted as `fn(receiver, args)`. Used when the target language function has a different calling convention. Example: `s.indexOf(sub)` → `stringIndexOf`.

2. **Dot-notation methods**: TS name → semantic method name, emitted as `receiver.method(args)` (preserving dot syntax). Each emitter maps the semantic name to its backend syntax.

| TS method | Semantic name | Lean | Dafny |
|-----------|--------------|------|-------|
| `s.indexOf(sub)` | `stringIndexOf` | `JSString.indexOf s sub` | `StringIndexOf(s, sub)` |
| `s.slice(start, end)` | `stringSlice` | `JSString.slice s start end` | `s[start..end]` |
| `[...arr, e]` | `arrayPush` | `Array.push arr e` | `(arr + [e])` |
| `arr.with(i, v)` | `arraySet` | `arr.set! i v` | `arr[i := v]` |
| `arr.map(f)` | `map` | `arr.map f` | seq comprehension (§3.7) |
| `arr.filter(f)` | `filter` | `arr.filter f` | `Std.Collections.Seq.Filter(f, arr)` |
| `arr.every(f)` | `every` | `arr.all f` | `Std.Collections.Seq.All(arr, f)` |
| `arr.some(f)` | `some` | `arr.any f` | `exists x :: x in arr && ...` |
| `arr.includes(x)` | `includes` | `arr.contains x` | `(x in arr)` |
| `arr.indexOf(x)` | `indexOf` | — | `SeqIndexOf(arr, x)` |
| `arr.find(f)` | `find` | `arr.find? f` | `SeqFind(arr, f)` |
| `m.get(k)` | `mapGet` | `m.get? k` | `if k in m then Some(m[k]) else None` |
| `m.has(k)` | `mapHas` | `m.contains k` | `(k in m)` |
| `m.set(k, v)` | `mapSet` | `m.insert k v` | `m[k := v]` |
| `m.delete(k)` | `mapDelete` | `m.erase k` | `(map k' \| k' in m && k' != k :: m[k'])` |
| `s.has(x)` | `setHas` | `s.contains x` | `(x in s)` |
| `s.add(x)` | `setAdd` | `s.insert x` | `(s + {x})` |
| `s.delete(x)` | `setDelete` | `s.erase x` | `(s - {x})` |

Dafny collection entries use the default `stdlib` setting; `local` uses
`SeqFilter` and `SeqAll` instead (§7.6).

The transform checks helper-function methods first, then dot-notation methods. If neither matches, it errors.

### 3.9 Map, Set, and Optional Narrowing

**Map vs Record runtime mismatch.** In both backends, `Record<K,V>` and `Map<K,V>` map to the same type (`map<K,V>` in Dafny, `HashMap` in Lean). But at JavaScript runtime they are different: `Record` is a plain object (`Object.keys` works, bracket access works) while `Map` is a Map instance (`Object.keys` returns `[]`, bracket access returns `undefined`). Code that builds a `Map` with `new Map()` + `.set()` and returns it as a `Record` will verify in Dafny but fail at runtime — the caller receives a Map where it expects a plain object.

**Fix:** When returning a `Map` as a `Record`, wrap with `Object.fromEntries(result)`. LemmaScript strips `Object.fromEntries()` during extraction (identity — Map and Record are the same type in the backend), but at runtime it converts the Map to a plain object. This is necessary whenever a function uses the `new Map()` + `.set()` pattern to build a Record result.

**Map and Set** (`Map<K,V>`, `Set<T>`) are immutable types in both backends. `const` declarations of collection types are automatically promoted to mutable bindings, since TS mutates in place but the backends require reassignment.

Mutating calls (`m.set(k, v)`, `s.add(x)`, `s.delete(x)`) are transformed into reassignments:
```typescript
inDegree.set(id, 0);    // → Lean: inDegree := inDegree.insert id 0
                          // → Dafny: inDegree := inDegree[id := 0];
enqueued.add(id);        // → Lean: enqueued := enqueued.insert id
                          // → Dafny: enqueued := (enqueued + {id});
```

**`Map.get` returns `Option`** in code context (since the key may not exist). In spec context (annotations), `map.get(k)` emits direct access without an Option wrapper, matching how specs reason about map contents.

**Optional and nullish narrowing.** All these patterns narrow the nullable value to its narrower type in the appropriate scope:

- Strict equality: `v !== undefined`, `v === undefined`, `v !== null`, `v === null` (single-sentinel `Option<T>` narrows only on its own sentinel; `Nullish<T>` narrows in two steps — `nullish<T>` → `optional<T>` → `T`)
- Loose nullish equality: `v != null`, `v == null`, `v != undefined`, `v == undefined` (narrows both `Option<T>` and `Nullish<T>` directly to `T`)
- Truthiness: `if (v)`, `if (!v)`, `opt ? a : b`
- Composition: `v && rest` or `rest && v` (optional check on either side) — in an `if`/`?:` condition or as a bare statement (`v !== undefined && v.f()`, the `if`-less guard idiom)
- Disjunctive early return: `a === undefined || b === undefined`, `x === null || x === undefined`, `!x || x.f !== v`, `x?.t !== 'm' || x.g`
- Loops and definite assignment: `while (cur !== undefined && ...)`, `if (v === undefined) { v = 6; }`, `v = 6;` (with control-flow narrowing invalidation across mutating `if`/`while`/`forof`/`switch`)
- Spec implication: `path !== undefined && rest ==> B` and `x != null ==> B` (premise narrows conclusion)
- Optional chaining: `obj?.field`, `obj?.foo()`, `obj?.[i]`, chained `obj?.a?.b?.c` and `obj?.a.b.c` (short-circuiting always produces `undefined`; `opt?.nullableField` where `nullableField: T | null` yields `Nullish<T>`)
- Nullish coalescing: `x ?? default` (works on `Option<T>`, `Nullish<T>`, and non-nullable operands; uses the fallback only for `null` or `undefined`, preserving `0`, `false`, and `""`); array index `arr[i] ?? default` (undefined ⟺ out of bounds under `noUncheckedIndexedAccess`) → `(0 <= i && i < arr.length) ? arr[i] : default`

Narrowing follows [short-circuit order](ARCHITECTURE_NARROWING.md#guard-order). A test on the right of `&&` or `||` can narrow later uses. The left operand must already be safe to evaluate.

For `Option<T>`, `narrow.ts` can introduce a `someMatch` at the test (Dafny `match` on Some/None or Lean `if h : x.isSome = true`). When the guard stays explicit, as in a `while` condition or a branch that may reassign the path, `checked-reads.ts` inserts `checkedUnwrap` at the read (Dafny `.value` or Lean `(x).get (by grind)`).

**In-place mutation write-back and live-alias rejection.** In-place updates (`arr.push`, `arr[i] = v`, `arr.pop`, `arr.shift`, `m.set`, `s.add`, dotted field assignments) on a narrowed optional binding write back through the enclosing `Place` unwrap frames (`places.ts`, `place-lowering.ts`) so storage and binder stay in sync; imperative union arms match with wildcards and mutate live storage directly. Because Dafny and Lean model arrays, maps, sets, and records as immutable values, `alias-check-pass.ts` rejects mutating a container through a live alias (`const b = a; b.push(1); return a.length;`) with a compile error while allowing read-only sharing, dead-source moves, and explicit clones (`[...a]`, `a.slice()`, `{ ...obj }`).

Following TS, the equality/truthiness/`&&`/`||`/`==>` patterns fire only for pure access paths (`x`, `obj.field`, `a.b.c.d`); method-call results must be bound first (`const v = m.get(k); if (v !== undefined) ...`). The `obj?.<chain>` and `x ?? d` forms are exceptions: extract emits dedicated single-evaluation IR nodes (`optChain`, `nullish`), so any expression on the left is allowed.

**Discriminated-union narrowing.** `if (e.kind === "lit") use(e.val)`, `if ('field' in x) use(x.field)`, and `if (x.kind !== "v") return; rest` all lower to `match` constructs (destructuring variant fields in pure functions; wildcard-matching and reading/updating live storage directly in imperative methods so scrutinee reassignment stays sound). Switch on a discriminator works similarly. Detection lives in `narrow.ts` alongside optional-narrowing rules (rewrites to a `tagMatch` IR node); the lowering to backend `match` lives in `transform.ts`.

**Synthesized array-union narrowing.** A plain union `U | T[]` (no shared discriminant) is synthesized at the boundary into a tagged datatype `ArrayBranch(arr: T[]) | NonArrayBranch(val: U)`. `Array.isArray(x)` narrows to the array branch (in `if` / `?:` / `==>`); when the non-array branch `U` is `string`, `typeof x === "string"` narrows to it in `?:` conditionals — the dual discriminator. In a statement match, `x.length` uses the payload while a call expecting the whole union keeps the tag. The `typeof` form fires only when `U` is actually `string`; for any other `U` the runtime `"string"` test can't match that branch, so `lsc` does not narrow (and `typeof` stays unsupported).

See [TOOLS.md](TOOLS.md#narrow-rules) for the full rule list.

**Peephole simplification of `Map.get` ceremony.** The transform produces verbose-looking output for common `Map.get` consumer patterns — the call lowers to `(if k in m then Some(m[k]) else None)` followed by a match. A peephole pass between transform and emit collapses these into idiomatic backend code. See [TOOLS.md](TOOLS.md#peephole-rules) for the full rule list.

The pass takes the target backend as input. The Map.get rules apply to both backends. Boolean-simplification rules (collapsing `if c then b else false → c && b` etc.) are applied only for Dafny — they emit `∧`/`∨` in the IR which renders as Bool short-circuit operators in Dafny but as Prop disjunction in Lean, breaking structural-termination analysis for recursive functions. For Lean we keep the original if-then-else, which preserves the conditional that the termination checker needs.

The user-visible effect:
```typescript
// TS source
if (m.get(k) === 0) { ... }
```
```dafny
// Without peephole
if (match (if k in m then Some(m[k]) else None) {
      case Some(v) => v == 0
      case None => false
    }) { ... }

// With peephole (current behavior)
if (k in m && m[k] == 0) { ... }
```

The let-collapse rules apply when the partial result is bound to a local that's only used as the match scrutinee:
```typescript
// TS source
const lane = m.tasks[listId];
if (lane === undefined) return false;
return process(lane);
```
```dafny
// Output (peephole'd)
if (listId in m.tasks) {
  var lane := m.tasks[listId];
  return process(lane);
} else {
  return false;
}
```

The unwrapped value is bound once via a `var` (or `let` expression in pure contexts), preserving the source binding's name and capture semantics. Substituting `m.tasks[listId]` at every use would re-evaluate the access — incorrect if the body mutates `m`.

When the bound variable IS used after the match, the `let` is preserved and the `Option` value remains; only the inline match-on-`get` form is simplified.

**Quantifier type inference:** When a quantifier variable is used as a collection key or element (e.g., `forall(v, v in arr ==> ...)`, `forall(k, map.has(k) ==> ...)`, `forall(v, arr.includes(v) ==> ...)`), the variable type is inferred from the collection's key/element type instead of defaulting to `Int`.

**Set iteration:** `for (const x of s)` where `s` is a `Set<T>` converts the set to an array first (Lean: `.toArray`, Dafny: `SetToSeq` helper), then iterates with a standard indexed loop.

**Key iteration:** `for (const k in r)` binds each key of a `Record`. Over an array it binds the index string (`"0"`, `"1"`, …), not the element. A `Set` or `Map` is rejected, since JavaScript does not enumerate its entries.

**Map/Record iteration via `Object.entries`:** `for (const [k, v] of Object.entries(map))` where `map` has type `Map<K,V>` or `Record<K,V>` desugars to iterating over `map.Keys` (via `SetToSeq`), with `k` bound to each key and `v` bound to `map[k]`. The `Object.entries()` wrapper is required because `for...of` on plain objects is not valid TypeScript or JavaScript — `Record<K,V>` is a plain object at runtime and does not have a `[Symbol.iterator]()` method. Similarly, `for (const v of Object.values(map))` desugars to the same key-iteration pattern, binding only the values. General destructuring in for-of (e.g., `for (const [a, b, c] of tuples)`) binds each name to `elem[0]`, `elem[1]`, etc.

---

## 4. Statement Translation

### 4.1 Basic Statements

| TypeScript | Lean | Dafny |
|-----------|------|-------|
| `let x = e` | `let mut x : T := e'` | `var x := e';` |
| `const x = e` | `let x := e'` | `var x := e';` |
| `x = e` | `x := e'` | `x := e';` |
| `arr[i] = v` (desugared to `arr = arr.with(i, v)`) | `arr := arr.set! i v` | `arr := arr[i := v];` |
| `x += e`, `x -= e`, etc. | `x := x + e'` | `x := x + e';` |
| `i++`, `++i`, `i--`, `--i` | `i := i + 1` / `i := i - 1` | `i := i + 1;` / `i := i - 1;` |
| `return e` | `return e'` | `return e';` |
| `if (c) { ... }` | `if c' then ...` | `if c' { ... }` |
| `if (c) { ... } else { ... }` | `if c' then ... else ...` | `if c' { ... } else { ... }` |
| `while (c) { ... }` | `while c' invariant ... do ...` | `while c' invariant ... { ... }` |
| `x = f(a, b)` (method call) | `x ← f a b` | `x := f(a, b);` |
| `break` | `break` | `break;` |
| `throw new Error(...)` | — | `assert false;` |
| `switch` / discriminant if-chain | `match` | `match` |

All expressions `e` above are translated using the spec expression rules (§3).

**Assignment expressions:** Assignments and `++`/`--` updates are supported as standalone statements and C-style `for` updates, including parenthesized statements and targets. Using an assignment or update as a value (in an initializer, condition, argument, or another expression) is rejected with a source location; write it as a separate statement instead. Logical assignments (`&&=`, `||=`, `??=`) remain unsupported.

**Lexical scope:** Bare blocks and branches retain their source bindings when lowered. Extraction gives conflicting locals distinct internal names before flattening blocks or extending branches with a continuation; references follow TypeScript symbols. Annotations follow the same scope, with ghost bindings confined to specifications. Fields, string literals, and quantified variables are preserved when renaming annotation references. See [DESIGN_LEXICAL.md](DESIGN_LEXICAL.md) for the naming scheme and worked examples.

**`const` collections:** `const` declarations of Array, Map, or Set types become mutable bindings in both backends, since TS mutates these in place but the backends require reassignment.

**Uninitialized `let`:** `let x: T;` (no initializer) emits a type-appropriate default — `[]` for `T[]`, `map[]`/`{}` for `Map`/`Set`, `None` for `T | undefined` (and `null | T`), `0`/`false`/`""` for primitives. Other types fall through to Dafny's `default`, which won't compile — initialize at the declaration or annotate with `T | undefined`.

**For-of loops** are desugared to indexed loops: `for idx in [:bound]` (Lean) or `while idx < bound` (Dafny) with an auto-generated index variable `_varName_idx`. A bound invariant `_varName_idx ≤ bound` is automatically prepended to the user's invariants. When multiple for-of loops in one function use the same variable name, the index is disambiguated with a suffix in source order: `_id_idx`, `_id_idx2`, etc. Each loop's annotations refer to its own index name.

### 4.2 While Loops

```typescript
while (condition) {
  //@ invariant P
  //@ invariant Q
  //@ decreases D
  body
}
```

generates (Lean):

```lean
while condition'
  invariant P'
  invariant Q'
  decreasing D'
do
  body'
```

generates (Dafny):

```dafny
while condition'
  invariant P'
  invariant Q'
  decreases D'
{
  body'
}
```

**Decreasing clause:** Emitted directly as a backend expression. Both backends accept well-founded relations — `Nat`/`nat`, lexicographic tuples, etc.

**`done_with` clause:** On the Lean backend, a loop containing `break` must have a `//@ done_with` annotation specifying what is true when it exits; `lsc` rejects a missing annotation, including when an early return lowers to a break. Use `//@ done_with true` when the invariants already carry the needed exit facts. Dafny derives break paths automatically and does not require this annotation.

**C-style `for (init; cond; update)` loops** are desugared at extract time to the equivalent `init; while (cond) { body; update; }`. The loop variable from `init` is forced mutable so the update can mutate it. The update is a bare `Expression` in TS (not wrapped in an `ExpressionStatement`), but is routed through the same statement-position desugaring as `i++;` standalone — `i++`/`i--` become `i = i ± 1`, compound assignments become their plain-assignment equivalents. `//@ invariant` and `//@ decreases` annotations placed in the for-loop body carry through to the desugared `while`.

### 4.3 Return Inside Loops

**Dafny:** `return` inside loops is supported. Dafny handles early return paths natively.

**Lean:** For supported outer-loop shapes, `lsc` lowers an early `return` to a result assignment plus `break`, then returns the result after the loop. The function's postconditions become additional loop invariants for that result variable. Add an explicit `//@ done_with` to the TS loop, since the lowering introduces a break. The transformation does not descend into nested loops; unsupported shapes need an explicit result variable and control-flow restructuring, for example:

```typescript
let result = -1;
while (...) {
  //@ invariant ...
  //@ done_with result !== -1 || !(lo <= hi)
  if (...) { result = mid; break; }
}
return result;
```

### 4.4 Discriminant Dispatch → Match

Both `switch` on a discriminant and if-chains on a discriminant translate to `match` in both backends. `lsc` detects the pattern: conditions of the form `x.field === "variant"` (or `x === "variant"` for enum-like types) on the same variable. Switch cases on a declared string-literal union become datatype constructors; cases on a plain `string` remain quoted string-literal patterns.

**If-chain:**
```typescript
if (pkt.tag === "syn") return pkt.seq;
if (pkt.tag === "data") return state + pkt.len;
return state;
```

**Switch:**
```typescript
switch (pkt.tag) {
  case "syn": return pkt.seq;
  case "data": return state + pkt.len;
  default: return state;
}
```

Both produce (Lean):

```lean
match pkt with
| .syn seq => return seq
| .data _ len => return state + len
| _ => return state
```

Both produce (Dafny):

```dafny
match pkt {
  case syn(seq) =>
    return seq;
  case data(_, len) =>
    return state + len;
  case _ =>
    return state;
}
```

**Detection:** ts-morph provides the variable's type (discriminated union), the discriminant field name, and the variant field types. `lsc` uses this — no guessing.

**Field binding:** Property accesses on the matched variable (`pkt.seq`, `pkt.len`) become bound variables from the match pattern. Unused fields get `_`.

**Structural helper arguments from a narrowed arm:** TypeScript may pass the
matched arm value to a helper that exposes only an untagged structural view:

```typescript
interface RpcErrorView { code: number; message: string; data?: unknown }
type Outcome =
  | { kind: "rpc-error"; code: number; message: string; data?: unknown }
  | { kind: "done" };

function classify(error: RpcErrorView): number { return error.code; }

function route(outcome: Outcome): number {
  switch (outcome.kind) {
    case "rpc-error": return classify(outcome);
    case "done": return 0;
  }
}
```

Dafny and Lean records are nominal, so `resolve.ts` lowers the call by
constructing `RpcErrorView` from the narrowed variant's `code`, `message`, and
`data` fields (referencing live fields in imperative methods and match binders
in pure functions). The rule is deliberately narrower than general TypeScript
structural subtyping: the argument must be a flow-narrowed union path, the
callee must have resolved parameter types, the target must be a named record,
and every target field must exist on the narrowed variant with the same resolved
type. Extra variant fields (notably the discriminant) are ignored. The rule
applies to pure and method bodies; arbitrary structural assignments and casts
are not synthesized.

**Switch fall-through:** a non-empty `case` must end in `break`/`return`/`throw` — C-style fall-through into the next case's body is rejected. Empty `case A: case B: body` stacking (leading labels sharing the next body) is supported.

**Enum-like types** (string literal unions, no data fields) stay as `if` with constructor equality. Only discriminated unions with data fields trigger the if-chain → match transformation.

---

## 5. Pure Function Detection

A function is **pure** if its body contains no `while` statements, no `for...of` statements, and no mutable `let` declarations, and it does not transitively call any non-pure function (determined via call-graph analysis in the resolve phase).

Pure functions are handled differently by each backend:

- **Lean:** generates a plain `def` in `foo.types.lean` inside `namespace Pure`, plus a Velvet method wrapper: `return Pure.foo params`. This enables proofs by standard Lean induction. In spec annotations, calls to pure functions emit as `Pure.fnName`. See [SPEC_LEAN.md](SPEC_LEAN.md).
- **Dafny:** generates a `function` declaration (no wrapper, no namespace). `requires` and `ensures` are emitted directly. If the function has `ensures`, a companion `lemma` is generated as a proof target. See [SPEC_DAFNY.md](SPEC_DAFNY.md).

### 5.1 `//@ pure` — Forced Purity and `function by method`

The `//@ pure` annotation forces a function to be treated as pure in the call graph, even if it contains loops or calls impure functions. This prevents impurity from propagating to callers.

```typescript
//@ pure
function tagNameExists(m: Model, name: string, excludeTag?: TagId): boolean {
  for (const [tid, tag] of Object.entries(m.tags)) {
    if (excludeTag === undefined || tid !== excludeTag) {
      if (eqIgnoreCase(tag.name, name)) return true
    }
  }
  return false
}
```

If `transformPureBody` can auto-convert the body to a pure expression, the function emits as a normal Dafny `function`. If it cannot (e.g., the body has loops), it emits as `function by method`:

```dafny
function tagNameExists_fun_spec(m: Model, name: string, excludeTag: Option<TagId>): bool

function tagNameExists(m: Model, name: string, excludeTag: Option<TagId>): bool
{
  tagNameExists_fun_spec(m, name, excludeTag)
}
by method {
  var i_tid_keys := SetToSeq(m.tags.Keys);
  // ... auto-generated imperative body
}
```

The functional body delegates to a bodyless `tagNameExists_fun_spec` stub, so the generated file parses and resolves on its own. Give the stub a body in the `.dfy` by adding lines after its signature:

```dafny
function tagNameExists_fun_spec(m: Model, name: string, excludeTag: Option<TagId>): bool
{
  exists tid :: tid in m.tags &&
    (match excludeTag { case None => true case Some(v) => v != tid }) &&
    eqIgnoreCase(m.tags[tid].name, name)
}
```

Dafny then verifies that the `by method` block computes `tagNameExists_fun_spec`; left bodyless, the stub is uninterpreted and that proof fails. If the function has `//@ ensures` clauses, a companion `<name>_ensures` lemma is emitted by default, or checked inline `ensures` clauses are emitted on `function <name>` (omitting `<name>_ensures`) when `pure-ensures` resolves to `inline`. `regen` three-way-merges the `by method` block when the TypeScript changes without touching the added body.

**Effect on callers:** Since `//@ pure` functions are `function`s in Dafny, callers that only invoke pure functions become pure automatically. For example, a large `switch`-based `apply` function becomes a `function` if all the map-iterating helpers it calls are marked `//@ pure`.

**Lean backend:** `//@ pure` with `function by method` is Dafny-specific. Using `//@ pure` on a function whose body cannot be auto-converted will throw an error for the Lean backend.

---

## 6. Type Mapping

### 6.1 Rules

| TypeScript type | Lean type | Dafny type |
|----------------|-----------|-----------|
| `number` | `Int` | `int` |
| Numeric literal types / unions (e.g. `0 \| 1 \| 2`) | `Int` | `int` |
| `bigint` | `Int` | `int` |
| `number` (with `//@ type nat`) | `Nat` | `nat` |
| `boolean` | `Bool` | `bool` |
| `string` | `String` | `string` |
| `T[]` / `Array<T>` | `Array T'` | `seq<T'>` |
| `Map<K, V>` | `Std.HashMap K' V'` | `map<K', V'>` |
| `Set<T>` | `Std.HashSet T'` | `set<T'>` |
| `T \| undefined` | `Option T'` | `Option<T'>` |
| `T \| null` | `Option T'` | `Option<T'>` (tracks `null` as its absent sentinel) |
| `T \| null \| undefined` (or `x?: T \| null`) | `Nullish T'` | `Nullish<T'>` (emitted on demand; see [`examples/nullish.ts`](examples/nullish.ts)) |
| `true \| false \| undefined` | `Option Bool` | `Option<bool>` |
| `Record<K, V>` | `Std.HashMap K' V'` | `map<K', V'>` |
| `(a: T1, b: T2) => R` (function type) | — | `(T1, T2) -> R` (typically used in a `type Foo = (...) => R` alias; lambda params passed to a callee with a `Foo`-typed parameter get inferred types) |
| `unknown` | `Int` | `int` |
| `[A, B, ...]` (heterogeneous tuple) | `A' × B' × ...` | `(A', B', ...)` |
| `[T, T, ...]` (homogeneous tuple) | `Array T'` | `seq<T'>` |
| `<T extends Base>` (record/nominal bound) | `T` erased to `Base` | `T` erased to `Base` |
| `<T>` / `<T extends U>` (unbounded, or union/intersection bound) | `T` kept as type param (bound dropped) | `T` kept as type param (bound dropped) |
| `A \| B` (union param) | field intersection type | field intersection type |
| Anything else | Pass through | Pass through |

**Option and Nullish.** In both backends, `None` means `undefined` for `T | undefined`, or `null` for `T | null`; widening from `Option` to `Nullish` preserves which sentinel `None` represents. Nested and aliased unions containing both `null` and `undefined` also use `Nullish`.

For the Dafny backend, `string` uses Unicode-scalar semantics by default.
To use JavaScript's UTF-16 code-unit model, select
`"string-semantics": "javascript-utf16"` and `"dafny-library": "local"`
(§7.6). See SPEC_DAFNY.md §4 for the behavior and limitations of each model.

`lsc` reads parameter and variable types from ts-morph. Primitive types are mapped per the table. User-defined types (like `State`, `Event`) are passed through by name — the corresponding backend type is generated from the TS type declaration.

**Numeric const enums.** Local or named-imported `const enum`s whose members are all safe integers map to `Int`/`int`; references to their members become numeric literals in code and contracts. Enum values are modeled as unrestricted integers. Other enums fall through to ordinary extraction without constant folding.

**Tuples.** A tuple type lowers to a native backend tuple (`(A, B)` in Dafny, `A × B` in Lean) only when its element types differ; a *homogeneous* tuple (`[number, number]`) lowers to `seq`/`Array` instead, since a sequence is a superset of what a same-typed tuple offers (dynamic index, `.length`, `.map`). The same homogeneity rule applies to an unannotated array literal: `[1, "a"]` is a tuple, `[1, 2, 3]` a sequence; an explicit expected type wins. Tuple element access **requires a compile-time integer-literal index** — `t[0]`, `t[1]` — because a tuple has a distinct type per slot, so a runtime index has neither a single result type nor a backend projection (`t.0`/`t.1`). A non-literal index into a tuple is a `lsc` error. `const [a, b] = t` destructuring works (it desugars to per-slot access). See [`examples/tuples.ts`](examples/tuples.ts).

### 6.1.1 BigInt

TypeScript's `bigint` type maps to `Int`/`int` (same as `number`). BigInt literals like `32n`, `0xffffn` are treated as integer literals with the `n` suffix stripped. Decimal, hex (`0x…`), binary (`0b…`), and octal (`0o…`) spellings, numeric separators (`1_000_000n`), and the `n` suffix are all supported in both function bodies and `//@ ` annotations. Since the backends have unbounded integers, a BigInt literal is carried exactly — never through a JS `number` — so values past `Number.MAX_SAFE_INTEGER` keep their identity:

| TypeScript | Dafny | Lean |
|-----------|-------|------|
| `32n` | `32` (int) | `32` (Int) |
| `0xffffn` | `65535` (int) | `65535` (Int) |
| `0x20000000000001n` | `9007199254740993` (int) | `9007199254740993` (Int) |

**Bitwise operators (Dafny only):** Since Dafny's `int` has no native bitwise ops, they are translated to arithmetic when the right operand is a literal:

| TypeScript | Dafny |
|-----------|-------|
| `x >> 32n` | `x / 4294967296` |
| `x << 8n` | `x * 256` |
| `x & 0xffffffffn` | `x % 4294967296` (only when mask+1 is a power of 2) |

The shift factor and the mask modulus are computed exactly too, so wide operands (`x << 70n`, `x & 0xffffffffffffffffn`) fold correctly rather than through a double. See [`examples/bigintBits.ts`](examples/bigintBits.ts).

Lean backend does not yet support bitwise operators.

### 6.1.2 Constants

Module-level `const` declarations are extracted and emitted as constants in the backend:

```typescript
const MAPPED_PREFIX = 281470681743360
```

→ Dafny: `const MAPPED_PREFIX: int := 281470681743360`
→ Lean: `def MAPPED_PREFIX : Int := 281470681743360`

Constants are always extracted (even in `//@ verify` selective mode) so verified functions can reference them. The type is inferred from the initializer. Literal types (e.g., TypeScript inferring `281470681743360` instead of `number`) are widened to their base type.

### 6.1.3 Real Numbers

JavaScript has one numeric type (`number`, IEEE 754 doubles). LemmaScript maps `number` to `int` by default, but **non-integer numeric literals** (e.g., `0.8`, `3.14`) are typed as `real`:

Numeric literals are read using JavaScript's `Number` conversion, including
exponents and numeric separators. Emission expands the resulting shortest decimal
spelling without exponent syntax: `1e-10` becomes `0.0000000001`, and `1e21`
becomes `1000000000000000000000`. This is a mathematical-number model, not an
exact encoding of the binary64 value. Fractional module constants retain their
`real` type. Non-finite numeric literals are rejected.

| TypeScript | Dafny | Lean |
|-----------|-------|------|
| `42` | `42` (int) | `42` (Int) |
| `0.8` | `0.8` (real) | `0.8` (Float) |

**Mixed arithmetic:** When `int` and `real` operands appear in the same arithmetic expression, the `int` operand is coerced to `real` with `as real`:

```typescript
tokens.length * 0.8    // nat * real
```

→ Dafny: `(|tokens| as real * 0.8)`

**`Math.ceil` and `Math.floor`:** These convert `real` → `int`:

| TypeScript | Dafny | When |
|-----------|-------|------|
| `Math.ceil(x)` | `CeilReal(x)` | `x` is `real` |
| `Math.ceil(n)` | `n` (identity) | `n` is `int` |
| `Math.floor(x)` | `FloorReal(x)` | `x` is `real` |
| `Math.floor(a / b)` | `JSFloorDiv(a, b)` | `a`, `b` are `int` (legacy) |
| `Math.floor(n)` | `n` (identity) | `n` is `int` |
| `Math.trunc(x)` | `TruncReal(x)` | `x` is `real` |
| `Math.trunc(a / b)` | `JSTruncDiv(a, b)` | `a`, `b` are `int`/`nat` |
| `Math.round(x)` | `FloorReal(x + 0.5)` | `x` is `real` |
| `Math.trunc(n)` / `Math.round(n)` | `n` (identity) | `n` is `int`/`nat` |

`CeilReal`, `FloorReal`, and `TruncReal` are preamble helpers using Dafny's built-in `.Floor` on `real`:

```dafny
function FloorReal(x: real): int { x.Floor }
function CeilReal(x: real): int {
  if x == (x.Floor as real) then x.Floor else x.Floor + 1
}
function TruncReal(x: real): (t: int)
  ensures x >= 0.0 ==> t as real <= x < t as real + 1.0
  ensures x < 0.0 ==> t as real - 1.0 < x <= t as real
{
  if x >= 0.0 then x.Floor else -((-x).Floor)
}
```

`Math.round` rounds halfway ties toward `+Infinity`, as JS does (`Math.round(-2.5) == -2`). JS defines `Math.round` as the nearest integer without computing `x + 0.5` in binary64, so on any finite double it agrees with the exact `FloorReal(x + 0.5)`: `Math.round(0.49999999999999994)` is `0` in both, although `Math.floor(0.49999999999999994 + 0.5)` is `1` in JS. The model and JS can still differ when the argument expression itself rounds in binary64 (`Math.round(0.5 - 1e-17)` is `1` in JS and `0` in the model), as with any `real` arithmetic. A `bigint` argument (a JS `TypeError`) and a `real` argument on Lean are compile errors.

**Cross-file types:** When a verified function references a type imported from another file (e.g., `Module` from `../types`), `lsc` automatically resolves the type via ts-morph and generates the corresponding backend type declaration. Resolution is recursive — types referenced by resolved types are also extracted (e.g., resolving `Claim` also extracts `ClaimStatus`, `EmbeddedDecision`). Both record types and type aliases (string unions, discriminated unions) are resolved. `lsc` discovers the nearest `tsconfig.json` for module resolution. Built-in types (`Map`, `Set`, `Array`, etc.) are excluded.

### 6.2 String Literals as Constructors

When the expected type is a named string-literal union (e.g., `type State = "idle" | "connecting"`), string literals map to constructors and comparisons map to constructor equality:

| TypeScript | Lean | Dafny |
|-----------|------|-------|
| `state === "idle"` | `state = .idle` | `state.idle?` |
| `"connecting"` (as value) | `.connecting` | `State.connecting` |

The same coercion applies in ternary branches, record fields, return values, call arguments, and variable assignments, including through aliases and optional payloads.

### 6.3 Discriminated Unions

Discriminated unions with data fields map to:
- Lean: `inductive` with constructor arguments
- Dafny: `datatype` with constructor arguments

```typescript
type Packet =
  | { tag: "syn"; seq: number }
  | { tag: "ack"; seq: number }
  | { tag: "data"; seq: number; len: number }
  | { tag: "fin" }
```

Generated (Lean):

```lean
inductive Packet where
  | syn (seq : Int) : Packet
  | ack (seq : Int) : Packet
  | data (seq : Int) (len : Int) : Packet
  | fin : Packet
deriving Repr, Inhabited
```

Generated (Dafny):

```dafny
datatype Packet = syn(seq: int) | ack(seq: int) | data(seq: int, len: int) | fin
```

**Single-variant unions** are supported. TypeScript collapses `type X = | { kind: 'Foo'; ... }` to a plain object type, so `lsc` detects single-variant unions by checking for `|` syntax in the source declaration text combined with a string-literal discriminant field.

```typescript
type MultiAction =
  | { kind: 'SingleAction'; projectId: string; action: Action }
```

→ Dafny: `datatype MultiAction = SingleAction(projectId: string, action: Action)`

**Ensures with discriminated unions** — specs that condition on the variant use `match`:

```typescript
//@ ensures pkt.tag === "syn" ==> \result === pkt.seq
//@ ensures pkt.tag === "data" ==> \result === state + pkt.len
```

→ (Lean):

```lean
ensures match pkt with
  | .syn seq => res = seq
  | .data _ len => res = state + len
  | _ => True
```

→ (Dafny):

```dafny
  ensures pkt.syn? ==> res == pkt.seq
  ensures pkt.data? ==> res == state + pkt.len
```

### 6.4 Record/Object Types

TS interfaces and object types map to:
- Lean: `structure` with field projection
- Dafny: `datatype` with single constructor

```typescript
interface EffectState {
  res: boolean;
  done: boolean;
  rec: boolean;
}
```

Generated (Lean):

```lean
structure EffectState where
  res : Bool
  done : Bool
  rec : Bool
deriving Repr, Inhabited, DecidableEq
```

Generated (Dafny):

```dafny
datatype EffectState = EffectState(res: bool, done: bool, rec: bool)
```

**Field access** passes through directly: `state.res` → `state.res` (both backends).

**Structural assignability:** Backend record types remain nominal; LemmaScript
does not implement general TypeScript structural subtyping. The supported
exception is the type-directed projection of a narrowed discriminated-union arm
into a named record parameter described in §4.4.

**Object literals:**

```typescript
return { res: true, done: true, rec: true };
```

→ Lean: `return { res := true, done := true, rec := true }`
→ Dafny: `return EffectState(true, true, true);`

**Spread update** (`{ ...obj, f: v }`) maps to functional record update in both backends. **Object-spread merge** (`{ ...base, ...over }`, multiple sources) expands field-wise against the result record type: an override field wins when present, else the base shows through; for optional fields presence is decided at runtime (`Some?`), and an optional override operand guards the whole merge. Both operands need a known record type. See [`examples/spreadMerge.ts`](examples/spreadMerge.ts).

**Record index by enum key** (`rec[k]`, `k` ranging over field names) lowers so the dynamic access verifies like a static one: a named string-union key becomes `match k { case f => rec.f }`; an inline union key (`"a" | "b"`) becomes an equality chain `if k === "a" then rec.a else …`. The chain/match covers exactly the key's members, so a key that is a subset of the fields stays sound. See [`examples/recordIndexByEnum.ts`](examples/recordIndexByEnum.ts).

**Inline object types:** Anonymous object types in interface fields (e.g., `decision?: { decision: string; rationale: string }`) are extracted as named datatypes with synthetic names (e.g., `SpecEntryDecision`). The parent field references the generated name.

**Anonymous return types:** Functions returning inline object types (e.g., `(): { modules: Module[]; claims: Claim[] }`) get a synthetic return type (e.g., `ParseSpecYamlResult`). Named type aliases (e.g., `type Foo = { ... }`) are resolved by their alias name instead.

**Record constructor padding (Dafny):** When an object literal has fewer fields than the target datatype (e.g., TS code omits optional fields), missing optional fields are filled with `None` for `Option` or `Nullish.Undefined` for `Nullish`. The emitter matches provided fields by name against the datatype declaration.

**Optional field coercion:** When a concrete non-optional value is assigned to an `Option<T>` field in a record constructor (e.g., `createdAt: now` where `now: int`), resolve wraps it in `Some`; `unknown` and `void` values are left as-is. A `Nullish<T>` field instead wraps present values in `Value` and preserves `Null`/`Undefined` separately.

### 6.5 Type Mapping Implementation

Type mapping logic lives in `types.ts`: `parseTsType(tsType: string): Ty`. Each emitter has its own `Ty → string` function (`tyToLean` in `lean-emit.ts`, `tyToDafny` in `dafny-emit.ts`).

### 6.6 Full Examples

**Example 1: State machine (enum-like, no data)**

String literal unions with no data use `if` with constructor equality.

```typescript
type State = "idle" | "connecting" | "connected" | "closing"
type Event = "connect" | "ack" | "close" | "timeout"

function transition(state: State, event: Event): State {
  //@ ensures event === "timeout" ==> \result === "idle"
  if (state === "idle" && event === "connect") return "connecting";
  if (state === "connecting" && event === "ack") return "connected";
  if (state === "connected" && event === "close") return "closing";
  if (state === "closing" && event === "ack") return "idle";
  if (event === "timeout") return "idle";
  return state;
}

function runSession(events: Event[]): State {
  //@ type i nat
  //@ requires events.length > 0
  //@ requires lastEvent(events) === "timeout"
  //@ ensures \result === "idle"
  let state: State = "idle";
  let i = 0;
  while (i < events.length) {
    //@ invariant i <= events.length
    //@ invariant i > 0 && events[i - 1] === "timeout" ==> state === "idle"
    //@ decreases events.length - i
    state = transition(state, events[i]);
    i = i + 1;
  }
  return state;
}
```

Both backends verify this. Lean uses `velvet_vcgen [runSession] with finish` to discharge the VCs, including the inter-method call; `transition` supplies its pure mirror with `finish [Pure.transition]`. Dafny's Z3 verifier handles it directly.

**Example 2: Packet processing (discriminated union with data)**

```typescript
type Packet =
  | { tag: "syn"; seq: number }
  | { tag: "ack"; seq: number }
  | { tag: "data"; seq: number; len: number }
  | { tag: "fin" }

function nextSeq(state: number, pkt: Packet): number {
  //@ ensures pkt.tag === "syn" ==> \result === pkt.seq
  //@ ensures pkt.tag === "data" ==> \result === state + pkt.len
  //@ ensures pkt.tag === "fin" ==> \result === state
  if (pkt.tag === "syn") return pkt.seq;
  if (pkt.tag === "ack") return state;
  if (pkt.tag === "data") return state + pkt.len;
  return state;
}
```

Both backends generate `match` for the body and ensures. Both verify automatically.

---

## 7. `lsc` CLI

```
lsc gen [--backend=lean|dafny] [--jsonl] <file.ts> [file2.ts…]   — generate verification artifacts
lsc gen-check [--backend=dafny] <file.ts>                         — gen + additions-only check, no verify (Dafny only)
lsc check [--backend=lean|dafny] <file.ts>                        — gen + verify
lsc regen --backend=dafny <file.ts>                               — regenerate with three-way merge (Dafny only)
lsc extract [--jsonl] <file.ts> [file2.ts…]                       — print Raw IR JSON (debugging)
lsc info <file.ts>                                                — write a JSON summary of verified functions (backend-neutral)
lsc info --typed [--bodies] [--axioms] [--jsonl] <file.ts> [file2.ts…] — print the machine-readable Typed IR contract (stdout)
lsc config [<file.ts>]                                            — print discovered config and effective options
lsc claimcheck [<file.ts>]                                        — check //@ contract prose vs //@ ensures (forwards to lemmascript-claimcheck)
lsc runs [--json]                                                 — report what verification caught, from the run log (§7.8)
lsc version                                                       — print the lemmascript package version
```

Default backend is Dafny. `extract` and `info` are backend-neutral and always run, regardless of any `//@ backend` directive. With no `<file.ts>`, `gen`, `gen-check`, and `check` batch over the files listed in `LemmaScript-files.txt`.

Within a batch or multi-file invocation, files in the same tsconfig's source graph share one fully loaded
TypeScript project, including ambient declarations and module augmentations.
Files outside that graph or without a tsconfig use isolated projects. Reuse lasts
only for that CLI invocation; per-file LemmaScript options are still resolved separately.

**Flags:**
- `--backend=lean|dafny` — select the backend (default Dafny).
- `--config=<path>` — use a specific `lemmascript.json` instead of nearest-ancestor discovery.
- `--jsonl` — valid with `extract`, `info --typed`, and `gen` (with one or more file arguments; required for multiple files with `extract` and `info --typed`). Prints one JSON object per input file to stdout in order: `{"file":…,"ok":true,"exitCode":0,"result":…}` on success or `{"file":…,"ok":false,"exitCode":1,"error":…}` on failure. Continues past per-file failures and exits `1` if any file failed.
- `--time-limit=<seconds>` — per-VC verification time limit (Dafny: `--verification-time-limit`). `--verification-time-limit=<seconds>` is accepted as an alias.
- `--extra-flags=<string>` — extra flags forwarded verbatim to the backend prover.
- `--slow` — in batch mode, verify entries whose manifest timeout exceeds 60s (otherwise those get `gen-check`, unless `--time-limit` is supplied).

**Environment:** `LSC_RUN_LOG=false` turns the run log (§7.7) off for one invocation; `true` or unset leaves it to `run-log` in `lemmascript.json`. Any other value is an error. It is the only environment variable `lsc` reads.

In batch mode, `--time-limit` and `--extra-flags` independently override the
corresponding manifest values; omitted options retain the per-entry settings.
For Dafny `check`, an explicit timeout enables verification even above 60s without `--slow`.
`--extra-flags=` clears the manifest flags. Repeating either flag is an error.

### 7.1 `gen`

- **Lean:** writes `foo.types.lean` + `foo.def.lean`
- **Dafny:** writes `foo.dfy.gen`, seeds `foo.dfy` if missing; `proof-dir` may relocate both

### 7.2 `check`

- **Lean:** gen + `lake build` (checks `.def.lean` + `.proof.lean` + `.spec.lean`)
- **Dafny:** gen + additions-only check + `dafny verify`; the run is recorded in the run log (§7.7)

### 7.3 `regen` (Dafny only)

Three-way merge when generated code changes. See [SPEC_DAFNY.md](SPEC_DAFNY.md). Each run, including a conflict or additions-only failure, is recorded in the run log (§7.7).

### 7.4 `info`

Extract-only (no resolve/transform/emit). Writes `foo.ts.json` next to the source, mapping each top-level function and class method (`ClassName.method`) to its signature and original `//@ requires` / `//@ ensures` / `//@ decreases` clause text. Backend-neutral.

### 7.5 `info --typed`

The machine-readable contract for satellite tools (e.g. differential/property
testers): runs the front half of the pipeline (extract → resolve → narrow →
autohavoc) and prints one JSON document to stdout — no file is written.
Versioned by a top-level `schema` field (currently `1`) and stamped with the
`lemmascript` package version for satellite version handshakes.

Per module: resolved `typeDecls` (with field order and pre-computed types),
`externs`, `constants`, and per function/class-method: parameter and return
types as structured type trees, `requires`/`ensures` as resolved typed spec
ASTs, `decreases`, `//@ contract` prose, `exported`, purity/`autohavoc` flags,
and `bodyKinds` — a census of statement/expression kinds appearing in the body
(with `assume` reported distinctly from `assert`), so consumers can classify
functions (havoc/assume usage) without receiving bodies. With `--bodies`, each
function and class method also includes its `body` as a `TStmt[]` after
narrowing and autohavoc.

The top-level `options` object is the effective config after file overrides. The
`dafny` section carries `emittedNames` (the source-name → emitted-Dafny-name
map from an in-memory Dafny emission, so consumers never re-derive mangling
rules). With `--axioms`, the `dafny` section also resolves active
`dafny-preambles` includes and emits `genPath` / `dfyPath` (resolved companion
paths respecting `proof-dir`), `genHash` (SHA-256 hex digest of the freshly
emitted `.dfy.gen` text so external tools can detect stale artifacts),
`verifyFlags` (the Dafny verifier flags matching `lsc check`), `axioms` (every
active `{:axiom}` from emitted `extern`s and built-in preambles, with
Dafny-level `kind`, `source`, `typeParams`, `params`, `returnType`, `returns`,
and `requires`), and `unprobedAxioms` (line and file locations of any
`{:axiom}` or `@Axiom` tokens inside user `dafny-preambles` overrides). If
emission (or `--axioms` preamble resolution) fails, `dafny` degrades to
`{ "error": … }` without failing the command. Backend-neutral otherwise; the
file's `//@ backend` directive is reported as `backendDirective`.

### 7.6 Project configuration: `lemmascript.json`

For each source file, `lsc` discovers the nearest `lemmascript.json` at or above
it; absent means current behavior. Unknown keys and bad values are errors.

| Key | Values | Default | File override |
|---|---|---|---|
| `extern-default` | `pure` \| `impure` | `pure` | yes |
| `safe-slice` | boolean | `false` | yes |
| `proof-dir` | relative path | source directory | no (Dafny only) |
| `proof-files` | source path → array of `.dfy` paths, relative to the config | `{}` | no (Dafny only) |
| `string-semantics` | `unicode-scalar` \| `javascript-utf16` | `unicode-scalar` | yes (Dafny only) |
| `dafny-library` | `stdlib` \| `local` | `stdlib` | yes (Dafny only) |
| `dafny-preambles` | preamble key → `{ include?, inline? }` | `{}` | no (Dafny only) |
| `run-log` | boolean | `true` | no (Dafny only) |
| `unread-annotations` | `off` \| `warn` \| `error` | `warn` | yes |
| `pure-ensures` | `lemma` \| `inline` | `lemma` | yes (Dafny only) |

Eligible settings use `//@ option <key> <value>` before the first source
statement. File values override project values; duplicates are errors.
`proof-dir` mirrors the source's config-relative path under its configured root
(see SPEC_DAFNY.md §1). `string-semantics` selects which model of JavaScript strings a
Dafny proof is made under (SPEC_DAFNY.md §4). A source file and the source files it
imports, directly or indirectly, must use the same `string-semantics` value after
project settings and file overrides are combined. Declaration files (`.d.ts`)
are excluded from this comparison. If values differ, `lsc` reports both files
and stops before generating Dafny.
`dafny-library` selects standard-library
or generated local helpers for `filter`, `every`, and `reduce`. UTF-16 requires an explicit
`"dafny-library": "local"`; omitting it keeps the `stdlib` default and reports an incompatibility.
Unicode-scalar strings support either library choice. `dafny-preambles` overrides individual Dafny helper preambles by `PREAMBLE_CODE` identifier (via a `.dfy` `include` path relative to `lemmascript.json` and/or an `inline` snippet; see [DESIGN_PREAMBLES.md](DESIGN_PREAMBLES.md) and SPEC_DAFNY.md §4). `pure-ensures` selects whether `//@ ensures` on locally defined pure functions (including `//@ pure` `function by method`) emits a companion `<fn>_ensures` lemma (`lemma`, default) or checked inline `ensures` clauses on the Dafny `function` declaration (`inline`, omitting `<fn>_ensures`); per-function `//@ inline-ensures` and `//@ lemma-ensures` override file and project settings (`per-function > //@ option > lemmascript.json > lemma`). `lsc config foo.ts` prints the config path, effective
options, and resolved Dafny artifact directory; `lsc config` reports defaults
from the current directory. `backend` is deliberately not a config option.

To use JavaScript UTF-16 string semantics in a standalone file, add these
directives before its first statement. These overrides are not needed for the
default `unicode-scalar` mode:

```typescript
//@ backend dafny
//@ option string-semantics javascript-utf16
//@ option dafny-library local
```

See [examples/utf16.ts](examples/utf16.ts) and its Dafny proof. Compatibility is checked
after project values and file directives are merged. Collection libraries may differ
between files; unlike the string model, they do not change the meaning of contracts.

### 7.7 Run log

Every Dafny `check` and `regen` appends one JSON record to `.lemmascript/runs.jsonl`, in the
directory of the selected `lemmascript.json` (else of the nearest `LemmaScript-files.txt`, else
the source's git root, else the current directory), and stores the source as
`.lemmascript/blobs/<hash>.ts`. The directory contains a
`.gitignore` of `*`, so it never appears in `git status`. A record names the file, the command,
the stage where the run stopped (`ok`, `verify`, `resolve`, `diff`, `conflict`), the members that
passed and failed, hashes of the `.ts` and Dafny proof inputs, and `partial: true` when the run
did not report on every member. `dfyHash` covers the main `.dfy` plus the normalized relative
paths and contents of its registered `proof-files`, independent of registration order; without
extra files it retains the original single-file hash. Logging never changes `lsc` output or exit codes.

```json
{ "run-log": false }
```

turns it off for a project; `LSC_RUN_LOG=false` turns it off for one run.

### 7.8 `runs`

`lsc runs [--json] [--config=<path>]` reads the run log (§7.7) found from the current directory
and reports **catches**: failures that a later run fixed, one per TypeScript function (a function
fails while it or its `_ensures` lemma fails, and is fixed when both pass; lsc's generated helpers
are left out). Each catch compares its
first failing run with its passing run: a changed `.ts` is a `source-fix`, a change to only the
Dafny proof inputs is `proof`, and no change is `flaky`. A `source-fix` also carries the diff of the two `.ts`
snapshots and a hint: `code` or `spec` (`requires`/`ensures`/`contract` lines) changed, both
(`mixed`), or only proof scaffolding (`proof`). Failures still failing are listed as open; failures
whose function disappeared are dropped. A member absent from a partial run is never dropped.

Text output summarises the log in local time; `--json` gives the full report, with UTC times and
the diff evidence. The diff needs `git`: without it, or without a snapshot, the diff and hint are
`null` (with a warning on stderr when `git` is the cause). Log lines that cannot be read are skipped.
`lsc runs` reads an existing log even when recording is turned off.

---

## 8. Pipeline

Seven-phase pipeline:

```
extract → resolve → narrow (+ checked-reads) → alias-check → transform → peephole → emit
```

Each phase (and the three intermediate representations — Raw IR, Typed IR, IR) is documented in [TOOLS.md](TOOLS.md#pipeline).

---

## 9. Not Yet Supported

The following TS features are not yet handled by the toolchain:

- `await` / true async — a `Promise<T>`-returning function with an `await` in its body is unmodellable. An `async` function with **no** `await` is supported: its `Promise<T>` return type is unwrapped to `T` (the wrapper is just calling convention), so the body verifies normally.
- **IEEE 754 semantics.** `number` is modeled as a mathematical integer (or, where annotated, an exact `real` — §6.1.3), never as a double, so double-specific behavior is outside the model and *not* covered by a proof: there is no 53-bit precision bound (`2**53 + 1 !== 2**53` is provable in the model, false at runtime), Dafny's `real` is exact rather than rounding (`0.1 + 0.2 == 0.3` verifies), `NaN`/`Infinity`/`-0` have no representation (a possibly-zero divisor is a proof obligation, not `Infinity`), and bitwise operators on `number` get the unbounded lowering of §6.1.1 with no int32 wrap. The pieces that *are* JS-faithful are called out where they occur: real `/` (§6.1.3), `JSRem` for `%`, `JSTruncDiv` for `bigint /`, `JSFloorDiv` for `Math.floor(a / b)`, `JSTruncDiv` for `Math.trunc(a / b)`, and ties toward `+Infinity` in `Math.round`. `**`, `>>>`, and `Math.sqrt`/`pow` have no lowering at all.
- Error reporting (mapping prover errors to TS source locations)
