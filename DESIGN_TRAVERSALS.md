# DESIGN_TRAVERSALS — Shared IR traversals

Implemented in [PR #546](https://github.com/midspiral/LemmaScript/pull/546).

Each of the three IR modules ([rawir.ts](tools/src/rawir.ts),
[typedir.ts](tools/src/typedir.ts), [ir.ts](tools/src/ir.ts)) owns the
structural child combinators for its AST types. Compiler passes delegate
boilerplate recursion there instead of maintaining private `switch (*.kind)`
walkers.

## Why shallow child combinators

Passes over LemmaScript's IRs have genuinely different control flow:

- **Order:** `narrow` and `peephole` rewrite bottom-up; `transform` substitutions
  run top-down.
- **Scoping:** `checked-reads`, `narrow-checks`, and `alias-check-pass` thread
  lexical environments or liveness across statement lists and binders.
- **Splicing:** `autohavoc` and `matchToIfChains` expand a single statement into
  a list (e.g. hoisting contracted sinks before a statement).
- **Selective skips:** several passes intentionally stop at specific children
  (for example, `narrow` does not re-walk `someMatch.scrutinee`).

A single recursive `mapExpr` cannot express all four patterns cleanly. Instead,
each IR exports **one-level** child combinators (`forEach*Child` for read-only
walks, `map*Children` for structural rebuilds), plus small recursive helpers
(`walkRawStmts`, `map*`, `any*`) built on top of them. Each pass writes cases
only for the variants it handles specially and delegates the rest.

Every canonical combinator is compile-time exhaustive: `map*Children` via its
return type, and `forEach*Child` via `default: { const _: never = ...; }`.
Adding a new IR variant fails `tsc` in the IR module instead of silently falling
through `default:` branches across passes.

## Parameter conventions

All three IR modules follow the same callback naming, with `E` / `S` standing
for that IR's expression and statement types (`RawExpr`/`RawStmt`,
`TExpr`/`TStmt`, or `Expr`/`Stmt`):

- **`onExpr`** — invoked on each **direct** expression child:
  - `(c: E) => void` in `forEach*Child` and `walkRawStmts`
  - `(c: E) => E` in `map*Children` (returns the replacement child)
  - `(e: E) => boolean` in `anyTStmt` (short-circuits on `true`; non-recursive
    inside expressions unless your callback recurses, e.g. via `anyTExpr`)
- **`onStmt` (singular)** — `(s: S) => void` (or `=> boolean` in `anyTStmt`),
  invoked once per child statement in read-only walks.
- **`onStmts` (plural)** — `(ss: S[]) => S[]`, invoked once per child statement
  **block** (`then`, `else`, loop `body`, `switch`/`match` arms, `lambda.body`)
  in `map*Children`. Taking the whole block lets passes splice 1 statement into
  many (e.g. hoisting in `autohavoc`) or thread sequential `let` scopes across
  a block (`checked-reads`).
- **`onTy`** — `(c: Ty) => void`, invoked on each direct type child in
  `forEachTyChild`.
- **`f`** — `(e: E) => E | null` in top-down `mapExpr`/`mapStmt` and
  `mapTExpr`/`mapTStmt`: return a replacement node to stop descending, or `null`
  to recurse into children.
- **`pred`** — `(e: E) => boolean` in `anyTExpr`/`anyExpr*`, tested on every
  visited expression (short-circuits on `true`).

### Optionality and parameter order

Omitting an optional callback (or passing `undefined`) **skips** that category
of children:

- On **`forEach*ExprChild(e, onExpr, onStmt?)`** and
  **`map*ExprChildren(e, onExpr, onStmts?)`**: `onExpr` is required; the
  statement callback is optional and is used **only** for block-bodied `lambda`
  statements. Omit it to skip block-bodied lambdas' statements (in Raw IR,
  `onExpr` still visits expression-bodied lambdas such as `x => x + 1`).
- On **`forEach*StmtChild(s, onExpr?, onStmt?, includeSpecs = true)`**: both
  callbacks are optional so statement-only passes can write
  `forEachStmtChild(s, undefined, visitStmt, false)` and expression-only passes
  can write `forEachTStmtChild(s, visitExpr)`.
- On **`map*StmtChildren(s, onExpr, onStmts, includeSpecs = true)`**: both
  callbacks are required because rebuilding a statement must handle both its
  expressions and its child blocks (pass `e => e` when rewriting statements
  only).
- On **`walkRawStmts(stmts, onStmt?, onExpr?)`** and
  **`anyTStmt(stmts, onStmt, onExpr?, includeSpecs = false)`**: the **statement**
  callback comes first because these are statement-list entry points. Passing
  `undefined` for `onStmt` in `walkRawStmts(stmts, undefined, visitExpr)` visits
  only expressions; omitting `onExpr` in `walkRawStmts(stmts, visitStmt)` visits
  only statement blocks (never entering lambdas).

### Usage patterns

```ts
// 1. Statement-only read walk (no expressions, no loop specs):
const walk = (s: Stmt): void => {
  if (s.kind === "assign") assigned.add(s.target);
  forEachStmtChild(s, undefined, walk, false);
};
stmts.forEach(walk);

// 2. Bottom-up rebuild with selective skip and block-level splicing:
function rewriteStmt(s: TStmt): TStmt[] {
  const hoisted: TStmt[] = [];
  if (s.kind === "if") {
    const cond = rewriteCond(s.cond, hoisted);
    return [...hoisted, { ...s, cond, then: rewriteStmts(s.then), else: rewriteStmts(s.else) }];
  }
  const next = mapTStmtChildren(s, e => rewriteExpr(e, hoisted), rewriteStmts, false);
  return [...hoisted, next];
}

// 3. Expression-only recursive walk across Raw IR (including block lambdas):
walkRawStmts(stmts, undefined, e => {
  if (e.kind === "havoc") found = true;
});
```

## Available traversals

### Raw IR (`tools/src/rawir.ts`)

```ts
forEachRawExprChild(e: RawExpr, onExpr: (c: RawExpr) => void, onStmt?: (s: RawStmt) => void): void
forEachRawStmtChild(s: RawStmt, onExpr?: (e: RawExpr) => void, onStmt?: (c: RawStmt) => void): void
walkRawStmts(stmts: readonly RawStmt[], onStmt?: (s: RawStmt) => void, onExpr?: (e: RawExpr) => void): void
```

- `forEachRawExprChild` visits all direct `RawExpr` children (including
  `optChain.chain`, `emptyCollection.initElems`, and `lambda` param defaults);
  enters block-lambda bodies only when `onStmt` is provided.
- `forEachRawStmtChild` visits direct `RawExpr` and `RawStmt` children. Spec
  annotations (`assert`, `ghostLet`, `ghostAssign`, loop specs) are strings on
  Raw IR, not `RawExpr`s.
- `walkRawStmts` walks `stmts` recursively. Without `onExpr`, it visits only
  statement blocks; with `onExpr`, it visits every `RawExpr` and descends into
  block-lambda bodies.

### Types and Typed IR (`tools/src/typedir.ts`)

```ts
forEachTyChild(ty: Ty, onTy: (c: Ty) => void): void
forEachTExprChild(e: TExpr, onExpr: (c: TExpr) => void, onStmt?: (s: TStmt) => void): void
forEachTStmtChild(s: TStmt, onExpr?: (e: TExpr) => void, onStmt?: (c: TStmt) => void, includeSpecs = true): void
mapTExprChildren(e: TExpr, onExpr: (c: TExpr) => TExpr, onStmts?: (ss: TStmt[]) => TStmt[]): TExpr
mapTStmtChildren(s: TStmt, onExpr: (e: TExpr) => TExpr, onStmts: (ss: TStmt[]) => TStmt[], includeSpecs = true): TStmt
mapTExpr(e: TExpr, f: (e: TExpr) => TExpr | null): TExpr
mapTStmt(s: TStmt, f: (e: TExpr) => TExpr | null): TStmt
anyTExpr(e: TExpr, pred: (x: TExpr) => boolean, enterQuantifiers = false): boolean
anyTStmt(stmts: readonly TStmt[], onStmt: (s: TStmt) => boolean, onExpr?: (e: TExpr) => boolean, includeSpecs = false): boolean
```

- `forEachTyChild` visits direct `Ty` children (`array`, `set`, `tuple`, `map`,
  `optional`, `nullish`, `fn`).
- `forEachTExprChild` / `mapTExprChildren` visit or rebuild every direct
  `TExpr` child (including `optChain.chain` and `lambda` param defaults); they
  touch `lambda.body` only when `onStmt` / `onStmts` is provided.
- `forEachTStmtChild` / `mapTStmtChildren` skip loop `invariants`, `decreases`,
  and `doneWith` when `includeSpecs` is `false`.
- `mapTExpr` / `mapTStmt` perform top-down expression replacement across
  expressions and statements, descending into `lambda` defaults and bodies.
- `anyTExpr` skips `lambda`, and enters `forall`/`exists` only when
  `enterQuantifiers` is `true`.
- `anyTStmt` walks statements recursively and applies `onExpr` (if provided) to
  each statement's direct `TExpr` children.

### Lowered IR (`tools/src/ir.ts`)

```ts
forEachExprChild(e: Expr, onExpr: (c: Expr) => void, onStmt?: (s: Stmt) => void): void
forEachStmtChild(s: Stmt, onExpr?: (e: Expr) => void, onStmt?: (c: Stmt) => void, includeSpecs = true): void
mapExprChildren(e: Expr, onExpr: (c: Expr) => Expr, onStmts?: (ss: Stmt[]) => Stmt[]): Expr
mapStmtChildren(s: Stmt, onExpr: (e: Expr) => Expr, onStmts: (ss: Stmt[]) => Stmt[], includeSpecs = true): Stmt
mapExpr(e: Expr, f: (e: Expr) => Expr | null): Expr
mapStmt(s: Stmt, f: (e: Expr) => Expr | null): Stmt
anyExpr(e: Expr, pred: (e: Expr) => boolean): boolean
anyExprInStmt(s: Stmt, pred: (e: Expr) => boolean): boolean
anyExprInStmts(stmts: Stmt[], pred: (e: Expr) => boolean): boolean
```

- `forEachExprChild` / `mapExprChildren` and `forEachStmtChild` /
  `mapStmtChildren` mirror the Typed IR combinators (loop specs are
  `invariants`, `decreasing`, and `doneWith`).
- Unlike `mapTExpr`, **`mapExpr` does not descend into `lambda` bodies** —
  capture-avoiding rewrites handle `lambda` explicitly in `f`.
- `anyExpr` / `anyExprInStmt` / `anyExprInStmts` descend into `lambda` bodies
  and loop specs.
- Shared name-hygiene queries built on `anyExpr` and `forEachStmtChild`:
  `usesName`, `usesNameInStmts`, `capturesResult`, `bindsNameInStmts`, and
  `usesNameInDecl`.

## Traversal boundaries and gotchas

Replacing a hand-written switch with a complete child combinator can widen what
a pass inspects. Before delegating to a shared combinator, check four
boundaries:

1. **`optChain.chain`, `emptyCollection.initElems`, and `lambda` param defaults.**
   The shallow combinators visit all of these. Passes whose semantics depend on
   stopping earlier must guard them explicitly before delegating — for example:
   - `autohavoc.ts` visits only the receiver of a residual `optChain`.
     Normalized chains expose their arguments in the present arm of
     `someMatch`. For static builtins such as `Math.abs`, visit the arguments
     and preserve the resolved callee.
   - `resolve.ts:collectCallsStmts` skips `emptyCollection` and `optChain`
     (matching its pre-consolidation call-graph boundary).
   - `narrow.ts:recurseExpr` and `autohavoc.ts` handle `lambda` directly so
     parameter `defaultValue`s are not re-walked.

2. **Statement-only walks vs. lambda bodies.**
   `walkRawStmts(stmts, onStmt)` without `onExpr` stays in the enclosing
   function's statement blocks; passing `onExpr` also descends into block-lambda
   bodies and invokes `onStmt` there. If a check applies only to the enclosing
   function's own statements (such as `resolve.ts:isSyntacticallyPure` checking
   for `while`, `forof`, or mutable `let`), keep it in a separate `onExpr`-free
   walk rather than combining it with an expression walk.

3. **Loop specs and quantifiers.**
   `forEach*StmtChild` and `map*StmtChildren` default `includeSpecs = true`,
   while `anyTStmt` defaults `includeSpecs = false`. Executable-only passes
   (`autohavoc`, `place-lowering`, `transform.ts:findReassignedNames`) pass
   `includeSpecs = false`. Likewise, `anyTExpr` defaults
   `enterQuantifiers = false`; pass `true` when spec quantifiers must be
   inspected (e.g. `transform.ts:checkLeanWhileCondCalls`).

4. **Sequential scope threading.**
   Passes that extend a scope on `let`/`ghostLet` (`checked-reads`,
   `narrow-checks`) must keep sequential `for (const s of stmts)` loops at the
   block level and handle block-owning statements when sub-blocks need their own
   scope copy; delegate leaf/non-binding statements to `forEachTStmtChild` or
   `mapTStmtChildren`.

## Extending an IR or writing a new pass

- **Adding an IR variant:** update the canonical `forEach*Child` and
  `map*Children` switches in `rawir.ts`, `typedir.ts`, or `ir.ts` (`tsc` flags
  every missing case), then check only passes with custom semantics for that
  node.
- **Writing a new pass:** start from the recursive helpers (`walkRawStmts`,
  `map*`, `any*`) for simple queries/substitutions, or from `forEach*Child` /
  `map*Children` for custom-order, scoped, or splicing passes. Guard any
  intentional skip explicitly in 1–2 lines at the call site rather than writing
  a new full `switch (*.kind)`.

See [TOOLS.md](TOOLS.md#three-irs) for the IR overview and
[tools/tests/traversal-boundaries.test.ts](tools/tests/traversal-boundaries.test.ts)
for regression tests covering the subtle boundaries above.
