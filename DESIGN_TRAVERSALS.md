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

## Available traversals

### Raw IR (`tools/src/rawir.ts`)

| Helper | Shape | Notes |
|---|---|---|
| `forEachRawExprChild(e, onExpr, onStmt?)` | Shallow walk | Visits all child `RawExpr`s (including `optChain.chain`, `emptyCollection.initElems`, `lambda` param defaults); enters block-lambda bodies only when `onStmt` is provided. |
| `forEachRawStmtChild(s, onExpr?, onStmt?)` | Shallow walk | Visits direct `RawExpr` and `RawStmt` children. Spec strings (`assert`, `ghostLet`, `ghostAssign`, loop specs) are strings on Raw IR, not `RawExpr`s. |
| `walkRawStmts(stmts, onStmt?, onExpr?)` | Recursive walk | Visits every `RawStmt` in `stmts`. When `onExpr` is omitted, stays in statement blocks (never enters lambdas). When `onExpr` is provided, visits every `RawExpr` and descends into block-lambda bodies. |

### Types and Typed IR (`tools/src/typedir.ts`)

| Helper | Shape | Notes |
|---|---|---|
| `forEachTyChild(ty, onTy)` | Shallow walk | Visits direct `Ty` children (`array`, `set`, `tuple`, `map`, `optional`, `nullish`, `fn`). Exhaustive. |
| `forEachTExprChild(e, onExpr, onStmt?)` | Shallow walk | Visits all direct `TExpr` children (including `optChain.chain` and `lambda` param defaults); enters `lambda.body` only when `onStmt` is provided. |
| `forEachTStmtChild(s, onExpr?, onStmt?, includeSpecs = true)` | Shallow walk | Visits direct `TExpr` and `TStmt` children; skips loop `invariants`/`decreases`/`doneWith` when `includeSpecs` is `false`. |
| `mapTExprChildren(e, onExpr, onStmts?)` | Shallow map | Rebuilds `e` by mapping every direct `TExpr` child (including `lambda` param defaults); maps `lambda.body` only when `onStmts` is provided. |
| `mapTStmtChildren(s, onExpr, onStmts, includeSpecs = true)` | Shallow map | Rebuilds `s` by mapping every direct `TExpr` child and child `TStmt[]` block. |
| `mapTExpr(e, f)` / `mapTStmt(s, f)` | Top-down map | Calls `f(e)`; returning non-null replaces `e` and stops recursion, `null` recurses into children (including `lambda` defaults and bodies). |
| `anyTExpr(e, pred, enterQuantifiers = false)` | Recursive query | True if `pred` holds on `e` or any descendant. Skips `lambda`; enters `forall`/`exists` only when `enterQuantifiers` is `true`. |
| `anyTStmt(stmts, onStmt, onExpr?, includeSpecs = false)` | Recursive query | Walks statement trees; tests `onStmt` on every `TStmt` and optional `onExpr` on direct `TExpr` children (not recursive inside expressions unless `onExpr` recurses, e.g. via `anyTExpr`). |

### Lowered IR (`tools/src/ir.ts`)

| Helper | Shape | Notes |
|---|---|---|
| `forEachExprChild(e, onExpr, onStmt?)` | Shallow walk | Visits all direct `Expr` children; enters `lambda.body` only when `onStmt` is provided. |
| `forEachStmtChild(s, onExpr?, onStmt?, includeSpecs = true)` | Shallow walk | Visits direct `Expr` and `Stmt` children; skips loop `invariants`/`decreasing`/`doneWith` when `includeSpecs` is `false`. |
| `mapExprChildren(e, onExpr, onStmts?)` | Shallow map | Rebuilds `e` by mapping direct `Expr` children; maps `lambda.body` only when `onStmts` is provided. |
| `mapStmtChildren(s, onExpr, onStmts, includeSpecs = true)` | Shallow map | Rebuilds `s` by mapping direct `Expr` children and child `Stmt[]` blocks. |
| `mapExpr(e, f)` / `mapStmt(s, f)` | Top-down map | Like `mapTExpr`/`mapTStmt`, except `mapExpr` **does not** descend into `lambda` bodies (capture-avoiding substitutions handle `lambda` explicitly in `f`). |
| `anyExpr(e, pred)` / `anyExprInStmt` / `anyExprInStmts` | Recursive query | Walks every `Expr` including inside `lambda` bodies and loop specs. |
| `usesName`, `usesNameInStmts`, `capturesResult`, `bindsNameInStmts`, `usesNameInDecl` | Name queries | Hygiene queries shared by both emitters, built on `anyExpr` and `forEachStmtChild`. |

## Traversal boundaries and gotchas

Replacing a hand-written switch with a complete child combinator can widen what
a pass inspects. Before delegating to a shared combinator, check four
boundaries:

1. **`optChain.chain`, `emptyCollection.initElems`, and `lambda` param defaults.**
   The shallow combinators visit all of these. Passes whose semantics depend on
   stopping earlier must guard them explicitly before delegating — for example:
   - `narrow.ts:containsMethodCall` and `autohavoc.ts` (`forEachChildExpr`,
     `rewriteExpr`) visit only `e.obj` on `optChain` so chain call arguments are
     not rewritten or misclassified as hoisted calls.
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
