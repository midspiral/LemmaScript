# DESIGN_FLOW — Flow-sensitive narrowing facts in resolve

Implemented in [PR #566](https://github.com/midspiral/LemmaScript/pull/566)
(superseding `#564` and `#565`).

TypeScript refines types along control-flow edges — across `if`/`else`,
`switch`, early exits, definite assignments, loops, and `//@` specs — while
Dafny and Lean give every binding one storage type. Resolve tracks those
temporary refinements in [flow-facts.ts](tools/src/flow-facts.ts), separate
from the lexical environment.

For how structural rewriting (`someMatch`, `tagMatch`, `checked-reads.ts`)
turns resolved refinements into backend bindings, see
[ARCHITECTURE_NARROWING.md](ARCHITECTURE_NARROWING.md).

## Why outside `ts-morph`

[extract.ts](tools/src/extract.ts) uses `ts-morph` for *static* information —
declared parameter/return types, type declarations, const enums, and symbol
identity ([DESIGN_LEXICAL.md](DESIGN_LEXICAL.md)). Flow-sensitive narrowing
cannot be delegated to `ts-morph`'s `node.getType()` for five concrete reasons:

1. **TypeScript's control-flow narrowing is unsound for a verifier.**
   Even under `tsc --strict --noUncheckedIndexedAccess`, TypeScript accepts:

   ```ts
   function arrMut(xs: (number | undefined)[]): number {
     if (xs[0] !== undefined) {
       xs.pop();
       xs.sort();
       const y: number = xs[0]; // TS keeps xs[0]: number across pop/sort!
       return y;
     }
     return 0;
   }
   ```

   `arrMut([1])` returns `undefined` at runtime after `xs.pop()`, and
   `arrMut([1, undefined])` can return `undefined` after `xs.sort()`. TypeScript
   also trusts `as` casts, `any`, and unchecked user-defined type predicates
   (`x is T`). Any unsound narrowing in a verifier turns directly into a false
   proof in Dafny or Lean.

2. **TypeScript does not track map membership (`k in m`).**
   For `m: Record<string, number>`, default TypeScript types `m[k]` as `number`
   even when `k` is absent; under `--noUncheckedIndexedAccess`, `tsc` rejects
   `if (k in m) { return m[k]; }` with `Type 'number | undefined' is not
   assignable to type 'number'`. LemmaScript models `Record<K, V>` as a partial
   map where `m[k]` is `Option<V>` unless `k in m` is established and not
   invalidated by assignments, `delete`, `clear`, or resizing calls on `k`'s
   container (`xs.length in m` vs `xs.push(0)`).

3. **Specifications (`//@`) are comments invisible to `ts-morph`.**
   `//@ requires`, `//@ invariant`, `//@ ensures`, `//@ assert`, and `//@ ghost`
   are parsed by [specparser.ts](tools/src/specparser.ts) into `RawExpr` with no
   TypeScript AST node behind them. Facts learned in annotations (`//@ requires
   k in m`, `//@ invariant k in m`, `//@ assert x !== undefined`, `ghostAssign`)
   must flow into both specs and executable code through one engine.

4. **Every narrowing must match a proof-carrying lowering.**
   Dafny and Lean give every binding a single storage type, so every narrowed
   read must be backed by a `someMatch`/`tagMatch` binder in
   [narrow.ts](tools/src/narrow.ts) or a `checkedUnwrap` in
   [checked-reads.ts](tools/src/checked-reads.ts) whose precondition the prover
   can discharge. Sharing [condition-facts.ts](tools/src/condition-facts.ts)
   between `flow-facts.ts` and `narrow.ts` keeps what resolve narrows aligned
   with what downstream passes can lower and prove.

5. **Decoupled Raw IR and brownfield `any`.**
   `extract.ts` is the only pass touching `ts-morph` (`Raw IR` is plain JSON,
   after desugaring `for` loops, destructuring/rest, `switch` fallthrough, and
   callback arguments). In brownfield TypeScript, `ts-morph`'s inferred types
   can also collapse complex imported shapes to `any`, erasing LemmaScript
   types (`nat`, `Nullish<T>` vs `Option<T>`, synthesized array-unions) — see
   [rawir.ts](tools/src/rawir.ts).

## State and operations

Lexical `Env` stores only declared storage types and callback metadata.
Active flow refinements live in an immutable `FlowState` with three
independent maps/lists:

- **`vars`**: refined types for simple variables (`x: T` where `Env` holds
  `T | undefined`, `T | null | undefined`, or a synthesized array-union).
- **`paths`**: refined types and/or union variants for pure access paths
  (`a.b.c`, and pure indexed paths like `rs[0].version` in spec contexts).
- **`indices`**: map-membership facts (`k in m` on pure `var`/field paths),
  learned from `if (k in m)`, `&&` chains, `//@ assert k in m`, and loop
  invariants.

Every fact kind moves through four pure operations in
[flow-facts.ts](tools/src/flow-facts.ts):

- **`assume(state, cond, truth, ctx)`** learns facts from a condition (`&&`
  chains when true; `||` chains when false via De Morgan), delegating
  condition semantics to [condition-facts.ts](tools/src/condition-facts.ts).
- **`invalidate(state, stmts, extraExpr?, opts?)`** drops every fact a
  statement block or head expression may falsify.
- **`join(a, b)` / `joinAll(exits)`** merges `FlowExit = FlowState | "terminated"`
  across `if`/`else` and `switch` branches.
- **`leaveScope(state, names)`** drops facts naming bindings that leave scope
  (block locals, loop variables, lambda and quantifier binders).

## Lattice and join invariants

`join` forms a bounded semilattice over `FlowExit`: `"terminated"` is bottom
(identity for `join`), so early returns or throws in one branch let the
surviving branch's facts flow forward without special cases.

Two subtleties keep `join` sound and associative:

1. **Independent presence and variant joins on `paths`.** A path entry may
   carry both presence narrowing (unwrapping `Option<U>`) and a union variant
   (`variant: "A"`). Joining two arms with the same variant must preserve the
   underlying presence entry too; otherwise `join(join(A, A), B)` drops
   presence that `join(A, join(A, B))` keeps. Presence and variant facts are
   therefore joined independently.
2. **Partial nullish narrowing (`weakerTy`).** Inside `if (x !== null)`, a
   nested `if (x !== undefined)` narrows one branch to `T` while the other
   stays `T | undefined` (`optional<T>`). Joining `T` with `optional<T>` keeps
   the weaker `optional<T>` refinement (for both `vars` and `paths`) instead
   of widening all the way back to `Nullish<T>`.

## Mutation and invalidation

A stale narrowing or `k in m` fact lets Dafny or Lean prove false contracts
(for example, folding `m[k] === undefined` to `false` after `k` was deleted
or resized out of `m`). `invalidate` runs after every statement and on loop
entry, covering assignments, `ghostAssign`, discriminant field writes, and
mutating collection calls.

Collection mutators are classified in one place — `BUILTINS` in
[builtins.ts](tools/src/builtins.ts) — along three tiers:

| Tier | Methods | What `invalidate` drops |
|---|---|---|
| `"order"` | `sort` | Element `paths` strictly below the receiver (`xs[0]`), while preserving `xs.length in m` and receiver presence (`box.xs`). |
| `"size"` | `push`, `pop`, `shift`, `unshift`, `splice`, `set`, `add` | Everything `"order"` drops, plus `indices` whose key touches the receiver (`xs.length in m`, `s.size in m`). |
| `"keys"` | `delete`, `clear` | Everything `"size"` drops, plus `indices` whose map `obj` matches the receiver (`k in m`). |

Receiver resolution in `invalidate` must stay sound across TypeScript wrapper
syntax without over-invalidating unrelated facts:

- **Transparent wrappers and chains.** Non-null assertions (`delete m![k]`,
  `xs!.push(0)`, `xs.push!(0)`, `xs?.push!(0)`), optional chains
  (`b?.xs.push(1)`, `xs.push?.(0)`), branching receivers
  (`(c ? m1 : m2).delete(k)`, `(m1 ?? m2).delete(k)`), chained mutators
  (`m.set(a, 1).delete(k)`), and subscripts (`grid[i].pop()`) all resolve to
  their mutated target(s). Dotted optional chains reconstruct the prefix
  (`b.xs`), so `b?.xs.push(1)` invalidates `b.xs.length in m` without
  dropping an unrelated `b.k in m`.
- **Non-mutating copies.** Synthetic `.delete()`/`.set()` nodes synthesized
  for object rest/spread (`{ [k]: _, ...rest } = m`) carry `nonMutating: true`
  and are skipped. Fresh-value receivers (`[...xs].sort()`,
  `xs.slice().push(1)`) have no aliased storage target and are ignored.

## Loops and specification boundaries

Loop headers invalidate any variable, path, or index mutated in the body or
head expression (`s.cond` for `while`, `s.iterable` for `for...of`), then
re-establish facts from loop invariants with three deliberate limits:

- **Chained invariants propagate `indices` only.** Across separate
  `//@ invariant` lines, `resolveSpecs(..., "indices")` threads `k in m` so
  `//@ invariant k in m` enables `//@ invariant m[k] + 1 > 0`, without
  threading `vars`/`paths` narrowings across separate annotations (which
  would silently retype expressions like `(x || null) === null`). Within a
  single `&&` invariant line, full `assume` still threads left to right.
- **`doneWith` excludes loop-invariant atoms.** On Lean, both `break` and
  early `return` lower to loop exits that skip the invariant check. Resolving
  `doneWith` in the pre-invariant loop context ensures a false `//@ done_with`
  obligation is never folded to `true`.
- **Post-loop restoration gates on `!hasDirectBreak`.** After a loop with no
  direct `break`, outer loop-invariant `k in m` atoms (scoped out of loop
  binders and invalidated against `s.cond` for `while`) are restored to the
  continuation. An early `return` exits the enclosing function, so it cannot
  reach the post-loop continuation.

See [TOOLS.md](TOOLS.md#phases) for pipeline placement and
[flow-facts.test.ts](tools/tests/flow-facts.test.ts) /
[if-flow-join.test.ts](tools/tests/if-flow-join.test.ts) for the semilattice
and soundness regression suite.
