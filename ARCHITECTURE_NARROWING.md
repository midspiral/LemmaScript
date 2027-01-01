# Architecture: Narrowing

How LemmaScript translates TypeScript's flow-sensitive `T | undefined`
narrowing into Dafny and Lean (which require single-typed bindings).

For the implementation surface (file roles, rule tables, pipeline diagrams),
see [TOOLS.md](TOOLS.md). For the flow-fact semilattice, mutation tiers, and
loop-spec invariants inside `resolve`, see [DESIGN_FLOW.md](DESIGN_FLOW.md).
This doc focuses on the design choices across the pipeline split.

---

## The Problem

TypeScript narrows types **by control flow**. After `if (x !== undefined)`,
inside the then-branch, `x` has type `T` instead of `T | undefined`. The
same identifier carries different types in different scopes.

Dafny and Lean have single-typed bindings: `x` stays `Option<T>` for its
entire scope, so narrowed uses of `x` cannot be emitted as bare `x`.
Instead, the translation lowers narrowing at the use sites in one of two
ways — either by binding the unwrapped payload in a match arm
(`match x { case Some(i_x_val) => i_x_val + 1 }`) or by projecting from
storage under a guard that proves `x` is present (`if x.Some? { x.value + 1 }`).

## Guard order

**A narrowing rewrite must preserve which operands run and what is
known when each runs.** Even a pure read can have a proof obligation.

```ts
export function readFirst(x: number | undefined, xs: string[]): number {
  //@ requires x !== undefined ==> xs.length > 0
  if (xs[0].length === 0 || x === undefined) return 0;
  return x;
}
```

With `x = undefined` and `xs = []`, the precondition holds, but reading
`xs[0].length` throws. An outer `match x` that returns zero for `None`
would hide the bounds obligation.

With `if (x === undefined || xs[0].length === 0) return 0;`, that same
match is correct. The read runs only when `x` is present, so the
precondition guarantees a nonempty array.

Both orders establish the same facts at `return x`. What differs is
which facts hold **at the read**. In `A || B`, check `A` under the incoming
assumptions and `B` under the additional assumption that `A` is false.
In `A && B` and the spec implication `A ==> B`, `B` can assume `A` is true.

---

## The Split

**Resolve owns type narrowing** (via [flow-facts.ts](tools/src/flow-facts.ts)).
When the type checker walks `if (e !== undefined) use(e)`, the body's
`use(e)` needs to typecheck with `e` of the unwrapped type. Lexical `Env`
stores only declared storage types; active flow narrowings live in a
separate `FlowState` with three components:

- **`vars`** for simple variables. `if (x !== undefined)` records `x: T`
  here; deleting the entry widens `x` back to its declared type in `Env`.
- **`paths`** for pure access paths (`obj.field`, `a.b.c.d`, any depth),
  plus pure indexed paths (`rs[0].version`, `xs[i]`, `m[k].version`,
  `t[0]`) in **spec contexts** (`inSpec`). Each entry records the narrowed
  type (and variant, for tagged or synthesized array-unions).
- **`indices`** for map-membership facts (`k in m` on pure paths),
  learned from `if (k in m)`, `&&` chains, `//@ assert k in m`, and loop
  invariants (`while` and `for...of`).

Every fact kind moves through four pure operations in `flow-facts.ts`:

- **`assume(cond, truth)`** adds facts established by a condition (`&&`
  chains when true; `||` chains when false via De Morgan).
- **`invalidate(stmts)`** drops variable, path, and `k in m` facts that
  assignments, ghost assignments, or mutating collection calls (`delete`,
  `clear`, `push`, `pop`, `shift`, `unshift`, `splice`, `set`, `add`, and
  order-changing `sort` for element paths, driven by `BUILTINS`) may
  falsify (run after each statement and on loop entry; outer
  loop-invariant `k in m` facts are restored after loops without a direct
  `break`).
- **`join(a, b)` / `joinAll(exits)`** merges branch exits for both
  `if`/`else` (treating a missing `else` as the false branch) and `switch`
  (covering exhaustive cases or an explicit/implicit `default`). If all
  branches exit (`return`, `throw`, `break`, `continue`), the enclosing
  block exits too; if one survives, its facts carry forward; otherwise,
  facts that agree across all reachable branches survive and conflicting
  ones are dropped.
- **`leaveScope(names)`** drops facts about bindings leaving scope (block
  locals, loop variables, lambda and quantifier binders).

This single join handles early returns (on either branch, including nested
`if`s and terminating `switch`es), definite assignment
(`if (v === undefined) v = 6;`, `if (!Array.isArray(x)) x = [x];`),
multi-branch assignments across `if`/`else` and `switch`, and optional
field initialization without separate special cases.

Complex expressions (call results, and index ops in executable code) are
**not** narrowed — bind first (`const v = m.get(k); if (v !== undefined) use(v)`).
This avoids the soundness hazard of retyping based on structural equality
of impure calls or mutable containers.

**Narrow owns structural narrowing.** Resolve and narrow share the
meaning of each test in [condition-facts.ts](tools/src/condition-facts.ts).
Narrow can introduce a `someMatch` or `tagMatch` where the test runs.
When a guard stays explicit, `checked-reads.ts` can project the payload
at the use site. See the [narrow rules](TOOLS.md#narrow-rules).

**Transform owns lowering.** It chooses the backend patterns from the
scrutinee's storage type and substitutes the binder for simple paths.
Each arm keeps its own lifted statements. When either arm needs statements,
Dafny assigns the result in each arm and Lean returns it from a typed
local `do` block.

---

## The `someMatch` Primitive

An optional match binds the payload in the present arm.

```ts
| { kind: "someMatch";
    scrutinee: TExpr;     // var, field chain, or arbitrary expression
    binder: string;       // fresh name for the unwrapped value
    binderTy: Ty;         // inner (non-optional) type
    someBody: TExpr;      // (or TStmt[] for the statement-level form)
    noneBody: TExpr;      // (or TStmt[])
    ty: Ty }
```

A `someMatch` on `Option<T>` selects `Some` or `None`. The expression form
also accepts `Nullish<T>`. Its `Value` arm binds the payload and the two
sentinels share the absent arm.

For pure access path scrutinees (var or any depth of `obj.f.g.h`), the
body keeps its original references — transform substitutes the narrowed
(non-nullable) reads of the path with the binder at lowering time via
`replacePathInTExpr` / `replacePathInTStmts`. Reads still typed
`optional` or `nullish` (such as duplicated shared exits or falsy `else`
branches) stay on the original storage binding.

For complex scrutinees, narrow constructs the present arm with the fresh
binder directly, so transform skips path substitution.

---

## Why a Separate Pass

Once `A || B` is known false, resolve can use both negative facts.
Those facts say nothing about which operand ran first. Narrow still
has the original guard in the typed IR and can preserve its order.

For example, narrow splits eligible `if (A || B) return 0;` guards into
`if (A) return 0;` followed by `if (B) return 0;`. It can then apply
the ordinary rule for each test. If only `B` narrows a value, `A` still
runs before the match on `B`.

---

## Narrow vs Peephole

Narrow introduces matches in typed IR before transform.

Peephole simplifies backend IR after transform. For example, it can
simplify `match m.get(k) { Some(v) => v == 0, None => false }` to
`k in m && m[k] == 0`. The membership test still guards the lookup.

---

## Optional Chaining (`?.`) and Nullish Coalescing (`??`)

TS's `obj?.field` reads the field once. Extract emits an `optChain { obj, chain }`
IR node where `chain` is a list of steps — each step is a `field`, `call`,
or `index`. So `obj?.foo()`, `obj?.[k]`, `obj?.a.b.c`, and `obj?.a?.b?.c` all
share the same IR (chained `?.` produces nested optChains). Narrow's
`ruleOptChain` rewrites by applying the chain to a fresh binder:

```
someMatch obj { Some(_oc{N}_val) => apply(chain, _oc{N}_val), None => undefined }
```

`x ?? y` (nullish coalescing) gets its own `nullish` IR node that narrow
rewrites to `someMatch x { Some(_v) => _v, None => y }`.

Nullable `x || y` uses the same fallback after filtering falsy payloads
out of `x`. For example, `Some(0)` selects `y` under `||` and returns zero
under `??`. For always-truthy payloads such as arrays, the filter disappears.

All three operations can bind the result of a call. In `x?.includes(x ?? "")`,
resolve knows `x` is present while it checks the argument. A separate
`if (f() !== undefined) use(f())` still calls `f` twice. Bind that result
to a local to narrow it.

---

## Discriminated-Union Narrowing

Detected in `narrow.ts` (alongside optional narrowing) via
`ruleDiscriminantChain` and `ruleDiscriminantNegEarlyReturn`. Each emits
a `tagMatch` IR node — the multi-case analog of `someMatch` — that
transform lowers via `emitMatchStmt` / `transformPureMatch`.

Recognized patterns:

- `if (x.kind === "v") ... else if (x.kind === "w") ...` — chain of equality
  checks on a discriminator field.
- `if ('key' in x) ...` — narrows to the unique variant containing `key`.
  Looks up the variant from the type's declarations (carried in the `CondCtx`
  threaded through the pass).
- `if (x.kind !== "v") terminate; rest` — negative early-return form;
  rest becomes the variant's body, terminator becomes the fallthrough.
- `switch (x.kind) { case "v": ... }` — exhaustive variant matching
  (still handled in transform's `emitSwitchStmt` since it's a syntactic
  switch, not an if-chain).

When the chain covers all variants but one, the fallthrough `_` arm is
replaced with the remaining variant's pattern.

Pure functions (`transformPureSwitch` / `transformPureMatch`) destructure
each arm into per-field match binders (`case a(i_x_n) => ...`), priming
binders past names referenced or bound in the lowered arm
(`collectIrNames`, with nested expression `match` arms alpha-renamed by
`substIntoMatch`) so enclosing `someMatch` binders and spec quantifiers
cannot be captured. Imperative methods (`emitSwitchStmt` /
`emitMatchStmt`) always match union arms with wildcard patterns
(`case a(_) => ...` / `| .a _ => ...`) and operate directly on live
scrutinee storage — avoiding stale binders when a branch reassigns the
scrutinee, mutates a field, or captures it in a callback (in Lean,
spreads and field writes on multi-constructor inductives emit
constructor-preserving `match` updates).

---

## What Narrow Does NOT Cover

- **Cross-function narrowing.** TS narrows across function calls if the
  callee is a type predicate (`function isString(x): x is string`).
  LemmaScript doesn't currently support type predicates.
- **`typeof x === "string"`** for `string | number` unions. Our subset
  uses tagged unions, so this is rare.
- **`instanceof`** — irrelevant in our subset (no class hierarchies).
- **Compound discriminants** (`x.kind === "a" || x.kind === "b" ==> use(x.shared)`).
  TS narrows to the variants that share the field; we don't.
- **Complex-expression narrowing.** `if (m.get(k) !== undefined) use(m.get(k))` is rejected (TS-faithful). Users must bind first.
- **Re-widening on mutation.** Within a function, `flow-facts.ts` keeps
  active narrowings separate from lexical `Env` storage types: `invalidate`
  drops mutated variable, path, and `k in m` facts on assignments, ghost
  assignments, mutating collection calls (`delete`, `clear`, `push`, `pop`,
  `splice`, `set`, `add`, `sort`), and loops, while `if`/`else` and
  `switch` widen only where branches disagree. Outer loop-invariant `k in m`
  facts are restored after loops that cannot `break`. Cross-function
  mutation is not modeled.
- **Map.get ceremony elimination.** That's the peephole's job, not narrow's.
  Once narrowing lowers to `match m.get(k) { ... }`, peephole collapses
  the shape into `if k in m { ... m[k] ... }`.

---

## Hybrid Checked Reads, `Place` Write-Back, and Live-Alias Rejection

A flow fact can hold without an enclosing match, and a write can
change the value in storage. Both affect how narrowed reads are lowered.

1. **Checked reads (`checked-reads.ts`).** Runs at the end of `narrow` on
   any variable, field path, or spec indexed path whose declared `storageTy`
   is `Option<T>` (or `Nullish<T>`) but whose flow type was narrowed without
   an enclosing `someMatch` (such as `while (cur !== undefined)`, definite
   assignment `if (v === undefined) { v = 6; }`, unsplit `||` guards, branches
   that may reassign the variable, or spec indexed paths like `rs[0].version` /
   `xs[i]`, which stay off `someMatch` so leading bounds guards like
   `rs.length > 0` are never reordered past the subscript), wrapping those
   reads in `checkedUnwrap` (`.value` in Dafny; `.get (by grind)` in Lean,
   with dependent `if _h : ...` / `∀ (_hN : ...)` guards). Direct operands of
   `=== undefined` / `!== undefined` are never unwrapped. `checked-reads.ts`
   also projects flow-narrowed reads of synthesized array-unions
   (`ArrayBranch` / `NonArrayBranch`) to `.arr` / `.val` directly on live
   storage.
2. **Unified `Place` write-back (`places.ts`, `place-lowering.ts`, `transform.ts`).**
   In-place mutations (`arr.push`, `arr[i] = v`, nested field writes,
   optional `pop`/`shift`, `m.get(k)?.push`) inside a `someMatch` arm write
   back through the active `unwrap` frames so storage and binder stay in
   sync (re-wrapping `Option.Some(...)`). Imperative union arms do not need
   variant write-back frames because they operate directly on live storage.
   The pure `PlacePath` kernel in `tools/src/places.ts` is self-verified
   in CI (`LemmaScript-files.txt`).
3. **Live-alias mutation rejection (`alias-check.ts`, `alias-check-pass.ts`).**
   Because Dafny and Lean model arrays, maps, sets, and records as
   immutable values, mutating a container through an alias while the
   original binding is still read afterward would silently prove false
   postconditions. `alias-check-pass.ts` combines backward liveness with
   forward alias tracking and rejects live-alias mutations while allowing
   read-only sharing, dead-source moves, and explicit clones. Its conflict
   kernel in `tools/src/alias-check.ts` is also self-verified in CI.
4. **Precondition-preserving optional comparisons (`transform.ts`).**
   When an executable optional/nullish comparison (`===`, `!==`, `<`, `<=`, `>`, `>=`)
   has a precondition-bearing non-optional operand (calls, indexing,
   checked reads, `/`, `%`), `transform.ts` binds it in `let _cmpN := ...`
   before matching so its preconditions are checked even on absent values.
   Spec clauses (`requires`/`ensures`/`invariants`) skip this hoisting.
5. **Selective `Nullish<T>` (`types.ts`, `condition-facts.ts`, `resolve.ts`, `transform.ts`, `LemmaScript/Nullish.lean`).**
   Single-sentinel `T | undefined` and `T | null` stay on `Option<T>` while
   recording which absent sentinel `None` models (so strict `===` distinguishes
   `null` from `undefined` and loose `==` matches either). Types that include
   both `null` and `undefined` (`T | null | undefined`, `x?: T | null`) use a
   three-case `Nullish<T>` datatype (`Undefined | Null | Value(value: T)` in
   Dafny; on-demand `LemmaScript.Nullish` in Lean). Two-step strict narrowing
   (`nullish` → `optional(fromNullish)` → `T`) stays off `someMatch` and uses
   `checkedUnwrap` once both sentinels are ruled out.

The formal core calculus for checked reads, `Place` write-back, and
`Nullish<T>` lives in [formal/narrowing-model.dfy](formal/narrowing-model.dfy)
(verified in CI), and the 4-way fuzzer scorecard lives in
[formal/narrowing-shootout.md](formal/narrowing-shootout.md).
