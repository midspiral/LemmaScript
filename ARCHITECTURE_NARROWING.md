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

Dafny and Lean narrow types **by binding introduction**. To use `x` as a
narrower type, you introduce a new binding via `match` or `let`, and uses
of the new type reference the new name.

Every narrowing pattern translation comes down to: **find each narrowing
site, introduce a binding, redirect uses within the narrowed scope to the
binding**. Doing this incrementally — partly in resolve, partly in
transform, sharing intermediate state through TExpr fields — was the
source of years of accumulated tangle (synthetic vars, raw-IR substitution,
duplicated logic in pure-vs-impure paths, scattered field-replacement
helpers).

The current design splits the problem along a clean boundary.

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

Resolve does **no structural rewriting** for narrowing: no substitution, no
synthetic vars, no `match` generation. Its one rewriting step is
[callback binding](TOOLS.md#callback-binding-and-lowering), which uses the
lexical environment to bind callback parameters.

**Narrow owns structural narrowing.** A separate pass between resolve and
transform takes typed IR and rewrites optional-narrowing patterns into a
single IR primitive: `someMatch`. Each TS pattern (`if !== undefined`,
ternary, `&&`, `||`, early return, truthiness, `??`, optional chain `?.`) is detected by a focused rule and rewritten
compositionally. The rules are positional drivers: *what* each condition
establishes lives in `condition-facts.ts`, shared with resolve so a check is
taught once. See [TOOLS.md#narrow-rules](TOOLS.md#narrow-rules) for the full
list.

**Transform owns lowering.** It chooses the backend patterns from the
scrutinee's storage type and substitutes the binder for simple paths.
Each arm keeps its own lifted statements. When either arm needs statements,
Dafny assigns the result in each arm and Lean returns it from a typed
local `do` block.

---

## The `someMatch` Primitive

The single IR node that all narrowing rewrites produce:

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
body keeps its original references — transform substitutes the entire
path with the binder at lowering time via `replacePathInTExpr` /
`replacePathInTStmts`. The substitution walks the typed IR looking for
TExprs whose access-path shape matches the scrutinee exactly.

For complex scrutinees, narrow constructs the present arm with the fresh
binder directly, so transform skips path substitution.

---

## Why a Separate Pass

Narrow is a separate pass mostly because the rewrites compose better in
isolation than they did when scattered across resolve and transform:

- **Each pattern is one rule** instead of a code path in resolve plus one
  in transform. Adding a TS narrowing pattern is one rule in narrow.
- **Narrow doesn't touch unrelated work.** Method dispatch, HOF lowering,
  loop transformation, monadic ANF — all stay in transform. Narrow only
  rewrites optional-narrowing shapes.
- **The `someMatch` primitive** is the contract between layers. Resolve
  produces conditionals (no someMatch); transform consumes someMatch
  (chooses the storage patterns). Narrow sits in between, doing the conversion.

Note: each new TS pattern still touches all three layers (resolve to type
narrowed accesses, narrow to rewrite the shape, transform to substitute the
binder). Narrow is the *structural* layer of a three-layer system, not a
hermetic component.

---

## Narrow vs Peephole

Two passes that operate on different IRs and solve different problems:

- **Narrow** runs on typed IR before transform. It eliminates flow-sensitive
  narrowing — rewrites `if (x !== undefined) use(x)` to `someMatch x { ... }`.
- **Peephole** runs on backend IR after transform. It eliminates
  wrap-then-unwrap ceremony around partial-access expressions —
  rewrites `match m.get(k) { Some(v) => v == 0, None => false }` to
  `k in m && m[k] == 0`.

Narrow is structural; peephole is local. Narrow is necessary for correctness
(without it, the IR has no narrowing); peephole is a cleanup (without
it, the verifier sees through the ceremony but the output is verbose).

They compose: narrow converts narrowing to `someMatch` → transform lowers
`someMatch` to `match` → peephole simplifies the `match` if its scrutinee
is a `Map.get` call.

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
each arm into per-field match binders (`case a(i_x_n) => ...`). Imperative
methods (`emitSwitchStmt` / `emitMatchStmt`) always match union arms with
wildcard patterns (`case a(_) => ...` / `| .a _ => ...`) and operate directly
on live scrutinee storage — avoiding stale binders when a branch reassigns
the scrutinee, mutates a field, or captures it in a callback (in Lean,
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

`someMatch` alone breaks down when a narrowed value is mutated in place,
reassigned inside a branch, or narrowed across a `while`
condition, definite assignment, or `||` chain. Three additions extend the
pipeline while keeping `someMatch` for safe cases (preserving zero diff
churn on existing proofs):

1. **Checked reads (`checked-reads.ts`).** Runs at the end of `narrow` on
   any variable, field path, or spec indexed path whose declared `storageTy`
   is `Option<T>` (or `Nullish<T>`) but whose flow type was narrowed without
   an enclosing `someMatch` (such as `while (cur !== undefined)`, definite
   assignment `if (v === undefined) { v = 6; }`, `||` chains, a branch that
   may reassign the variable, or spec indexed paths like `rs[0].version` /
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
