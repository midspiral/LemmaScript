# DESIGN_ALGEBRA — Pluggable abstract numeric algebras

**Status:** design proposal; not yet implemented
**Date:** December 2026
**Related:** [DESIGN_PREAMBLES.md](DESIGN_PREAMBLES.md), [DESIGN_NUMBERS.md](DESIGN_NUMBERS.md) (issue [#205](https://github.com/midspiral/LemmaScript/issues/205))

## Decision summary

LemmaScript currently models `number` as idealized mathematical integers (`int`/`nat`) or exact reals (`real`), while [DESIGN_NUMBERS.md](DESIGN_NUMBERS.md) specifies a future full ECMAScript binary64 mode (`"number-semantics": "javascript"`).

This document proposes an **opt-in, per-type abstract numeric algebra** mechanism (`algebra:<Name>`), built on the `dafny-preambles` infrastructure from [DESIGN_PREAMBLES.md](DESIGN_PREAMBLES.md) (and its `extern:<name>` extension). A project declares one or more named algebra types (such as `Scalar`, `FP16`, or `Interval`) whose arithmetic, ordering, and equality operators lower to user-supplied prover operations instead of built-in `int`/`real` operators, while plain `number` remains `int`/`nat` for array indices, lengths, and loop counters.

### Scope and honest limitations

This is an explicit escape hatch for parametric and domain-specific numeric reasoning — **not** a substitute for faithful IEEE-754 verification (`DESIGN_NUMBERS.md`):

- **Floats break most algebraic laws.** Unlike a monoid or ring, FP64/FP16/FP8/NVFP4 lack associativity, distributivity, and exact cancellation; even reflexivity (`x <= x`) and monotonicity (`x <= y ==> x + z <= y + z`) fail on `NaN` or `±Infinity` without finiteness guards. Only a narrow class of invariants (clamping, coarse range bounds, interval propagation) follows from a few order/range laws alone; quantitative convergence or accuracy bounds (`|err| <= ε`) still pull concrete rounding error into the proof.
- **Automation drops when leaving built-in arithmetic.** Replacing Dafny's `int`/`real` operators with opaque functions and quantified axioms leaves Z3's decidable linear-arithmetic theories behind. Proofs work best when laws are written as explicit lemmas called in `.dfy` proof additions rather than global quantified axioms.
- **Representation soundness stays a separate obligation.** Proving an algorithm parametrically over an abstract `Scalar` does not prove that JavaScript binary64, WebGPU FP16, or `Math.sin` satisfies the assumed laws; discharging that obligation still requires a concrete float model (or explicit testing/auditing at the trust boundary).

## 1. Surface syntax in TypeScript

Two complementary ways to type values with a configured algebra `Scalar`, both erasing to ordinary JavaScript `number` at runtime:

### Brownfield (`//@ type` annotations — zero production TS changes)

Reuses LemmaScript's existing `//@ type` machinery for parameters, return values, locals, record fields, arrays, and optionals:

```typescript
export function clamp(x: number, lo: number, hi: number): number {
  //@ verify
  //@ type x Scalar
  //@ type lo Scalar
  //@ type hi Scalar
  //@ type \result Scalar
  //@ requires lo <= hi
  //@ ensures lo <= \result && \result <= hi
  if (x < lo) return lo;
  if (x > hi) return hi;
  return x;
}
```

Existing `parseSpecType` already parses `Scalar`, `Scalar[]`, and `Scalar | undefined` into `{ kind: "user", name: "Scalar" }` without grammar changes.

### Greenfield (transparent TypeScript type alias)

```typescript
export type Scalar = number;

export function clamp(x: Scalar, lo: Scalar, hi: Scalar): Scalar {
  //@ verify
  //@ requires lo <= hi
  //@ ensures lo <= \result && \result <= hi
  if (x < lo) return lo;
  if (x > hi) return hi;
  return x;
}
```

When `Scalar` is configured as `algebra:Scalar`, `extract.ts` / `resolve.ts` treat `type Scalar = number` as a nominal algebra type rather than expanding it to `int` via `expandAlias`. Multiple algebras (`FP16`, `FP32`, `Angle`) can coexist in the same file.

### Type isolation

- Mixing two distinct algebra types, or mixing an algebra type with `int`/`nat`/`real` in an operator expression, is a compile error (never an implicit coercion).
- Conversions between an algebra and `int`/`real` (or between two algebras) go through explicit `//@ extern` functions backed by `extern:<name>` overrides in the same `.dfy` file.

## 2. Configuration (`lemmascript.json`)

Extend `dafny-preambles` with `algebra:<Name>` keys alongside built-in preamble keys and `extern:<name>`:

```json
{
  "dafny-preambles": {
    "algebra:Scalar": { "include": "dafny/scalar.dfy" },
    "extern:Math.sin": { "include": "dafny/scalar.dfy" },
    "extern:Math.cos": { "include": "dafny/scalar.dfy" }
  }
}
```

- **Key syntax:** `^algebra:[A-Z][A-Za-z0-9_]*$` (valid Dafny type identifier, distinct from `DAFNY_PREAMBLE_KEYS` and `extern:<name>`). Malformed `algebra:` keys fail config validation; unknown bare keys still fail with the known preamble key list.
- **Entry shape:** `{ include?, inline? }` with the exact same validation, `proof-dir` relative path resolution, deduplicated top-of-file `include` emission, `--verify-included-files` verification, transitive include reading, `RunLog` `dfyHash` tracking, and `lsc info --typed --axioms` `{:axiom}`/`@Axiom` scanning as [DESIGN_PREAMBLES.md](DESIGN_PREAMBLES.md).
- **Composition with `extern:<name>`:** `"algebra:Scalar"` and `"extern:Math.sin"` sharing `"dafny/scalar.dfy"` emit a single deduplicated `include` line, so trig/helper functions and operator semantics live together in one verified Dafny file.
- **Active-only emission:** A module that never references `Scalar` emits neither its `include` nor its `inline` text and does not check its `include` path on disk.
- **Cross-file consistency:** As with `string-semantics`, a file and its verified dependency closure must agree on the set of configured algebra names (and reject mismatches across nested `lemmascript.json` roots before lifting contracts).

## 3. Operator and literal lowering

For a configured algebra `A` (e.g., `Scalar`), every supported construct on `A` lowers identically in code and in `//@ ` specifications:

| TypeScript construct | Lowered Dafny call | Notes |
|---|---|---|
| type `A` | `A` | Declared by the algebra's `include` / `inline` (opaque `type A`, `datatype`, `newtype`, or `type A = ...`). |
| `a + b`, `a - b`, `a * b`, `a / b`, `a % b` | `A_add(a, b)`, `A_sub(a, b)`, `A_mul(a, b)`, `A_div(a, b)`, `A_rem(a, b)` | Both operands must resolve to `A` (or a numeric literal lifted into `A`). |
| `-a` | `A_neg(a)` | Unary minus on `A`. |
| `a < b`, `a <= b`, `a > b`, `a >= b` | `A_lt(a, b)`, `A_le(a, b)`, `A_gt(a, b)`, `A_ge(a, b)` | Return `bool`. |
| `a === b`, `a !== b` | `A_eq(a, b)`, `!A_eq(a, b)` | Deliberately avoids Dafny built-in `==`, which conflates `NaN == NaN`, distinguishes `+0 != -0`, and would force `type A(==)`. |
| numeric literal `k` in `A` context | `A_fromInt(k)` / `A_fromReal(k)` | Triggered when paired with an `A` operand, assigned/returned as `A`, or passed to an `A` parameter. Exact spelling preserved. |

Only operations actually used by a module are referenced; Dafny typechecks every generated call site against the user's algebra definitions.

### Explicitly rejected on algebra types (fail closed)

To prevent silent fallback to idealized `int`/`real` semantics, the following are compile errors on an algebra type `A`:

- **Truthiness** (`if (x)`, `x && y`, `x || y`, `!x`): write explicit comparisons (`x !== 0`) or an `//@ extern` predicate.
- **Array indexing, slicing, and lengths** (`arr[x]`, `arr.slice(x, y)`): indices remain `int`/`nat`.
- **Built-in `Math.*` helpers** (`Math.abs`, `Math.min`, `Math.max`, `Math.floor`, `Math.ceil`, `Math.round`, `Math.trunc`), bitwise operators, `++`/`--`, and `Number.isSafeInteger`: declare via `//@ extern` + `"extern:<name>"` if needed.
- **Unordered collections and value-equality builtins** (`Set<A>`, `Map<A, V>`, `arr.includes(x)`, `arr.indexOf(x)`): Dafny's `set`/`map`/`in` use structural `==` rather than `A_eq`.
- **Raw loop `decreases x`:** an algebra type has no automatic well-founded order; use an integer counter or an explicit `A -> nat` ghost measure.

## 4. Backend models and worked example

### Dafny (primary target)

For `clamp` above, `dafny-emit.ts` emits:

```dafny
// Generated by lsc from clamp.ts

include "dafny/scalar.dfy"

function clamp(x: Scalar, lo: Scalar, hi: Scalar): Scalar
  requires Scalar_le(lo, hi)
  ensures Scalar_le(lo, clamp(x, lo, hi)) && Scalar_le(clamp(x, lo, hi), hi)
{
  if Scalar_lt(x, lo) then lo
  else if Scalar_gt(x, hi) then hi
  else x
}
```

The user swaps `dafny/scalar.dfy` to choose the level of abstraction without editing `clamp.ts`:

1. **Opaque type + guarded laws (gradual abstraction):**
   ```dafny
   type Scalar
   predicate {:axiom} Finite(x: Scalar)
   function {:axiom} Scalar_lt(a: Scalar, b: Scalar): bool
   function {:axiom} Scalar_le(a: Scalar, b: Scalar): bool
   function {:axiom} Scalar_gt(a: Scalar, b: Scalar): bool

   lemma {:axiom} LeRefl(a: Scalar)
     requires Finite(a)
     ensures Scalar_le(a, a)

   lemma {:axiom} NotLtImpliesLe(a: Scalar, b: Scalar)
     requires Finite(a) && Finite(b) && !Scalar_lt(a, b)
     ensures Scalar_le(b, a)
   ```
   Hand-written proof additions in `clamp.dfy` invoke `LeRefl` / `NotLtImpliesLe` explicitly, keeping Z3 predictable while `lsc info --typed --axioms` reports every `{:axiom}` line in `dafny/scalar.dfy`.

2. **Verified interval arithmetic (zero axioms):**
   ```dafny
   datatype Scalar = Interval(lo: real, hi: real)
   function Scalar_add(a: Scalar, b: Scalar): Scalar {
     Interval(a.lo + b.lo, a.hi + b.hi)
   }
   ```
   `--verify-included-files` verifies every helper and lemma in `dafny/scalar.dfy` automatically.

3. **Concrete `fp64` or `abstract module` + `refines`:**
   `dafny/scalar.dfy` can alias an `abstract module ScalarAlgebra`'s `type Scalar` and operations, while a separate verified Dafny file proves `module FP64Scalar refines ScalarAlgebra` once upstream Dafny `fp64` support (`dafny-lang/dafny#6514`) is sound.

### Lean 4 (follow-up)

The IR lowering (`A_add` / `Scalar.add`, `Scalar.lt`, …) is backend-neutral, and Lean is well suited to algebraic abstractions because it avoids SMT quantifier matching loops. Two natural Lean bindings exist:

- **Direct module import** (mirrors Dafny): emit `import MyProject.Scalar` and call `Scalar.add`, `Scalar.lt`, etc.
- **Typeclass-parametric** (idiomatic Lean): bind `Scalar` with `[ScalarOps α]` / `[ScalarLaws α]` so concrete format instances (`Float`, `FP16`, `Real`) live in separate files.

Because Lean does not yet have a `dafny-preambles`-style config mechanism, the initial implementation should target **Dafny first** and reject configured `algebra:<Name>` types under `--backend=lean` with a clear diagnostic.

## 5. Pipeline changes

Building on top of `dafny-preambles` (and `extern:<name>`), the compiler footprint is localized (~300–500 LOC):

| Module | Change |
|---|---|
| `tools/src/config.ts` | Accept `algebra:<Name>` keys in `dafny-preambles`, export `algebraNames(options): ReadonlySet<string>`, and resolve their `include` paths in `resolveDafnyPreambles`. |
| `tools/src/extract.ts` | Keep `type Scalar = number` as a distinct `RawTypeDecl` (not erased to `int`) when `Scalar` is in `algebraNames(options)`; reject `type Scalar = string` or non-numeric aliases that collide with a configured algebra name. |
| `tools/src/resolve.ts` | Pass `algebraNames` into `resolveModule`. Stop `expandAlias` from collapsing algebra aliases to `int`. In `binop`, `unop`, assignment/call/return coercion, and literal resolution, keep algebra types intact, lift literals in `A` contexts, and reject unsupported ops/collections/mixing. |
| `tools/src/transform.ts` | Lower algebra `binop` (`+`, `-`, `*`, `/`, `%`, `<`, `<=`, `>`, `>=`, `===`, `!==`), unary `-`, and lifted literals to `app` nodes (`A_add`, `A_lt`, `A_eq`, `A_fromInt`, `A_fromReal`, …). |
| `tools/src/peephole.ts` | Ensure numeric literal folding (e.g., unary `-` folding) does not collapse algebra expressions into raw `num` nodes. |
| `tools/src/dafny-emit.ts` | Track referenced algebra types in `_activeAlgebraPreambles` (returned by `activePreambleKeys()`), suppress emitting a `type Scalar = int` alias decl for configured algebras, emit deduplicated `include`s and any `inline` block, and scan `inline` text with `findAxiomTokens`. |
| `tools/src/lsc.ts` | Validate cross-file algebra consistency (like `stringModelValidator`) and reject `algebra:<Name>` under `--backend=lean`. Active-only missing-include checks, `--verify-included-files`, `RunLog` `dfyHash`, and `lsc info --typed --axioms` work automatically through `activePreambleKeys()`. |

## 6. Open decisions

1. **Config placement:** Keep `algebra:<Name>` inside `dafny-preambles` (single config key, reuses validation/path resolution, Dafny-only initially) or introduce a backend-neutral top-level `"algebras"` option if Lean support is prioritized early?
2. **Literal lifting:** Lower integer vs. fractional literals via `A_fromInt` / `A_fromReal`, a single `A_lit`, or reject bare literals on `A` initially and require `//@ extern` constants?
3. **Compound assignment:** Should `x += y` on `A` desugar to `x = A_add(x, y)` (matching ordinary compound assignment), or be rejected initially?
4. **Built-in `Math.abs` / `Math.min` / `Math.max`:** Keep the algebra op table minimal and route all `Math.*` calls through `//@ extern Math.abs` + `"extern:Math.abs"`, or add `A_abs` / `A_min` / `A_max` directly?
5. **Default stubs when `inline` and `include` are omitted:** Should `dafny-preambles` still require `include` and/or `inline` for `algebra:<Name>` (explicit user-owned model, matching Requirement 2 of `DESIGN_PREAMBLES.md`), or allow `{}` to auto-generate minimal opaque `{:axiom}` stubs for each used op?

## Non-goals

- Replacing `"number-semantics": "javascript"` ([DESIGN_NUMBERS.md](DESIGN_NUMBERS.md)) for faithful ECMAScript binary64 verification.
- Overriding plain `number` globally (array indices, lengths, and loop counters remain `int`/`nat`).
- Automatically proving that JavaScript `Number`, TypedArray formats (`Float16Array`/`Float32Array`), or engine `Math.*` implementations satisfy a user's algebra axioms.
