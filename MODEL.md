# LemmaScript — Verification Model & Trust Boundaries

What a passing LemmaScript proof guarantees, what it assumes about JavaScript execution, and how the backends differ.

For accepted syntax, see [SUBSET.md](SUBSET.md). For translation rules, see [SPEC.md](SPEC.md), [SPEC_DAFNY.md](SPEC_DAFNY.md), and [SPEC_LEAN.md](SPEC_LEAN.md).

---

## What a Passing Proof Guarantees

A passing `lsc check` (Dafny) or `lake build` (Lean) certifies that the **generated prover model** satisfies its `//@ requires` / `//@ ensures` contracts, loop invariants, and termination measures.

Transferring that proof to JavaScript execution rests on four parts of the trusted computing base (TCB):

1. **The backend prover** (Dafny / Lean 4 + Velvet 2) and its standard libraries.
2. **The translator (`lsc`)**, which lowers TypeScript into the prover model.
3. **Explicit user trust escapes** — `//@ assume`, `//@ extern`, `//@ skip`, `//@ havoc`, `//@ type` overrides, and backend preamble axioms (inspectable via `lsc info` and `lemmascript-axiomcheck`).
4. **The modeling assumptions below**, which define when JavaScript execution matches the verified model.

---

## Modeling Assumptions & Limitations

LemmaScript lowers TypeScript to a **value-oriented mathematical model** rather than a full heap-and-IEEE-754 model of ECMAScript.

### Aliasing and Mutation

Arrays, records, `Map`, and `Set` are modeled as immutable values (`seq`, `datatype`, `map`, `set`); in-place updates (`arr[i] = v`, `arr.push(x)`, `m.set(k, v)`, `obj.f = v`) lower to functional updates of the owning binding. (Dafny `class` declarations are the exception, emitting mutable Dafny classes with `var` fields on `this`.)

- **Checked (best-effort):** An intra-procedural alias pass rejects obvious live-alias mutations within a function (e.g., `const b = a; b.push(1); return a.length;`).
- **Assumed:**
  - **Call boundaries:** Callers do not pass aliased mutable arguments, rely on a callee's in-place mutation of an argument while reading the old binding, or mutate an object returned inside a container through a surviving alias.
  - **Container-held aliasing:** Mutating a value also stored inside an array, record, `Map`, or `Set` is not modeled as updating the outer container.
  - **Mutable closure captures:** Closures model values captured at creation time, not later mutations to outer variables.
  - **Module-level `const` bindings:** Local and imported `const` values are modeled as deeply immutable and fixed at their initializer; later mutations (e.g., from top-level statements, unselected functions, other modules, or aliases) are not modeled.
  - **Mutation during `for..of`:** Mutating or resizing the iterated collection inside `for..of` is unmodeled.

### Structural Equality & Collection Order

`===`, `Set` membership, and `Map` keys use **structural value equality**, whereas JavaScript compares objects and arrays by **reference identity**.

- **Assumed:** Verified code does not rely on JS reference identity for `Set` elements, `Map` keys, or `===` on non-primitives.
- **Iteration order:** `Set` and `Map` iteration are modeled as arbitrary order rather than JS insertion order.

### Mathematical Numbers

`number` is modeled as unbounded `int` (or exact `real` when fractional literals or real `/` appear), and `bigint` as unbounded `int`.

- **Divergence:** JavaScript `number` is IEEE-754 binary64 (rounding, `NaN`, `±Infinity`, `-0`, precision loss past `±(2^53 - 1)`), and bitwise operators (`<<`, `>>`, `&`, `|`) truncate to signed 32-bit integers and mask shift counts with `& 31`.
- **Assumed:** Values stay in the domain where mathematical arithmetic agrees with JS, and bitwise ops do not rely on 32-bit wraparound or shift counts ≥ 32.
- See [DESIGN_NUMBERS.md](DESIGN_NUMBERS.md) for opt-in numeric models.

### Strings

Strings follow the configured `string-semantics` setting ([DESIGN_STRINGS.md](DESIGN_STRINGS.md)):

- **`unicode-scalar` (default):** Unicode scalar sequences (`"😀".length === 1`); astral characters differ from JS offsets/lengths and lone surrogates are outside the domain.
- **`javascript-utf16` (Dafny only):** UTF-16 code-unit sequences matching JS (`"😀".length === 2`).
- In both modes, `toLowerCase`/`toUpperCase` are specified only on ASCII, `split` requires a non-empty delimiter, and `String.fromCharCode` does not wrap.

### Types, Plain Data, and Effects

- **Types & preconditions:** Unchecked `any` casts, untrusted JS callers violating TS types, and callers violating `//@ requires` are outside the static proof.
- **Plain data:** Objects are assumed to be plain data—no `Proxy` traps, prototype mutation, custom `valueOf`/`toString`, or side-effecting getters/setters.
- **Control flow & effects:** `throw` is proved unreachable under preconditions; runtime errors (stack overflow, OOM) are unmodeled; `async` without `await` unwraps `Promise<T>` to `T`; `//@ skip` omits statements; extern calls are assumed deterministic unless marked `//@ impure`.

### Recursion, Tail Calls, and Call-Stack Depth

Dafny and Lean prove termination with unbounded call depth, whereas JavaScript has a finite call stack and common engines do not implement proper tail calls.
Even strictly tail-recursive functions that verify in Dafny or Lean can throw `RangeError: Maximum call stack size exceeded` on large inputs in Node.js or browsers.

---

## Backend Differences

- **Dafny (primary):** Checks array bounds, division by zero, termination, and call preconditions. Supports `javascript-utf16`, `class`, `//@ impure`, `//@ assume`, and `//@ autohavoc`.
- **Lean / Velvet 2 (secondary):** Currently has obligation-checking gaps relative to Dafny (defaulted array/string indexing instead of verified bounds, unchecked preconditions on executable `Pure` mirrors) and supports Unicode-scalar strings only. See [SPEC_LEAN.md](SPEC_LEAN.md) for current parity.
