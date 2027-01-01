# LemmaScript Tools — Internal Architecture

The `lsc` toolchain translates annotated TypeScript to formal verification artifacts (Lean or Dafny), using [ts-morph](https://ts-morph.com/).

## Pipeline

```
TS source (.ts)
  → extract       (ts-morph → Raw IR)
  → resolve       (Raw IR → Typed IR; types, callback bindings, `flow-facts.ts` narrowing)
  → alias-check   (Typed IR check; rejects in-place mutations through live aliases)
  → narrow        (Typed IR → Typed IR; `someMatch`/`tagMatch` rewrites + `checked-reads.ts`)
  → autohavoc     (Typed IR → Typed IR; opt-in `//@ autohavoc` over-approximation)
  → transform     (Typed IR → IR; `Place` write-back, callback lowering, `#349` `let _cmpN`)
  → peephole      (IR → IR, local rewrites that eliminate Some/None ceremony)
  → emit          (IR → Lean text or Dafny text)
```

## Three IRs

### Raw IR (`rawir.ts`)

Structured AST from ts-morph. Expressions are nodes, not strings. Has declared type references (`tsType: "Packet"`) but no resolved types. Close to TS syntax.

Lambda parameters keep their `rest` marker and `defaultValue` for resolve to bind against the call's argument list.

- `RawExpr`: var, num, str, bool, binop, unop, call, index, field, record, arrayLiteral, lambda, conditional, optChain (`obj?.…`), nullish (`a ?? b`), emptyCollection (`new Map`/`new Set`), nonNull (`e!`); spec-only: result (`\result`), forall, exists, havoc
- `RawStmt`: let, assign, return, break, continue, expr, if, while, switch, forof, throw; spec-only: ghostLet, ghostAssign, assert
- `//@ ` annotations remain as strings (parsed by specparser in the resolve pass)

### Typed IR (`typedir.ts`)

Raw IR annotated with resolved types and classifications. Produced by a resolve pass that runs once. Still TS-shaped, not backend-shaped.

Each expression carries:
- `ty: Ty` — resolved LemmaScript type (nat, int, bool, array, user, etc.)
- Calls carry `callKind` (pure, method, spec-pure, unknown)
- Discriminant fields identified

Each statement carries type information for variables. Unsupported patterns (data-carrying variant equality, return in loop) are rejected here with source locations.

### IR (`ir.ts`)

Backend-neutral intermediate representation. Produced by the transform from Typed IR. Consumed by either emitter. Types are preserved as `Ty` objects (not converted to strings) — each emitter converts to its own type syntax.

Type names: `Expr`, `Stmt`, `Module`, `MatchArm`, `StmtMatchArm`, and `Decl` = `Inductive` | `Structure` | `FnDef` | `FnDefByMethod` | `FnMethod` | `Namespace` | `ClassDecl` | `ConstDecl` | `TypeAlias` | `ExternDecl`. (`FnDefByMethod` is a `//@ pure` function whose body can't be a pure expression — emitted as a Dafny function-by-method.)

Shared exhaustive traversal combinators for all three IRs (`forEach*Child`, `map*Children`, `walkRawStmts`, `map*`, `any*`) live in their respective IR modules; see [DESIGN_TRAVERSALS.md](DESIGN_TRAVERSALS.md).

## Phases

**Extract** (`extract.ts`): ts-morph → Raw IR. Walks the TS AST, produces structured expression nodes. Only string outputs are `//@ ` annotation text. Two backend-neutral CLI commands stop here. `lsc extract foo.ts` dumps the Raw IR as JSON — external tools can consume it instead of re-parsing TS, e.g. [lemmascript-claimcheck](https://github.com/midspiral/lemmascript-claimcheck) reads each function's `//@ contract`, `requires`, and `ensures` to check the prose against the spec. `lsc info foo.ts` writes `foo.ts.json`, a per-function spec summary (`{ name: { sig, requires, ensures, decreases } }`, class methods keyed `Class.method`) — see `info-command.ts`. `lsc info --typed foo.ts` goes further — through resolve/narrow/autohavoc — and prints the machine-readable Typed IR contract (typed signatures, spec ASTs, flags, body-kind census, emitted-Dafny-name map) to stdout for satellites like [lemmascript-crosscheck](https://github.com/midspiral/lemmascript-crosscheck); see SPEC.md §7.5.

**Resolve** (`resolve.ts` + `flow-facts.ts`): Raw IR → Typed IR. Resolves types from ts-morph type info and `//@ type` annotations. Classifies calls. Identifies discriminants. Rejects unsupported patterns. Parses `//@ ` annotations with the specparser. Flow-sensitive narrowing lives in `flow-facts.ts` (separate from lexical `Env` storage types), providing `assume`, `invalidate`, `join` / `joinAll`, and `leaveScope` over narrowed variables, pure access paths (`a.b.c`, plus pure indexed paths in specs), and `k in m` map-membership facts; see [DESIGN_FLOW.md](DESIGN_FLOW.md). Narrowing here changes types; structural narrowing remains in `narrow.ts`. Resolve also binds inline callbacks to their actual arguments and simplifies symbolic rest observations; see [Callback binding and lowering](#callback-binding-and-lowering).

**Alias check** (`alias-check-pass.ts` + self-verified `alias-check.ts`): Typed IR validation pass run right after resolve (before narrow). Combines backward liveness with forward alias tracking to reject in-place mutations (`push`, index assignment, `Map.set`, `Set.add`, field writes) on a binding while another alias to the same mutable container is still read afterward. Read-only sharing, dead-source moves, and explicit clones are allowed.

**Narrow** (`narrow.ts` + `checked-reads.ts`): Typed IR → Typed IR. Owns all structural narrowing — both for optional checks and for discriminated unions. `Option` patterns rewrite to `someMatch` (deferring when the narrowed path may be reassigned inside the branch, or for spec indexed paths so bounds guards like `rs.length > 0` are never reordered past the subscript); discriminant patterns (`x.kind === "v"`, `'k' in x`, `Array.isArray(x)` for synthesized array-unions, `x.kind !== "v") return; ...`) rewrite to `tagMatch`. Also handles `==>` premise narrowing in specs, `left ?? right` (nullish coalescing, including non-optional operands), `k in m ? m[k] : default` for map-typed `m`, and `obj?.<chain>` for any combination of `?.field`, `?.foo()`, `?.[i]`, and continuations (via the `optChain` IR node). At the end of `narrow`, `checked-reads.ts` wraps remaining narrowed reads of `Option<T>` or `Nullish<T>` storage (e.g. `while` conditions, definite assignment, `||` chains, reassigning branches, or spec indexed paths) in `checkedUnwrap` nodes and projects narrowed synthesized array-union reads to `.arr` / `.val`. `narrow-checks.ts` validates post-narrow IR invariants in unit tests and fuzzers (sharing storage-type lookup helpers with `checked-reads.ts`). The pass owns *where* a condition sits; *what* a condition establishes lives in `condition-facts.ts` (shared with resolve). See [Narrow rules](#narrow-rules) below and [ARCHITECTURE_NARROWING.md](ARCHITECTURE_NARROWING.md).

**Auto-havoc** (`autohavoc.ts`): Opt-in (`//@ autohavoc`) Typed IR pass run after narrow. Replaces unmodellable expressions with arbitrary `havoc` values while preserving contracted sinks (`//@ requires`); no-op unless a function opts in.

**Transform** (`transform.ts` + `place-lowering.ts` + self-verified `places.ts`): Typed IR → IR. Consumes resolved types and classifications. Pattern-matches on `ty` to decide: constructor vs string, `.toNat` vs direct, `if` vs `match`, pure def vs method. Configured with `TransformOptions` for backend-specific behavior (`backend`, `monadic`). Lowers `someMatch` to a presence test on `Option` or `Nullish` — substituting the binder for any pure access path scrutinee, or lowering naively when the scrutinee is complex (narrow pre-bound the someBody) — and routes in-place mutations through `Place` write-back frames so `someMatch` binders and underlying `Option` storage stay in sync. Imperative union `switch` / `tagMatch` arms match with wildcards and operate directly on live scrutinee storage (while pure functions destructure into match binders). For executable optional comparisons with precondition-bearing operands, hoists the operand into `let _cmpN` before matching.

For array callbacks, transform invokes `lowerIndexedCallback` from `callback-lowering.ts` after lowering the receiver and arguments. This shared adapter constructs ordinary IR inside transform; it does not run as a separate module-wide phase.

**Differential fuzzing** (`tools/fuzz/narrowing-fuzz.ts`, `semantic-oracle.ts`, `imperative-oracle.ts`): `npm --prefix tools run fuzz:semantic` and `npm --prefix tools run fuzz:imperative` run property-based differential tests comparing Node execution against Dafny verification (including false-proof refutation and dropped-precondition checks). Unit tests in CI run a minimal smoke budget of each fuzzer so they don't atrophy; run `npm --prefix tools run test:fuzz` (sets `LSC_FULL_FUZZ=1`) offline for the full multi-run shrinking and refutation suites. See [formal/narrowing-shootout.md](formal/narrowing-shootout.md).

**Peephole** (`peephole.ts`): IR → IR. Local rewrite rules applied bottom-up to fixed point. Eliminates wrap-then-unwrap ceremony around partial-access expressions like `m.get(k)` (which is internally lowered to `methodCall(map, "get", [k])` and emits as `(if k in m then Some(m[k]) else None)`). See [Peephole rules](#peephole-rules) below.

**Emit** (`lean-emit.ts` / `dafny-emit.ts`): IR → text. Each emitter maps `Ty` objects to backend type syntax and method calls to backend-specific syntax.

## Options

`config.ts` owns the `OPTION_SPECS` registry, nearest-ancestor
`lemmascript.json` discovery, JSON and `//@ option` validation, defaults, and
cross-option checks. `lsc.ts` merges explicit project values with eligible
top-of-file overrides and resolves once per source file, then passes options to
extraction and emission. Those phases do not read config files.

Before copying cross-file contracts, the CLI checks that dependencies share the
root's string model, following imports, re-exports, and selected callees.
`string-semantics` controls literal validation, Dafny character helpers, and the
saved model header. Verification reads that header and the additions-only gate
checks it against the generated companion. `dafny-library` independently selects
collection helpers; the shared compatibility check requires `local` for UTF-16.
See [DESIGN_STRINGS.md](DESIGN_STRINGS.md) for the model boundaries.

`proof-dir` is consumed only by `lsc.ts`, which maps the complete Dafny companion
set before calling the command helpers. `dafny-preambles` is resolved in `lsc.ts`
against the config and artifact directories, passed into `emitDafnyFile` (deduplicated
`include`s at the top, `inline` code in the preamble slot), checked for missing active
`include` files before writing artifacts, and verified with `--verify-included-files`.
`TransformOptions` remains separate
backend-intrinsic pipeline configuration.

## Method Calls

All TS `receiver.method(args)` calls produce `methodCall` IR nodes carrying the receiver, its type, the TS method name, the args, and a `monadic` flag. No renaming — the IR stores the TS name (`"map"`, `"indexOf"`, `"with"`, `"get"`, etc.) and the receiver type disambiguates.

Each emitter dispatches on `(receiverTy, method)` to decide syntax. For example, `(array, "filter")` → Lean: `arr.filter f`, Dafny: `Std.Collections.Seq.Filter(f, arr)` by default (`SeqFilter(f, arr)` with `dafny-library: local`). Unsupported `(type, method)` pairs error at emit time.

`app` is reserved for receiver-less calls: user-defined functions, `Pure.fnName(...)`, `JSFloorDiv(a, b)`, `SetToSeq(s)`.

## Callback Binding and Lowering

| Stage | Responsibility |
|---|---|
| [Extract](tools/src/extract.ts) | Keep each lambda parameter's rest marker and default initializer in Raw IR. |
| [Resolve](tools/src/resolve.ts) | `resolveCallback` binds the lambda to JavaScript's argument list (`callbackArgumentTypes` in [builtins](tools/src/builtins.ts)). Env lookups record which slots are read; unused trailing slots are dropped. Rest is a symbolic pack (`.length`, constant index). Defaults resolve with every parameter in scope; a literal default closure is emitted after the parameters it captures, other initializers keep source order. |
| [Callback lowering](tools/src/callback-lowering.ts), inside transform | `lowerIndexedCallback` rewrites a callback that reads the index or source into an operation over `arrayRange(source.size)`, binding the receiver once. `filter`/`find` map positions back to elements; predicates guard out-of-range indices so backend helpers stay total. Returns `null` when no extra slot is read, leaving unary output unchanged. |
| Emit | `arrayRange` is Dafny's `CallbackIndices(n)` (except under `map`, which becomes a plain `seq(n, i => ...)` comprehension) or Lean's `(Array.range n).map Int.ofNat`. |

```text
xs.map((value, ...rest) => value + rest[0])
  resolve   → xs.map((value, index) => value + index)
  transform → let source = xs;
              arrayRange(source.size).map(i => source[i] + i)
```

## Externs

When a call resolves to a function declared in a *different* `.ts` file, extract records it as a `RawExtern` (resolved to `TExtern`, lowered to `ExternDecl`). The Dafny emitter renders it as a top-of-file `function {:axiom} Name(...): R` by default, or as a body-less `method {:axiom}` when selected by `extern-default: impure` or `//@ impure`; the latter gives every call an independent result. A source `//@ pure` overrides an impure project default. In both cases the source `requires`/`ensures` are lifted along. Externs are emitted before all other declarations so they're in scope everywhere.

## Spec Expression Parser

The specparser (`specparser.ts`) parses `//@ ` annotation expressions into `RawExpr` nodes during resolve. Extraction also calls `renameSpecVariables` in this module to rename free annotation references while preserving strings, field names, record keys, quantified variables, and formatting.

## Adding a New Feature

1. **Extract**: add the TS construct to Raw IR (and update the exhaustive child combinators in `rawir.ts` / `typedir.ts` / `ir.ts` for any new IR variants; see [DESIGN_TRAVERSALS.md](DESIGN_TRAVERSALS.md)).
2. **Resolve**: add type resolution and classification for the new construct.
3. **Narrow** (only if it introduces a narrowing pattern): add a rule that detects the pattern and rewrites to `someMatch`.
4. **Transform**: add an IR lowering rule that pattern-matches on the typed node.
5. **Emit**: add backend-specific rendering in each emitter if the new IR node needs special syntax.

## Scoping

See [DESIGN_LEXICAL.md](DESIGN_LEXICAL.md) for the rationale, worked examples,
and the division of responsibility between extraction's names and resolve's environments.

Extraction's [LexicalNames](tools/src/lexical-names.ts) assigns names by TypeScript symbol identity before extracting a function or method. It renames conflicting locals when bare blocks are flattened, for-loop counters are hoisted, or branches absorb a continuation. It also renames any local, loop variable, or callback parameter that shadows an enclosing binding of the function (or a declaration of the same file), so no binding shadows another after extraction and later passes can identify a variable by name. A quantified variable in an annotation that reuses a name in scope is freshened in resolve for the same reason. For example, `{ const p = 5; } return p` inside a function with parameter `p` gives the inner binding a distinct name such as `p_2`; the return still reads `p`. The source AST stays unchanged, and sibling bindings whose scopes remain separate keep their names.

When extending extraction:

- Use `sourceName(node)` for local binding names and runtime references, including assignment-target roots and shorthand-property values. Keep field names and record keys unchanged.
- Route scope-sensitive annotations through `LexicalNames.spec` / `specName` with their original AST location and comment position when available. `withScope` and `ghost` track specification-only bindings; `typeNames` carries local type overrides to renamed bindings. Keep annotation renaming in this shared path.
- Keep decisions about lost or extended scopes in `scopeOf` / `loweredScope`. Update those rules when adding a construct whose lowering changes a binding's scope.
- Use `freshName` for compiler-generated names. `LexicalNames` registers source and ghost renames with `reserveName` so later passes avoid them; preserve this reservation when adding a renaming path.

`rejectForwardLocalCaptures` checks arrow bodies before extraction: a closure over a local `let`/`const` declared later cannot be constructed in the current backend model. Callback parameter defaults use their separate initialization rules in resolve.

The resolve pass uses linked environments (Scheme-style). Each binding is a frame with one name, one type, and a pointer to the parent:

```ts
interface Env { name: string; ty: Ty; parent: Env | null }
```

`let` extends the chain with the variable's declared storage type. Lookup walks it; extending a scope does not mutate or copy existing frames. `resolveStmt` returns `[TStmt, Env]` so bindings thread through a block. `while` and `forof` resolve their bodies with `resolveBlock` so inner bindings don't leak out. `if`/`else` and `switch` use `resolveBlockWithFlow` with `flow-facts.ts` (`assume`, `invalidate`, `join` / `joinAll`, `leaveScope`) to keep inner bindings scoped while merging surviving narrowings on outer variables, paths, and map indices. `let x = init` resolves init before adding x to the env. [Callback](#callback-binding-and-lowering) frames add an `onRead` hook, a replacement value, or a symbolic rest pack; shadowing is unchanged.

## Known Limitations

- **Data-carrying variant equality**: `//@ requires m.tag === "b"` where `b` carries data throws an error. Use `switch` to destructure instead.
- **Impure builtin in a narrowing ternary guard**: `opt !== undefined && x?.someHof(...) ? a : b` leaves `opt` un-unwrapped, and the backend rejects the output. Narrow's ternary rule declines on calls transform would hoist out of the arm (where the arm's binder is out of scope), and nothing else unwraps. Affects HOFs and mutators; registry-`pure` builtins are fine (`examples/pureGuard.ts`).
- **For-of desugaring leaks index variable**: `_x_idx` is visible in `//@ invariant` and `//@ done_with` annotations.
- **Spec annotations are strings**: `//@ ` expressions are parsed by the specparser, not extracted from ts-morph. They don't benefit from the structured raw IR.

## Lean Backend

### Pipeline

```
TS source (.ts)
  → extract     (ts-morph → Raw IR)
  → resolve     (Raw IR → Typed IR)
  → alias-check (Typed IR check)
  → narrow      (Typed IR → Typed IR; incl. `checked-reads.ts`)
  → autohavoc   (Typed IR → Typed IR; opt-in, Dafny only)
  → transform   (Typed IR → IR, with LEAN_OPTIONS)
  → peephole    (IR → IR)
  → emit        (IR → Lean text)
```

### Commands (`lean-commands.ts`)

- `lsc gen --backend=lean foo.ts` — generate `.types.lean` + `.def.lean`
- `lsc check --backend=lean foo.ts` — gen + `lake build`

The Lean workspace uses Velvet 2 from the sibling `../velvet` checkout on the
`lemma2` branch and the version in `lean-toolchain`. See [setup](README.md#setup).

## Dafny Backend

### Pipeline

```
TS source (.ts)
  → extract     (ts-morph → Raw IR)
  → resolve     (Raw IR → Typed IR)
  → alias-check (Typed IR check)
  → narrow      (Typed IR → Typed IR; incl. `checked-reads.ts`)
  → autohavoc   (Typed IR → Typed IR; opt-in)
  → transform   (Typed IR → IR, with DAFNY_OPTIONS)
  → peephole    (IR → IR)
  → dafny-emit  (IR → Dafny text)
```

### Two-File System

Each TS source produces two Dafny files:

- **`foo.dfy.gen`** — always regeneratable from TS. The merge base.
- **`foo.dfy`** — source of truth. Starts as a copy of `.dfy.gen`, then accumulates user/LLM proof additions. The diff between `.dfy.gen` and `.dfy` must be additions-only.
- **`foo.dfy.base`** — transient three-way-merge anchor. `gen`, `gen-check`, and `check` seed it with the previous `.dfy.gen` when overwriting a changed generation beside an existing `.dfy` and no base exists yet. A conflict or additions-only failure retains the old anchor; verification failure after a clean additions-only merge advances it to the new gen. A passing additions-only `check`/`gen-check` or successful `regen` (including with `--no-verify`) removes it. Do not discard it simply because a command failed.

With `proof-dir`, `lsc.ts` mirrors the source's config-relative directory under
the configured root and places `.dfy.gen`, `.dfy`, `.dfy.base`, and
`.dfy.merged` together there. The command helpers receive mapped paths and do
not implement routing themselves.

### Commands (`dafny-commands.ts`)

- `lsc gen --backend=dafny foo.ts` — generate `.dfy.gen` + seed `.dfy`
- `lsc gen-check --backend=dafny foo.ts` — gen + additions-only check (no `dafny verify`)
- `lsc regen --backend=dafny foo.ts` — regenerate `.dfy.gen`, three-way merge, verify
- `lsc check --backend=dafny foo.ts` — gen + additions-only check + `dafny verify`

`check`, `gen-check`, and `regen` apply the proof-addition rules to the source's registered `proof-files`. Each verification passes those files to Dafny alongside the generated companion.

`check` and `regen` pass an optional `RunLog` (`run-log.ts`) to these helpers, and each records the stage it detects: `dafnyCheckDiff` records `diff`, `dafnyVerify` records `ok`/`verify`/`resolve`, and `dafnyRegen` records `conflict` and `--no-verify` runs. Recording lives in the helpers only because they end runs with `process.exit`; if they ever return outcomes instead, it belongs in `lsc.ts`. Dafny keeps inherited stdio; member outcomes come from `--log-format text` written to a temp file.

`lsc runs` (`runs-command.ts`) reads those records back and derives catches. It relies on names the emitter and extractor own: `DAFNY_HELPER_NAMES` (every function, predicate, lemma and method in the Dafny preambles, which are not counted as user code) and `ENSURES_LEMMA_SUFFIX` from `dafny-emit.ts`, and `AnnotKind` from `extract.ts`, whose every keyword it must classify as spec or proof scaffolding (the typecheck fails otherwise).

## Narrow Rules

`narrow.ts` (structural-narrowing rewrite pass) takes typed IR and rewrites narrowing patterns into IR nodes that transform lowers uniformly: `someMatch` (binary, for optional checks) or `tagMatch` (multi-case, for discriminated unions). Each carries the scrutinee, the matched cases, and the fallthrough.

Only the first test may become the outer match (see [Guard order](ARCHITECTURE_NARROWING.md#guard-order)). A later optional check in `A && B` stays inside the branch where `A` holds. For an `if` without an `else` or a discarded expression, the walker splits the guards before descending. For a spec premise with an optional presence test, `A && B ==> C` becomes `A ==> (B ==> C)`.

For terminating `||` guards with distinct optional paths, the walker emits successive exits in source order. The shortcut for `x?.field !== literal` requires a literal because the other operand still runs when `x` is absent.

Throughout, `e !== undefined` includes equivalent forms: `undefined !== e`, bare truthiness `e` where `e` is optional-typed, and (for the negative direction) `e === undefined`, `undefined === e`, `!e`. A double negation `!!c` is the same check as `c`, so `!!e` is a truthiness form and `!!!e` a negative one.

**Statement-level rules — optional narrowing**

| Pattern | Rewrites to |
|---------|-------------|
| `if (e !== undefined) S [else E]` (some-branch non-empty) | `someMatch e { Some(_e_val) => S, None => E }` |
| `if (e === undefined) terminate; rest` (some-branch empty + rest) | `someMatch e { Some(_e_val) => rest, None => terminate }` |
| `if (x?.chain !== literal) terminate; rest` | `someMatch x { Some(_x_val) => [if (_x_val.chain !== literal) terminate; rest], None => terminate }` |
| `if (A && B) S` (no else, with a presence test in the chain) | `if (A) { if (B) S }` (split left-to-right before walking) |
| `A && B;` (discarded expression with a presence test in the chain) | `if (A) { B; }` (split left-to-right before walking) |
| `if (A \|\| B \|\| ...) terminate; rest` (distinct optional paths) | `if (A) terminate; if (B) terminate; ...; rest` (split in source order) |

**Statement-level rules — discriminated-union narrowing** (emit `tagMatch` IR)

| Pattern | Rewrites to |
|---------|-------------|
| `if (x.kind === "v1") S1 [else if (x.kind === "v2") S2 ...]` (also `'k' in x` and `Array.isArray(x)` forms) | `tagMatch x { v1 => S1, v2 => S2, ..., _ => fallthrough }` |
| `if (x.kind !== "v") terminate; rest` (also `!Array.isArray(x)` form) | `tagMatch x { v => rest, _ => terminate }` |
| `if (Array.isArray(path) && rest) S [else]` | `tagMatch path { ArrayBranch => if rest S [else] }` |

For the chain and neg-early-return rules, the `Array.isArray(x)` / `!Array.isArray(x)` discriminant forms match bare-var scrutinees; path scrutinees like `m.content` go through the guarded-if and expression-form rules below.

**Expression-level rules**

| Pattern | Rewrites to |
|---------|-------------|
| `e !== undefined ? a : b` | `someMatch e { Some(_e_val) => a, None => b }` |
| `e !== undefined && rest ? a : b` | `someMatch e { Some(_e_val) => if rest then a else b, None => b }` |
| `opt ? a : b` (truthiness; cond is optional-typed) | `someMatch opt { Some(_opt_val) => a, None => b }` |
| `left ?? right` (nullish coalescing) | `someMatch left { Some(_v) => _v, None => right }` |
| `left \|\| right` (nullable left) | Drop falsy payloads from `left`, then use the same match as `??`. |
| `path !== undefined [&& rest] ==> B` (spec implication) | `someMatch path { Some(_p_val) => (rest ==> B), None => true }` |
| `optChain(obj, chain)` (from extract's `obj?.<chain>` — chain may be field/call/index steps) | `someMatch obj { Some(_oc{N}_val) => apply(chain, _oc{N}_val), None => undefined }` |
| `k in m ? m[k] : default` (`m` map-typed; then-branch is exactly `m[k]`, `default` non-optional) | `someMatch m[k] { Some(_m_k_val) => _m_k_val, None => default }` |

For `?.`, `??` and nullable `||`, `someMatch` selects the payload or the absent arm. Both `Null` and `Undefined` take the absent arm on `Nullish<T>` storage. Strict comparisons still distinguish the two sentinels. After both are excluded, `checked-reads.ts` can project the payload. See [SPEC.md §6.1](SPEC.md#61-rules).

The `&&`-ternary and `==>` rules recurse on the inner expression so chained checks become nested matches. Each arm retains its own lifted calls. This also applies to a ternary in a variable initializer, so the fallback runs only when selected.

The `k in m` map rule mirrors the discriminant-`in` path but is gated on `map`; the existing Dafny `Map.get` peephole then collapses the result back to `if k in m then m[k] else default`.

**Expression-level rules — `Array.isArray` narrowing** (synthesized array-unions, discriminant `"__isArray__"`; emit `tagMatch` IR). The matched arm rewrites bare `x` references to the variant's payload field (e.g. `x.arr`) at transform time; scrutinee may be any narrowable path (var or field chain).

| Pattern | Rewrites to |
|---------|-------------|
| `Array.isArray(x) ? a : b` (or `!Array.isArray(x) ? a : b`) | `tagMatch x { ArrayBranch => a } fallthrough b` (`NonArrayBranch` when negated) |
| `(Array.isArray(path) && rest) ? a : b` | `tagMatch path { ArrayBranch => rest ? a : b } fallthrough b` |
| `Array.isArray(x) ==> B` (or `!Array.isArray(x) ==> B`) | `tagMatch x { ArrayBranch => B, _ => true }` (`NonArrayBranch` when negated) |

The `==>` form mirrors `ruleImplOptional`: the unmatched variant becomes a vacuous-`true` fallthrough, since the implication is trivially satisfied when the premise is false.

**Scrutinee handling**

The path-narrowing rules accept any pure access path (`var(x)`, `field(var(o), f)`, or any depth of `field(field(...), name)`) — matching TS, which narrows access paths but not method-call results. The rules build `someMatch` with the body still referencing the scrutinee; transform substitutes narrowed (non-nullable) reads of the path via `replacePathInTExpr` / `replacePathInTStmts` at lowering time, leaving reads still typed `optional`/`nullish` (such as shared exits or falsy `else` branches) on storage. Binder name joins the path: `_root_val` for a bare var, `_root_f1_f2_val` for `root.f1.f2`.

The value operations `?.`, `??`, and nullable `||` also accept complex scrutinees. Narrow uses a fresh binder for the payload. Resolve checks optional chain arguments and computed keys with the receiver known to be present.

The statement-level discriminant rules require the scrutinee to be a simple var (`x.kind === "v"` requires `x` to be a var; likewise the `Array.isArray(x)` statement forms). Pure functions destructure arms into per-field match binders (`transformPureMatch` / `transformPureSwitch`), while imperative methods (`emitMatchStmt` / `emitSwitchStmt`) match with wildcards and read/update live storage directly (with `checked-reads.ts` projecting narrowed synth array-union paths to `.arr` / `.val`). Discriminator must be the named discriminant field of a user `discriminated-union` type. The expression-form `Array.isArray` rules relax this to any narrowable path (var or field chain).

## Peephole Rules

Local IR-to-IR rewrites applied bottom-up to fixed point at each node, in `peephole.ts`. They eliminate Some/None ceremony that comes from `Map.get(k)` and `Record<K,V>` index access (both lowered to `methodCall(map, "get", [k])`, which `dafny-emit` renders as `(if k in m then Some(m[k]) else None)`).

Each rule is local and semantics-preserving. The pass takes a `backend` parameter — some rules are Dafny-only (see below).

### Map.get rules (both backends)

**Expression rules**

| Pattern | Rewrites to |
|---------|-------------|
| `match m.get(k) { Some(v) => sb, None => nb }` | `if k in m then (let v = m[k] in sb) else nb` |
| `let x = m.get(k) in match x { Some(v) => sb, None => nb }` (when `x` not used in arms) | `if k in m then (let v = m[k] in sb) else nb` |

**Statement rules**

| Pattern | Rewrites to |
|---------|-------------|
| `match m.get(k) { Some(v) => sb, None => nb }` (statement-level) | `if k in m { var v := m[k]; sb } else { nb }` |
| `let x = m.get(k); match x { Some(v) => sb, None => nb }` (when `x` not used in arms or after) | `if k in m { var v := m[k]; sb } else { nb }` |

The let-collapse rules require the bound variable to not be referenced in either match arm or, for the statement form, after the match (conservative reference check, no shadowing analysis). Otherwise the binding and match are preserved.

The bound value `m[k]` is captured once via `let` (expression form) or `var` (statement form). Substitution would re-evaluate `m[k]` at every use, which changes semantics if the body mutates `m`.

### Boolean simplification rules (Dafny only)

| Pattern | Rewrites to |
|---------|-------------|
| `if c then false else true` | `¬c` |
| `if c then true else false` | `c` |
| `if c then b else false` | `c && b` |
| `if c then true else b` | `c \|\| b` |

These apply only for the Dafny backend. They emit `∧`/`∨` in the IR, which:
- Dafny renders as `&&`/`||` — short-circuit Bool, sound for termination analysis when the right operand contains a recursive call.
- Lean renders as `∧`/`∨` — Prop conjunction/disjunction, which evaluate both arguments. For recursive functions like `if n = 0 then true else f(n - 1) ∧ ...`, the recursive call appears unconditionally in the term and Lean's structural-termination check fails.

For Lean we keep the original `if-then-else` form, which preserves the conditional structure and lets Lean see that the recursive branch is reachable only when the guard holds.

### Emitter precedence

The Dafny emitter wraps `if-then-else` and `let` (var-binding) expressions in parentheses (alongside `match`). Without the parens, an outer `arr[idx]` post-fix would parse into the else branch — e.g., `if c then a else []` followed by `[i]` becomes `... else [][i]` which type-checks against the `[]` rather than the whole if. Always wrapping is verbose but safe.

## Current State

| File | Phase | Role |
|------|-------|------|
| `rawir.ts` | Types | Raw IR type definitions |
| `extract.ts` | Extract | ts-morph → Raw IR |
| `extract-types.ts` | Extract | Lowers ts-morph `Type`/`TypeNode` → `Ty`; synthesizes array unions & opaques |
| `lexical-names.ts` | Extract | Source and ghost binding names, annotation renaming, forward-capture checks |
| `specparser.ts` | (parser) | Parses `//@ ` annotations → RawExpr |
| `spec-type-parser.ts` | (parser) | Self-verified tokenizer and parser for `//@` type annotations (verified in CI via `LemmaScript-files.txt`) |
| `spec-type.ts` | (parser) | Thin adapter from `spec-type-parser.ts`'s `SpecTy` → `Ty` |
| `resolve.ts` | Resolve | Raw IR → Typed IR (types, `storageTy`, callback binding, flow narrowing) |
| `typedir.ts` | Types | Typed IR type definitions (incl. `someMatch`/`tagMatch`/`checkedUnwrap`/`nullish`) |
| `alias-check.ts` | Alias check | Self-verified pure live-alias conflict kernel (verified in CI via `LemmaScript-files.txt`) |
| `alias-check-pass.ts` | Alias check | Backward liveness + forward alias tracking; rejects live-alias mutations |
| `narrow.ts` | Narrow | Typed IR → Typed IR (structural narrowing → `someMatch` / `tagMatch`) |
| `checked-reads.ts` | Narrow | Post-narrow `checkedUnwrap` insertion (`Option`/`Nullish`), synth array-union `.arr`/`.val` projections, and shared storage-type helpers |
| `narrow-checks.ts` | (test/fuzz) | Post-narrow IR invariant checks (unwrapped optional/nullish and binder-collision checks; used by tests and fuzzers) |
| `condition-facts.ts` | (shared) | What a condition establishes — detection + materializers, used by narrow, resolve, transform |
| `autohavoc.ts` | Auto-havoc | Opt-in `//@ autohavoc` abstraction replacing unmodellable expressions with `havoc` |
| `places.ts` | Transform | Self-verified pure `PlacePath` kernel (verified in CI via `LemmaScript-files.txt`) |
| `place-lowering.ts` | Transform | Unified write-back through active `someMatch` unwrap frames and nested field updates |
| `callback-lowering.ts` | Transform | Lowers multi-parameter JS array callbacks `(el, idx, arr)` to `arrayRange` |
| `ir.ts` | Types | Backend-neutral IR type definitions |
| `transform.ts` | Transform | Typed IR → IR (`Place` write-back, callbacks, `#349` `let _cmpN`, `Nullish` lowering) |
| `peephole.ts` | Peephole | IR → IR (Some/None ceremony elimination) |
| `types.ts` | (shared) | `TypeDeclInfo`, `FieldInfo`, `VariantInfo`, `tyToCanonical` |
| `typedecls.ts` | (shared) | Declaration lookup (exact / dotted / generic-base-sliced) |
| `builtins.ts` | (shared) | Builtin classification table — one `BuiltinId` per operation, stamped by resolve |
| `names.ts` | (shared) | Fresh-name minting — collision-safe internal identifiers |
| `lean-emit.ts` | Emit | IR → Lean text |
| `dafny-emit.ts` | Emit | IR → Dafny text |
| `dafny-preambles.ts` | Emit | Built-in Dafny helper/datatype preamble registry (`PREAMBLE_CODE`, `DAFNY_PREAMBLE_KEYS`) |
| `dafny-axioms.ts` | Emit/CLI | Built-in preamble axiom metadata and `{:axiom}` scanner for user overrides |
| `dafny-proof-additions.ts` | CLI | Token-level Dafny lexer and additions-only proof-soundness checker |
| `lean-commands.ts` | CLI | Lean gen/check commands |
| `dafny-commands.ts` | CLI | Dafny gen/gen-check/regen/check commands |
| `info-command.ts` | CLI | `lsc info` — per-function spec summary JSON; `--typed` — Typed IR contract for satellites |
| `config.ts` | CLI/shared | Option registry, config discovery/validation, file overrides, artifact path mapping |
| `run-log.ts` | CLI | Run log: `.lemmascript/` directory, source snapshots, one record per Dafny `check`/`regen`; reads records back |
| `runs-command.ts` | CLI | `lsc runs` — catches, open and dropped failures from the run log, with diff evidence and change hints |
| `guard-command.ts` | CLI | `lsc guard` — forwards to optional `lemmascript-guard` CLI |
| `source-projects.ts` | CLI | Per-`tsconfig.json` `ts-morph` `Project` cache for batch and multi-file runs |
| `lsc.ts` | CLI | Wires the pipeline, dispatches to backend |
