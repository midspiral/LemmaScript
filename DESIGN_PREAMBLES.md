# DESIGN_PREAMBLES — Overridable Dafny preambles via `dafny-preambles`

**Status:** implemented.
**Date:** December 2026
**Issues / PRs:** [#451](https://github.com/midspiral/LemmaScript/issues/451) (user control over axiomatic builtins), [#101](https://github.com/midspiral/LemmaScript/pull/101) (full verified `StringSplit`, revived as [string-split-example-lemmascript](https://github.com/midspiral/string-split-example-lemmascript))

## Motivation

The Dafny emitter (`tools/src/dafny-emit.ts`) auto-injects helper preambles from `PREAMBLE_CODE` (`tools/src/dafny-preambles.ts`) when a source file uses a corresponding JavaScript construct. Most helpers are proved inline, but a few — `StringSplit`, `SeqSort`, `SeqSortBy`, `StringToLower`, `StringToUpper` — are emitted as bodyless `{:axiom}` functions with deliberately minimal postconditions so ordinary proofs stay fast.

That default creates two tensions surfaced by #451 and #101:

1. **Zero-axiom projects (#451):** A project that gates proofs on zero `{:axiom}` declarations has no way to swap an axiomatic builtin for a verified Dafny implementation without rewriting the TypeScript source to avoid the builtin.
2. **Stronger or domain-specific specs (#101):** A project may want a stronger specification (for example, `Join(StringSplit(s, d), d) == s` and `!Contains(piece, d)` from #101, or `AsciiToUpper` for an ASCII-only codebase) without forcing every LemmaScript user to pay its Z3 verification cost.
3. **Unanticipated externs:** A project using `//@ extern` (including dotted externs such as `//@ extern Math.sin` or cross-file auto-externs) previously got a fixed bodyless `{:axiom}` declaration and could not attach a verified Dafny model or reusable `.dfy` library without extending `lsc`.

`dafny-preambles` in `lemmascript.json` puts both built-in preamble definitions and `extern:` definitions under explicit project control.

## Requirements

1. **Per-identifier override.** A project overrides individual entries of `PREAMBLE_CODE` by key (`StringSplit`, `StringToUpper`, …), or individual `//@ extern` / cross-file auto-extern declarations by prefixed key (`extern:Math.sin`, `extern:helper`, …). Unlisted keys keep their built-in or default `{:axiom}` definitions byte for byte.
2. **Declared once, validated strictly.** Built-in keys derive from `PREAMBLE_CODE` (`DAFNY_PREAMBLE_KEYS` in `tools/src/dafny-preambles.ts`); extern keys require the `extern:` prefix followed by a valid dot-separated identifier path (`extern:<name>`), preserving strict typo validation for built-in preambles. Unknown non-`extern:` keys, malformed `extern:` keys, unknown entry fields, empty overrides, and invalid paths are errors.
3. **Distinct `include` and `inline` mechanics.** Dafny requires `include` directives at the top of a file and rejects duplicate declarations. Multiple overridden preambles may share one `.dfy` file via `include` (emitted once, deduplicated), while `inline` snippets are emitted in the preamble's normal slot.
4. **Verified includes.** Dafny's `dafny verify foo.dfy` does not verify declarations inside `include`d files by default. `lsc check` and `lsc regen` must verify included preamble files too so an override cannot silently hide an unproved lemma.
5. **User-owned trust boundary.** Preamble overrides are explicit project configuration, not silent proof additions, so `{:axiom}` declarations remain allowed inside overrides. Users audit axioms with `dafny audit`.
6. **Backward compatible and explicit flow.** No `dafny-preambles` key means today's output byte for byte. Consistent with [DESIGN_CONFIG.md](DESIGN_CONFIG.md), `dafny-emit.ts` performs no filesystem I/O; `lsc.ts` resolves paths and passes resolved overrides into emission and verification.

## 1. Configuration (`lemmascript.json`)

Add a config-only option (`fileOverride: false` in `OPTION_SPECS`, like `proof-dir` and `proof-files` — set in `lemmascript.json`, not via `//@ option` directives in `.ts` files):

```json
{
  "dafny-preambles": {
    "StringSplit": {
      "include": "dafny/string-split.dfy"
    },
    "StringToUpper": {
      "inline": "function StringToUpper(s: string): string { AsciiToUpper(s) }"
    },
    "StringToLower": {
      "include": "dafny/my-strings.dfy",
      "inline": [
        "function StringToLower(s: string): string {",
        "  MyStrings.ToLower(s)",
        "}"
      ]
    },
    "extern:Math.sin": {
      "include": "dafny/trig.dfy"
    }
  }
}
```

### Schema and validation

- **Top-level value:** a JSON object mapping preamble identifier (or `extern:<name>`) → override entry. Default: `{}`.
- **Keys:** either a member of `DAFNY_PREAMBLE_KEYS` (exported from `tools/src/dafny-preambles.ts` as the keys of `PREAMBLE_CODE`), or `extern:<name>` where `<name>` is a dot-separated TypeScript identifier path matching an extern's source qualified name (e.g., `"extern:Math.sin"` for `//@ extern Math.sin`, `"extern:helper"` for bare `//@ extern` `helper`). Unknown bare keys fail with the known preamble key list; malformed `extern:` keys fail with a syntax error.
- **Override entry:** a JSON object with at least one of:
  - `"include"`: non-empty relative path ending in `.dfy`, resolved from the directory containing `lemmascript.json` (same rules as `proof-files`: absolute paths rejected, normalized with `path.normalize`).
  - `"inline"`: non-empty `string`, or non-empty `string[]` (joined with `"\n"` so short multiline snippets stay readable in JSON).
  - Any other field on the entry is an error.
- **No `// lsc options:` header token:** `// lsc options:` in `.dfy.gen` only records options that alter Dafny verifier flags (currently `string-semantics=javascript-utf16`). `dafny-preambles` changes generated text directly — just like `safe-slice` and `dafny-library` — so it does not bloat the `.dfy.gen` header.

### Why `include` and `inline` are separate

- **`include`** is for real Dafny code: reusable verified modules (such as #101's 528-line `split.dfy`), shared libraries covering several preambles at once, and anything that benefits from Dafny IDE/LSP checking. Editing an included `.dfy` file does not change `.dfy.gen` and needs no `lsc regen`.
- **`inline`** is for tiny 1–5 line definitions, self-contained fixtures, or a thin adapter bridging an unmodified included module (e.g., `include`ing `split.dfy`'s `module Split` and adapting `Split.Split` to `StringSplit`).

## 2. Emission semantics (`dafny-emit.ts`)

### Keeping `_neededPreambles` untouched

All existing `needPreamble(key)` call sites stay as they are ("by the current book"). Coupled preambles — such as `s.toUpperCase()` requesting both `StringIsAscii` and `StringToUpper`, or `IntToString` requesting `NatToString` — need no special-casing:

- Overriding `StringToUpper` replaces only the `StringToUpper` entry; `StringIsAscii` remains emitted and available if the override uses it (or harmlessly unused if not).
- If an included `.dfy` file already defines a coupled helper such as `StringIsAscii` (or multiple preambles such as `StringSplit`, `StringToLower`, and `StringToUpper`), the user maps each of those keys in `dafny-preambles` to `{ "include": "dafny/my-strings.dfy" }`. Deduplication emits the `include` once and suppresses each overridden built-in definition.

### Extern overrides (`extern:<name>`)

An `ExternDecl` carries its source `qualified` name (e.g., `"Math.sin"`, `"helper"`) alongside its flattened Dafny name (`"Math_sin"`, `"helper"`). When `dafny-preambles` contains `"extern:<qualified>"`:

- The default `function {:axiom}` / `method {:axiom}` declaration is suppressed (and omitted from `dafny.axioms`).
- The override provides the emitted Dafny symbol (`Math_sin` for `Math.sin`, with dots flattened to `_` and Dafny keywords escaped as usual, e.g., `match_` for `match`). As with built-in overrides, the replacement owns its Dafny signature and contracts; Dafny checks call-site compatibility.
- Any `include` joins the same deduplicated top-of-file `include` block (after built-in preamble includes, in extern declaration order) and is checked on disk, verified with `--verify-included-files`, scanned for `Std.` and `{:axiom}`/`@Axiom`, and hashed into `RunLog`'s `dfyHash` through `activePreambleKeys()`.
- Any `inline` text is emitted in the extern's own declaration slot (so it sits alongside user types and declarations) and scanned by `findAxiomTokens` into `unprobedAxioms`.
- Modules that do not emit that extern ignore the entry completely (neither emitting `include`/`inline` nor checking the `include` path on disk).

### Output structure

`emitDafnyFile` assembles the file in four sections:

1. **Headers:** `// Generated by lsc from <file>` and optional `// lsc options: ...`.
2. **Deduplicated `include` block:** walk `PREAMBLE_CODE` in its canonical order for active `_neededPreambles`, then active overridden `extern:<name>` keys in declaration order; for each entry with an `include`, add the artifact-relative POSIX path (`/` separators) to an ordered `Set<string>`. Emit one `include "<relpath>"` line per unique path, right after the headers and before any declarations.
3. **Preamble declarations:** walk `PREAMBLE_CODE` in order; for each `key` in `_neededPreambles`:
   - If `key` has an override: emit its `inline` text if present; emit nothing if it is `include`-only.
   - Otherwise: emit the built-in preamble code as today.
4. **User declarations:** `declLines` as today, with overridden externs replaced by their `inline` text (or omitted when `include`-only).

### Path resolution and `proof-dir`

Because Dafny resolves `include "..."` relative to the `.dfy` file containing the directive, `lsc.ts` resolves each configured `include` path against `path.dirname(configFile)` and then computes `path.relative(artifactDir, resolvedInclude)` (converted to POSIX slashes) before calling `emitDafnyFile`:

```text
project/lemmascript.json          { "proof-dir": "proofs", "dafny-preambles": { "StringSplit": { "include": "dafny/string-split.dfy" } } }
project/src/parse.ts              source
project/proofs/src/parse.dfy.gen  contains: include "../../dafny/string-split.dfy"
```

Missing `include` target files — including transitive `include`s inside included preamble files — are checked only for preambles actively used by the emitted module, right after `emitDafnyFile` and before `dafnyGen` writes anything to disk. That catches typos in `lsc gen`, `gen-check`, `check`, and `regen` with the `lemmascript.json` key name (and prevents `dafnyVerify` from hitting a raw `ENOENT` while scanning for `Std.`), without breaking `lsc extract`, `lsc info --typed`, `--backend=lean`, or files that do not use that preamble.

## 3. Verification, trust boundary, and `regen`

### Verifying included files

By default, `dafny verify foo.dfy` parses and resolves `include`d files without verifying their bodies or lemmas — even a failing `lemma Bad() ensures false {}` in an included file passes silently. Passing `--verify-included-files` to `dafny verify` verifies both direct and transitive user includes while **not** re-verifying `--standard-libraries`.

Accordingly, when a file's emitted Dafny uses one or more `dafny-preambles` `include`s:

- `dafnyVerifyArgs` adds `--verify-included-files` so `lsc check` and `lsc regen` verify the included preamble files (and any transitive includes such as `string-split.dfy` → `split.dfy`).
- `dafnyVerify` reads the active included preamble file contents when checking for `Std.` (matching `proof-files`), so an override referencing `Std.*` receives `--standard-libraries` and participates in the UTF-16 compatibility check.
- Running `dafny verify foo.dfy` standalone by hand still resolves the `include` automatically; pass `--verify-included-files` (or verify the preamble `.dfy` file directly) to verify the included definitions outside `lsc`.

### Trust boundary and axioms

- Preamble overrides are **not** checked by `proofAdditionViolations` (unlike hand-written proof additions in `.dfy` and `proof-files`). Both `inline` and `include`d overrides may contain `{:axiom}` or `assume` if the project explicitly chooses an axiomatic model.
- Eliminating axioms is verified with `dafny audit` on the proof and its included files.
- `additionsOnly` compares `foo.dfy` against `foo.dfy.gen` unchanged: emitted `include "..."` lines and `inline` blocks are generated lines, so hand-written proofs cannot silently delete or modify them.

### `regen` behavior

- Editing an `include`d `.dfy` file leaves `.dfy.gen` identical — no `lsc regen` is required across dependent `.ts` files.
- Changing `dafny-preambles` in `lemmascript.json` (switching `include` paths or editing `inline` code) changes `.dfy.gen` and merges cleanly into existing `.dfy` files via `lsc regen`.

## 4. Pipeline and run log integration

| Module | Change |
|---|---|
| `tools/src/dafny-preambles.ts` | Single source of truth for `PREAMBLE_CODE`, `DafnyPreambleKey`, `DAFNY_PREAMBLE_KEYS`, and `renderPreamble`. |
| `tools/src/ir.ts`, `tools/src/transform.ts` | Carry optional `qualified` source name on `ExternDecl` (populated from `TExtern.qualified`) so dotted externs match `"extern:<qualified>"`. |
| `tools/src/dafny-emit.ts` | Import `PREAMBLE_CODE` / `DAFNY_PREAMBLE_KEYS` from `dafny-preambles.ts`. Extend `emitDafnyFile` to accept resolved overrides (`Record<string, { include?: string; inline?: string }>`), apply `"extern:<qualified>"` overrides during `ExternDecl` emission, and export `activePreambleKeys()` for both built-in and active overridden extern keys from the last call. Keep `emitDafnyFile(file, tsFileName, options)` backward compatible for programmatic callers. |
| `tools/src/config.ts` | Add `"dafny-preambles"` (`type: "dafny-preambles"`, `default: {}`, `fileOverride: false`) to `OPTION_SPECS`. Validate built-in keys against `DAFNY_PREAMBLE_KEYS` and `extern:<name>` keys as dot-separated identifier paths, validate `include` / `inline` fields, and export `resolveDafnyPreambles(configFile, artifactDir, options)` producing both artifact-relative include strings for emission and absolute file paths for verification/logging. |
| `tools/src/lsc.ts` | In the Dafny branch of `runFile`, resolve `dafny-preambles` against `configFile` and `artifactDir`, verify active `include` files (and transitive includes via `readDafnyPreambleIncludes`) exist before writing artifacts, pass resolved overrides to `emitDafnyFile`, and thread the active included absolute paths to `RunLog` and `dafnyVerify` / `dafnyRegen`. In `lsc info --typed`, emit `emittedNames` without disk I/O by default; with `--axioms`, resolve `dafny-preambles` and read active `include` files to populate `dafny.axioms`, `dafny.unprobedAxioms`, `dafny.genPath`, `dafny.genHash`, `dafny.dfyPath`, and `dafny.verifyFlags` (degrading gracefully into `dafny.error` if an active or transitive `include` is missing). |
| `tools/src/dafny-commands.ts` | Read active preamble includes transitively via `parseDafnyIncludes` / `readDafnyPreambleIncludes` (failing on missing targets), scan their text for `Std.` (without running `proofAdditionViolations`), and pass `--verify-included-files` to `dafny verify` in `dafnyVerify` and `dafnyRegen` when non-empty. |
| `tools/src/run-log.ts` | Include active preamble include files in `RunLog`'s `dfyHash` alongside `proofFiles`. Without this, fixing a verification failure by editing an included preamble `.dfy` file would leave `tsHash` and `dfyHash` unchanged, causing `lsc runs` to misclassify the fix as `"flaky"` instead of `"proof"`. |
| `tools/src/lean-emit.ts` | Unchanged (Dafny-only option, like `proof-dir` and `proof-files`). |

## 5. Showcase case study: reviving PR #101

Revive Aaron Elligsen's verified `Split` from [#101](https://github.com/midspiral/LemmaScript/pull/101) as the standalone case study repository [string-split-example-lemmascript](https://github.com/midspiral/string-split-example-lemmascript) demonstrating both motivations at once — stronger postconditions and zero axioms:

```text
string-split-example-lemmascript/
  lemmascript.json          # { "dafny-preambles": { "StringSplit": { "include": "dafny/string-split.dfy" } } }
  dafny/
    split.dfy               # Verified, axiom-free `module Split` from PR #101 (`export provides Split, Join, Contains, AllPartsNotPostfixOrEnd`)
    string-split.dfy        # `include "split.dfy"` + axiom-free `function StringSplit(s: string, d: string): seq<string>` delegating to `Split.Split(s, d)`
  src/
    codec.ts                # Small delimiter-separated record / key-value codec using `s.split(d)` and `parts.join(d)`
    codec.dfy               # Verified with 0 axioms: round-trip `decode`/`encode` + delimiter-free tokens
    codec.dfy.gen
```

Why this is a sharp demonstration:

1. **Impossible under the default preamble:** The default `StringSplit` axiom only states `1 <= |res| <= |s| + 1` and `|res[k]| <= |s|`; it cannot prove round-trip `s.split(d).join(d) === s` or that no returned segment contains `d`.
2. **Zero axioms:** Unlike PR #101's original `dafny-emit.ts` patch (which copied the postconditions onto `function {:axiom} StringSplit`), `string-split.dfy` gives `StringSplit` a real body calling `Split.Split(s, d)`. `dafny audit` reports zero trusted axioms across `codec.dfy`, `string-split.dfy`, and `split.dfy`.
3. **Solver isolation:** `module Split`'s `export provides` hides the ~450 lines of internal proof lemmas from `codec.dfy`'s Z3 context, while `--verify-included-files` ensures `split.dfy` itself is verified.
4. **Tests transitive includes:** `codec.dfy` → `string-split.dfy` → `split.dfy` exercises the two-file adapter pattern directly.

## 6. Validation and docs

### Tests (`tools/tests/` and `tools/test-fixtures.sh`)

- **Config validation:** unknown bare preamble key, malformed `extern:` key, empty `{}` entry, unknown field on entry, absolute `include` path, non-`.dfy` `include` path, non-string / empty `inline`, and `//@ option dafny-preambles ...` rejected as config-only.
- **Emission:**
  - `include`-only override replaces default preamble (or `{:axiom}` extern) and emits `include` at top of `.dfy.gen`.
  - Multiple overridden preambles / externs sharing one `include` path emit a single deduplicated `include` line.
  - `inline`-only override (`string` and `string[]`) replaces default preamble in `PREAMBLE_CODE` order or extern in its declaration slot.
  - Combined `include` + `inline` emits both in their respective sections.
  - Unneeded overridden preambles / externs emit neither `include` nor `inline`.
  - `proof-dir` + nested source path computes the right relative `include` path.
- **Verification & run log:**
  - End-to-end `lsc check` with a verified `include` override (built-in or `extern:<name>`) succeeds.
  - A failing lemma in a direct or transitive `include`d override file causes `lsc check` to fail (`--verify-included-files`).
  - An override containing `{:axiom}` is permitted by `lsc check` and surfaced in `lsc info --typed --axioms`'s `unprobedAxioms`.
  - `RunLog` changes `dfyHash` when an active included preamble file changes.

### Docs

- **SPEC.md §7.6:** add `dafny-preambles` row to the `lemmascript.json` table and brief usage note.
- **SPEC_DAFNY.md §4:** add a short "Overriding preambles" subsection explaining `dafny-preambles`, `include` deduplication, and `dafny audit`.
- **TOOLS.md:** update config/emitter flow notes.
- **DESIGN_CONFIG.md:** add a cross-reference to `DESIGN_PREAMBLES.md`.
- **CASE_STUDIES.md:** add the [string-split-example-lemmascript](https://github.com/midspiral/string-split-example-lemmascript) entry.

## Non-goals and follow-ups

- **Axiom visibility / gating in `lsc check` (#451's reporting ask):** handled separately; users can already inspect axioms with `dafny audit`.
- **Lean preamble overrides:** Lean uses its own runtime library, not Dafny's `PREAMBLE_CODE`.
- **File-level `//@ option` overrides** for `dafny-preambles`.
- **Special-casing coupled `needPreamble` calls** (e.g., `StringIsAscii` alongside `StringToUpper`).
- **Cross-root config compatibility** when a file imports from a source under a different `lemmascript.json` with different preamble overrides.
