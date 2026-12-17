/**
 * Dafny backend commands: gen, check, regen.
 */

import { existsSync, readFileSync, writeFileSync, unlinkSync } from "fs";
import { execFileSync } from "child_process";
import path from "path";
import { DEFAULT_OPTIONS, parseOptionValue, type LscOptions } from "./config.js";
import type { RunLog } from "./run-log.js";
import { proofAdditionViolations } from "./dafny-proof-additions.js";

export interface GenResult {
  generated: string[];
  created: string[];
}

function writeGen(genPath: string, text: string, quiet = false) {
  writeFileSync(genPath, text);
  if (!quiet) console.log(`Generated: ${genPath}`);
}

export function dafnyGen(genPath: string, dfyPath: string, text: string, basePath?: string, quiet = false): GenResult {
  // Preserve the previous generation as the three-way merge base when overwriting
  // a changed .dfy.gen beside an existing .dfy, so a later `lsc regen` still
  // merges from the generation the proof derives from.
  if (basePath && existsSync(dfyPath) && existsSync(genPath) && !existsSync(basePath)) {
    const oldGen = readFileSync(genPath, "utf-8");
    if (oldGen !== text) writeFileSync(basePath, oldGen);
  }
  writeGen(genPath, text, quiet);
  const created: string[] = [];
  if (!existsSync(dfyPath)) {
    writeFileSync(dfyPath, text);
    created.push(dfyPath);
    if (!quiet) console.log(`Created: ${dfyPath}`);
  }
  return { generated: [genPath], created };
}

export function dafnyCheckDiff(genPath: string, dfyPath: string, log?: RunLog, basePath?: string): boolean {
  const ok = additionsOnly(genPath, dfyPath);
  if (!ok) {
    log?.finish({ stage: "diff", exit: 1, dfyPath });
    return false;
  }
  if (basePath && existsSync(basePath)) unlinkSync(basePath);
  return true;
}

function additionsOnly(genPath: string, dfyPath: string): boolean {
  for (const filePath of [genPath, dfyPath]) {
    if (!existsSync(filePath)) {
      console.error(`ERROR: cannot verify additions-only diff; file does not exist: ${filePath}`);
      return false;
    }
  }

  // Proof additions must retain the model chosen by the generated companion.
  try {
    const generated = readStringSemantics(readFileSync(genPath, "utf-8"));
    const proof = readStringSemantics(readFileSync(dfyPath, "utf-8"));
    if (proof !== generated) {
      throw new Error(`proof string-semantics=${proof} differs from generated string-semantics=${generated}`);
    }
  } catch (error) {
    console.error(`ERROR: ${path.basename(dfyPath)}: ${error instanceof Error ? error.message : String(error)}`);
    return false;
  }

  let diff = "";
  try {
    diff = execFileSync(
      "git",
      ["diff", "--no-index", "--minimal", "--no-color", "--no-ext-diff", "--no-textconv", "--text", "--", genPath, dfyPath],
      { encoding: "utf-8", stdio: ["ignore", "pipe", "pipe"], maxBuffer: Infinity },
    );
  } catch (e: any) {
    // `git diff --no-index` exits 1 for a valid, non-empty comparison. Every
    // other exit shape means the comparison did not complete, even when git
    // happened to return partial stdout.
    const status = e?.status;
    const stdout = typeof e?.stdout === "string" ? e.stdout : "";
    if (status !== 1 || e?.signal != null || e?.code != null || !stdout.startsWith("diff --git ")) {
      const detail = typeof e?.stderr === "string" ? e.stderr.trim() : "";
      console.error(
        `ERROR: could not run \`git diff\` to verify ${path.basename(dfyPath)} is additions-only` +
        `${status === undefined ? " (is git installed?)" : ` (git exited ${status})`}` +
        `${detail ? `: ${detail}` : ""}`,
      );
      return false;
    }
    diff = stdout;
  }
  // Only file headers are metadata. Inside a hunk, even a line beginning
  // with "---" is a deletion (for example, text inside a multiline string).
  const deletions: string[] = [];
  let inHunk = false;
  for (const line of diff.split("\n")) {
    if (line.startsWith("diff --git ")) inHunk = false;
    else if (line.startsWith("@@ ")) inHunk = true;
    else if (inHunk && line.startsWith("-")) deletions.push(line);
  }
  if (deletions.length > 0) {
    console.error(`WARNING: ${path.basename(dfyPath)} has modifications to generated lines (not additions-only):`);
    for (const d of deletions.slice(0, 5)) console.error("  " + d);
    return false;
  }
  // Added lines must not bypass the verifier, weaken generated contracts, or change verifier options.
  const violations = proofAdditionViolations(
    readFileSync(genPath, "utf-8"), readFileSync(dfyPath, "utf-8"), path.basename(dfyPath));
  if (violations.length > 0) {
    console.error(`ERROR: ${path.basename(dfyPath)} has disallowed proof additions:`);
    for (const v of violations) console.error("  " + v);
    return false;
  }
  return true;
}

/** Read the saved model, rejecting ambiguous headers before verification. */
function readStringSemantics(content: string): LscOptions["string-semantics"] {
  const headers = [...content.matchAll(/^\/\/ lsc options:(.*)$/gm)];
  if (headers.length > 1) throw new Error("generated header: duplicate lsc options header (string-semantics must be unambiguous)");
  let model = DEFAULT_OPTIONS["string-semantics"];
  let seen = false;
  for (const token of (headers[0]?.[1] ?? "").trim().split(/\s+/).filter(Boolean)) {
    const eq = token.indexOf("=");
    const key = eq < 0 ? token : token.slice(0, eq);
    if (key !== "string-semantics") continue;
    if (seen) throw new Error("generated header: duplicate string-semantics option");
    seen = true;
    model = parseOptionValue(key, eq < 0 ? "" : token.slice(eq + 1), "generated header");
  }
  return model;
}

/**
 * Build verifier arguments from the generated file's `// lsc options:` header.
 * Reading the saved string model instead of the current project config keeps
 * verification consistent with generation, even if the config later changes.
 * Always pass `--unicode-char` explicitly. UTF-16 mode also needs
 * `--allow-deprecation` because Dafny 4.11 deprecates `--unicode-char:false`.
 * Other warning categories remain fatal.
 */
export function dafnyVerifyArgs(
  content: string,
  timeLimit?: number,
  extraFlags?: string,
  verifyIncludedFiles = false,
): { args: string[]; error?: string } {
  let stringSemantics: LscOptions["string-semantics"];
  try {
    stringSemantics = readStringSemantics(content);
  } catch (error) {
    return { args: [], error: `ERROR: ${error instanceof Error ? error.message : String(error)}` };
  }
  const utf16 = stringSemantics === "javascript-utf16";
  const usesStandardLibrary = content.includes("Std.");
  if (utf16 && usesStandardLibrary) {
    return { args: [], error:
      "ERROR: this proof combines \"string-semantics\": \"javascript-utf16\" with Dafny's standard library. " +
      "Dafny 4.11 cannot load its Unicode-scalar standard library under --unicode-char:false. " +
      "Set \"dafny-library\": \"local\" in lemmascript.json or add //@ option dafny-library local, " +
      "then run lsc regen to regenerate collection helpers. " +
      "This does not rewrite handwritten Std.* imports or calls; replace those with local proofs or helpers separately." };
  }
  const args: string[] = ["verify"];
  if (usesStandardLibrary) args.push("--standard-libraries");
  if (timeLimit) args.push("--verification-time-limit", String(timeLimit));
  if (extraFlags) {
    for (const tok of extraFlags.split(/\s+/)) if (tok) args.push(tok);
  }
  if (verifyIncludedFiles && !args.includes("--verify-included-files")) {
    args.push("--verify-included-files");
  }
  args.push(utf16 ? "--unicode-char:false" : "--unicode-char:true");
  if (utf16) args.push("--allow-deprecation");
  return { args };
}

type ProofFiles = readonly { file: string; text: string }[];

/**
 * Token-aware extraction of top-level Dafny `include` paths, skipping line and
 * nested block comments, newlines between `include` and the filename, verbatim
 * `@"..."` strings, and `{ ... }` bodies.
 */
export function parseDafnyIncludes(text: string): string[] {
  const includes: string[] = [];
  let i = text.startsWith("\uFEFF") ? 1 : 0;
  let braceDepth = 0;

  const isWord = (ch: string | undefined) => ch !== undefined && /[A-Za-z0-9_'?]/.test(ch);

  const skipTrivia = () => {
    while (i < text.length) {
      const ch = text[i];
      const next = text[i + 1];
      if (/\s/.test(ch)) { i++; continue; }
      if (ch === "/" && next === "/") {
        const nl = text.indexOf("\n", i + 2);
        i = nl < 0 ? text.length : nl + 1;
        continue;
      }
      if (ch === "/" && next === "*") {
        let depth = 0;
        while (i < text.length) {
          if (text[i] === "/" && text[i + 1] === "*") { depth++; i += 2; }
          else if (text[i] === "*" && text[i + 1] === "/") { depth--; i += 2; if (depth === 0) break; }
          else i++;
        }
        continue;
      }
      break;
    }
  };

  const readVerbatimString = (): string => {
    i += 2; // @"
    let out = "";
    while (i < text.length) {
      if (text[i] === "\"" && text[i + 1] === "\"") { out += "\""; i += 2; }
      else if (text[i] === "\"") { i++; break; }
      else { out += text[i++]; }
    }
    return out;
  };

  const readQuotedString = (): string => {
    i += 1; // "
    let out = "";
    while (i < text.length && text[i] !== "\"" && text[i] !== "\n") {
      if (text[i] === "\\" && i + 1 < text.length) {
        const esc = text[i + 1];
        out += esc === "n" ? "\n" : esc === "r" ? "\r" : esc === "t" ? "\t" : esc;
        i += 2;
      } else {
        out += text[i++];
      }
    }
    if (i < text.length && text[i] === "\"") i++;
    return out;
  };

  while (i < text.length) {
    skipTrivia();
    if (i >= text.length) break;
    const ch = text[i];
    const next = text[i + 1];

    if (ch === "{") { braceDepth++; i++; continue; }
    if (ch === "}") { braceDepth = Math.max(0, braceDepth - 1); i++; continue; }
    if (ch === "@" && next === "\"") { readVerbatimString(); continue; }
    if (ch === "\"") { readQuotedString(); continue; }
    if (ch === "'") {
      const m = /^'(?:\\u\{[0-9A-Fa-f_]+\}|\\U\{[0-9A-Fa-f_]+\}|\\u[0-9A-Fa-f]{4}|\\.|[^'\\\n])'/u.exec(text.slice(i));
      if (m) { i += m[0].length; continue; }
    }
    if (isWord(ch)) {
      const start = i;
      while (i < text.length && isWord(text[i])) i++;
      const word = text.slice(start, i);
      if (braceDepth === 0 && word === "include") {
        skipTrivia();
        if (text[i] === "@" && text[i + 1] === "\"") includes.push(readVerbatimString());
        else if (text[i] === "\"") includes.push(readQuotedString());
      }
      continue;
    }
    i++;
  }

  return includes;
}

/**
 * Read active `dafny-preambles` include files and any local files they
 * transitively `include`, without running `proofAdditionViolations` (axioms
 * are permitted in explicit preamble overrides). Throws if any transitively
 * included file does not exist.
 */
export function readDafnyPreambleIncludes(files: readonly string[]): ProofFiles {
  const seen = new Set<string>();
  const out: { file: string; text: string }[] = [];
  const queue = files.map(f => path.resolve(f));
  while (queue.length > 0) {
    const file = queue.shift()!;
    if (seen.has(file)) continue;
    seen.add(file);
    const text = readFileSync(file, "utf8");
    out.push({ file, text });
    const dir = path.dirname(file);
    for (const target of parseDafnyIncludes(text)) {
      const next = path.resolve(dir, target);
      if (!seen.has(next)) {
        if (!existsSync(next)) {
          throw new Error(`${file}: included Dafny file not found: ${target} (resolved to ${next})`);
        }
        queue.push(next);
      }
    }
  }
  return out;
}

export function readDafnyProofFiles(files: string[], dfyPath: string, log?: RunLog): ProofFiles {
  try {
    return files.map(file => {
      const text = readFileSync(file, "utf8");
      const violations = proofAdditionViolations("", text, file);
      if (violations.length) throw new Error(violations.join("\n"));
      return { file, text };
    });
  } catch (error) {
    log?.finish({ stage: "diff", exit: 1, dfyPath });
    throw error;
  }
}

export type DafnyVerifierBackend = "dafny" | "bayleaf";

export function resolveDafnyVerifierBinary(backend: DafnyVerifierBackend = "dafny"): string {
  if (backend === "bayleaf") {
    const override = process.env.LSC_BAYLEAF_BINARY?.trim();
    return override && override.length > 0 ? override : "bayleaf";
  }
  return "dafny";
}

export function dafnyVerify(
  dfyPath: string,
  dir: string,
  timeLimit?: number,
  extraFlags?: string,
  log?: RunLog,
  proofs: ProofFiles = [],
  preambleIncludes: ProofFiles = [],
  verifierBackend: DafnyVerifierBackend = "dafny",
): boolean {
  const verifier = resolveDafnyVerifierBinary(verifierBackend);
  console.log(`Running ${verifierBackend} verify...`);
  try {
    const content = [
      readFileSync(dfyPath, "utf8"),
      ...proofs.map(p => p.text),
      ...preambleIncludes.map(p => p.text),
    ].join("\n");
    const { args, error } = dafnyVerifyArgs(content, timeLimit, extraFlags, preambleIncludes.length > 0);
    if (error) {
      console.error(error);
      log?.finish({ stage: "resolve", exit: 1, dfyPath });
      return false;
    }
    if (log) args.push(...log.dafnyArgs());
    args.push(dfyPath, ...proofs.map(p => p.file));
    execFileSync(verifier, args, { cwd: dir, stdio: "inherit" });
    log?.finish({ stage: "ok", exit: 0, dfyPath, results: log.readResults() });
    return true;
  } catch (e: any) {
    if (e?.code === "ENOENT") {
      if (verifierBackend === "bayleaf") {
        console.error(`ERROR: \`${verifier}\` not found on PATH — verification never ran. Install bayleaf or set LSC_BAYLEAF_BINARY.`);
      } else {
        console.error("ERROR: `dafny` not found on PATH — verification never ran. Install Dafny 4.x: https://dafny.org/");
      }
      log?.discard();
      return false;
    }
    // Dafny writes no results when it stops at parsing or resolution.
    const results = log?.readResults() ?? null;
    log?.finish({ stage: results ? "verify" : "resolve", exit: 1, dfyPath, results });
    return false;
  }
}

export function dafnyRegen(
  genPath: string,
  dfyPath: string,
  basePath: string,
  text: string,
  dir: string,
  timeLimit?: number,
  extraFlags?: string,
  noVerify = false,
  log?: RunLog,
  proofs: ProofFiles = [],
  preambleIncludes: ProofFiles = [],
  verifierBackend: DafnyVerifierBackend = "dafny",
) {
  // 1. Read old gen before overwriting (needed for base seeding)
  const oldGen = existsSync(genPath) ? readFileSync(genPath, "utf-8") : "";

  // 2. Always write new gen so user can inspect latest output
  writeGen(genPath, text);

  // 3. No .dfy yet — create dfy, verify, done
  if (!existsSync(dfyPath)) {
    writeFileSync(dfyPath, text);
    console.log(`Created: ${path.basename(dfyPath)}`);
    if (!noVerify && !dafnyVerify(dfyPath, dir, timeLimit, extraFlags, log, proofs, preambleIncludes, verifierBackend)) {
      console.error(`FAILED: ${path.basename(dfyPath)} verification failed on first run.`);
      process.exit(1);
    }
    log?.finish({ stage: "ok", exit: 0, dfyPath });
    return;
  }

  // 4. Determine anchor: base file if it exists (dirty state), otherwise old gen
  const anchor = existsSync(basePath) ? readFileSync(basePath, "utf-8") : oldGen;

  // 5. If gen changed, three-way merge
  if (text !== anchor) {
    if (!existsSync(basePath)) writeFileSync(basePath, anchor);
    const mergedPath = dfyPath + ".merged";
    console.log("Gen changed. Three-way merging...");
    // -p prints the merge instead of writing it, so the proof file changes
    // only after a clean merge.
    const merge = (flags: string[]) => execFileSync(
      "git", ["merge-file", "-p", ...flags, "--", dfyPath, basePath, genPath],
      { encoding: "utf-8", stdio: ["ignore", "pipe", "pipe"], maxBuffer: Infinity },
    );
    let merged: string;
    try {
      try {
        // Match the additions-only check: the default diff can misalign
        // unchanged generated lines after a large inserted proof block.
        merged = merge(["--diff-algorithm=minimal"]);
      } catch (e: any) {
        // The other arguments are fixed, so a usage error (129) means this
        // Git predates the option (2.44).
        if (e?.status !== 129) throw e;
        console.warn("WARNING: this Git does not support git merge-file --diff-algorithm; retrying with the default algorithm. " +
          "Upgrade to Git 2.44 or later to avoid false conflicts after large proof additions.");
        merged = merge([]);
      }
    } catch (e: any) {
      // Git returns a conflict count capped at 127. Usage errors, fatal
      // errors and interrupted/failed processes are not merge conflicts.
      if (e?.status >= 1 && e.status <= 127) {
        writeFileSync(mergedPath, e.stdout);
        console.error(`CONFLICT: ${path.basename(dfyPath)} — merge had conflicts, dfy restored. See ${path.basename(mergedPath)}`);
        log?.finish({ stage: "conflict", exit: 1, dfyPath });
      } else {
        const reason = e?.code === "ENOENT" ? " (git not found on PATH)"
          : e?.code != null ? ` (${e.code})`
          : e?.signal != null ? ` (signal ${e.signal})`
          : typeof e?.status === "number" ? ` (git exited ${e.status})` : "";
        const detail = typeof e?.stderr === "string" ? e.stderr.trim() : "";
        console.error(`ERROR: could not run \`git merge-file\` for ${path.basename(dfyPath)}${reason}; dfy restored` +
          `${detail ? `: ${detail}` : "."}`);
        log?.discard();
      }
      process.exit(1);
    }
    writeFileSync(dfyPath, merged);
    console.log(`Merged: ${path.basename(dfyPath)}`);
  }

  // 6. Check gen invariant (unconditional)
  if (!dafnyCheckDiff(genPath, dfyPath, log)) {
    console.error(`FAILED: ${path.basename(dfyPath)} has modifications to generated lines.`);
    process.exit(1);
  }

  // 7. Verify (skipped under --no-verify: caller verifies separately)
  if (!noVerify && !dafnyVerify(dfyPath, dir, timeLimit, extraFlags, log, proofs, preambleIncludes, verifierBackend)) {
    // The clean merge already incorporated this generation into the proof
    // file. Keep that generation as the next merge anchor even though the
    // verifier rejected the current proof state; otherwise the next regen
    // compares against the pre-merge generation and can duplicate declarations.
    writeFileSync(basePath, text);
    console.error(`FAILED: ${path.basename(dfyPath)} verification failed.`);
    process.exit(1);
  }

  // 8. Success — delete base (gen is now the anchor). After a verified run
  // dafnyVerify has already recorded the outcome; this records --no-verify.
  if (existsSync(basePath)) unlinkSync(basePath);
  log?.finish({ stage: "ok", exit: 0, dfyPath });
}
