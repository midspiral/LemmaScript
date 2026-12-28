#!/usr/bin/env node
/**
 * lsc — LemmaScript compiler CLI
 *
 * Pipeline: extract → resolve → narrow → transform → peephole → emit
 */

import type { SourceFile } from "ts-morph";
import { createHash } from "crypto";
import { existsSync, mkdirSync, readFileSync } from "fs";
import { execFileSync } from "child_process";
import { createRequire } from "module";
import path from "path";
import { extractModule } from "./extract.js";
import { resolveModule } from "./resolve.js";
import { assertNoLiveAliasMutations } from "./alias-check-pass.js";
import { narrowModule } from "./narrow.js";
import { autoHavocModule } from "./autohavoc.js";
import { transformModuleLean, transformModuleDafny } from "./transform.js";
import { peepholeModule } from "./peephole.js";
import { emitLeanFile, resetLeanModule } from "./lean-emit.js";
import {
  activePreambleKeys,
  emitDafnyFile,
  emittedAxioms,
  emittedNameMap,
  emittedUnprobedAxioms,
} from "./dafny-emit.js";
import { findAxiomTokens } from "./dafny-axioms.js";
import {
  dafnyGen,
  dafnyCheckDiff,
  dafnyVerify,
  dafnyVerifyArgs,
  dafnyRegen,
  readDafnyPreambleIncludes,
  readDafnyProofFiles,
} from "./dafny-commands.js";
import { leanGen, leanCheck } from "./lean-commands.js";
import { buildTypedInfo, runInfo, type TypedInfoDafny } from "./info-command.js";
import { RunLog, resolveLogDir, runLogEnabled, safely } from "./run-log.js";
import { runRuns } from "./runs-command.js";
import { runGuard } from "./guard-command.js";
import { SourceProjects } from "./source-projects.js";
import {
  loadConfigOptions,
  parseFileOptions,
  resolveDafnyArtifactDir,
  resolveDafnyPreambles,
  resolveDafnyProofFiles,
  resolveOptions,
  type LscOptions,
} from "./config.js";

/** Version of the lemmascript package — the root package.json sits two levels
 *  above this module from both tools/src/ (tsx) and tools/dist/ (installed). */
function lscVersion(): string {
  const pkg = JSON.parse(readFileSync(new URL("../../package.json", import.meta.url), "utf8"));
  return pkg.version as string;
}

function printUsage(write: (line: string) => void): void {
  write("Usage: lsc <gen|gen-check|check|regen|extract|info> [--backend=dafny|lean] [--config=path] <file.ts>");
  write("       lsc <extract|gen> --jsonl [--backend=dafny|lean] [--config=path] <file1.ts> [file2.ts…]");
  write("       lsc gen [--backend=dafny|lean] [--config=path] <file1.ts> <file2.ts…>");
  write("       lsc config [--config=path] [<file.ts>]");
  write("       lsc info --typed [--bodies] [--axioms] [--jsonl] <file.ts> [file2.ts…]");
  write("       lsc <gen|gen-check|check> [--backend=…] [--slow]   (no file: batch over LemmaScript-files.txt)");
  write("       lsc claimcheck [<file.ts>] [flags…]   (forwards to lemmascript-claimcheck)");
  write("       lsc guard <file.ts>   (forwards to lemmascript-guard; Node.js >=22)");
  write("       lsc runs [--json] [--config=path]   (what verification caught, from .lemmascript/runs.jsonl)");
  write("       lsc version");
  write("       lsc --help | -h");
  write("");
  write("Default backend: dafny (gen-check and regen are Dafny-only). Flags take the form --flag=value (e.g. --backend=lean).");
}

async function main(): Promise<void> {
  const args = process.argv.slice(2);

  // `lsc version` — print the package version. Machine consumers (satellites
  // like lemmascript-claimcheck/-crosscheck) use this for their version
  // handshake; keep the output to the bare semver string.
  if (args[0] === "version") {
    console.log(lscVersion());
    return;
  }

  // `lsc claimcheck <file.ts> …` forwards verbatim to the lemmascript-claimcheck
  // CLI (a dependency; its cli reads the rewritten process.argv). With no
  // leading <file.ts>, batch: one satellite run per LemmaScript-files.txt entry,
  // flags passed through unchanged — the loop is owned here, the satellite
  // stays single-file.
  if (args[0] === "claimcheck") {
    const rest = args.slice(1);
    const missing = () => {
      console.error("`lsc claimcheck` needs lemmascript-claimcheck >= 0.2.0; reinstall with: npm i -g lemmascript");
      process.exit(1);
    };
    if (rest[0] && !rest[0].startsWith("-")) {
      process.argv = [process.argv[0], "lemmascript-claimcheck", ...rest];
      import("lemmascript-claimcheck/cli").catch((err: unknown) => {
        const code = (err as { code?: string })?.code;
        if (code === "ERR_MODULE_NOT_FOUND" || code === "ERR_PACKAGE_PATH_NOT_EXPORTED") missing();
        console.error(err instanceof Error ? err.message : String(err));
        process.exit(1);
      });
      return;
    }
    let cli: string;
    try {
      cli = createRequire(import.meta.url).resolve("lemmascript-claimcheck/cli");
    } catch {
      missing();
      return;
    }
    for (const e of readEntries()) {
      try {
        execFileSync(process.execPath, [cli, e.file, ...rest], { stdio: "inherit" });
      } catch {
        process.exit(1);
      }
    }
    return;
  }

  // Guard owns its arguments and is backend-neutral, like extraction.
  if (args[0] === "guard") {
    runGuard(args.slice(1));
    return;
  }

  // `lsc runs` reads the run log and takes its own flags (`--json`, `--config=`),
  // so it is dispatched before the file commands' flag parsing.
  if (args[0] === "runs") {
    runRuns(args.slice(1));
    return;
  }

  if (args.includes("--help") || args.includes("-h")) {
    printUsage(console.log);
    return;
  }

  const backendIdx = args.findIndex(a => a.startsWith("--backend="));
  let backend: "lean" | "dafny" = "dafny";
  if (backendIdx >= 0) {
    const val = args[backendIdx].split("=")[1];
    if (val !== "lean" && val !== "dafny") {
      console.error(`Unknown backend: ${val}. Use --backend=lean or --backend=dafny`);
      process.exit(1);
    }
    backend = val;
    args.splice(backendIdx, 1);
  }

  const configIdx = args.findIndex(a => a.startsWith("--config="));
  let configPath: string | undefined;
  if (configIdx >= 0) {
    configPath = args[configIdx].slice("--config=".length);
    if (!configPath) {
      console.error("Invalid --config: expected a path after '='");
      process.exit(1);
    }
    args.splice(configIdx, 1);
  }

  // `--verification-time-limit` is Dafny's name for the flag, which its timeout message suggests.
  const timeLimitIdx = args.findIndex(a => a.startsWith("--time-limit=") || a.startsWith("--verification-time-limit="));
  let timeLimit: number | undefined;
  if (timeLimitIdx >= 0) {
    const [flag, val] = args[timeLimitIdx].split("=");
    if (!/^[1-9]\d*$/.test(val)) {
      console.error(`Invalid ${flag}: ${val} (expected seconds as a positive integer)`);
      process.exit(1);
    }
    timeLimit = parseInt(val);
    args.splice(timeLimitIdx, 1);
  }

  const extraFlagsIdx = args.findIndex(a => a.startsWith("--extra-flags="));
  let extraFlags: string | undefined;
  if (extraFlagsIdx >= 0) {
    extraFlags = args[extraFlagsIdx].split("=").slice(1).join("=");
    args.splice(extraFlagsIdx, 1);
  }

  // --slow (batch mode only): verify entries with long manifest timeouts
  // instead of degrading them to gen-check.
  let slow = false;
  const slowIdx = args.indexOf("--slow");
  if (slowIdx >= 0) {
    slow = true;
    args.splice(slowIdx, 1);
  }

  // --no-verify (regen only): do regen + three-way merge + additions-only check
  // but skip `dafny verify`. CI's `tools` job passes this to regen-dafny.sh so
  // regen only enforces the drift + additions-only invariants; the separate
  // `lsc check` pass over the same files does the one and only verification.
  let noVerify = false;
  const noVerifyIdx = args.indexOf("--no-verify");
  if (noVerifyIdx >= 0) {
    noVerify = true;
    args.splice(noVerifyIdx, 1);
  }

  // --typed (info only): print the machine-readable Typed IR contract to
  // stdout instead of writing the human-oriented foo.ts.json.
  // --bodies (info --typed only): include resolved TStmt[] function bodies
  // for satellites that analyze or lower pure bodies (e.g. lemmascript-quint).
  // --axioms (info --typed only): resolve dafny-preambles includes and emit
  // Dafny axiom/verification metadata (axioms, unprobedAxioms, genPath,
  // genHash, dfyPath, verifyFlags) for satellites such as lemmascript-axiomcheck.
  let typedInfo = false;
  const typedIdx = args.indexOf("--typed");
  if (typedIdx >= 0) {
    typedInfo = true;
    args.splice(typedIdx, 1);
  }
  let includeBodies = false;
  const bodiesIdx = args.indexOf("--bodies");
  if (bodiesIdx >= 0) {
    includeBodies = true;
    args.splice(bodiesIdx, 1);
  }
  let includeAxioms = false;
  const axiomsIdx = args.indexOf("--axioms");
  if (axiomsIdx >= 0) {
    includeAxioms = true;
    args.splice(axiomsIdx, 1);
  }
  // --jsonl (extract, info --typed, gen): process one or more files sharing one
  // SourceProjects, emitting one JSON object per file on stdout with per-file
  // status and errors and no early stop.
  let jsonl = false;
  const jsonlIdx = args.indexOf("--jsonl");
  if (jsonlIdx >= 0) {
    jsonl = true;
    args.splice(jsonlIdx, 1);
  }

  // Anything flag-shaped left over is a typo or a space-separated form
  // (`--backend lean`): reject it rather than let it become a positional arg
  // or be silently ignored (which would e.g. verify with the wrong backend).
  const stray = args.find(a => a.startsWith("-"));
  if (stray) {
    console.error(`Unknown flag: ${stray} (flags take the form --flag=value, e.g. --backend=dafny)`);
    process.exit(1);
  }

  const [cmd, ...files] = args;
  if (!cmd) {
    printUsage(console.error);
    process.exit(1);
  }
  // Validate before loading a file or entering batch mode: a backend mismatch
  // must not turn an unknown command into a successful skipped run.
  if (!["gen", "gen-check", "check", "regen", "extract", "info", "config"].includes(cmd)) {
    console.error(`Unknown command: ${cmd}`);
    process.exit(1);
  }
  if (typedInfo && cmd !== "info") {
    console.error(`--typed is only valid with the info command (got: ${cmd})`);
    process.exit(1);
  }
  if (includeBodies && !(cmd === "info" && typedInfo)) {
    console.error(`--bodies is only valid with \`lsc info --typed\` (got: ${cmd})`);
    process.exit(1);
  }
  if (includeAxioms && !(cmd === "info" && typedInfo)) {
    console.error(`--axioms is only valid with \`lsc info --typed\` (got: ${cmd})`);
    process.exit(1);
  }
  const supportsMultiFile = cmd === "extract" || (cmd === "info" && typedInfo) || cmd === "gen";
  if (jsonl && !supportsMultiFile) {
    console.error(`--jsonl is only valid with extract, info --typed, or gen (got: ${cmd})`);
    process.exit(1);
  }
  if (cmd === "config") {
    if (files.length > 1) {
      console.error(`Too many file arguments for config (got ${files.length}; expected at most 1)`);
      process.exit(1);
    }
    runConfig(files[0], configPath);
    return;
  }
  if (files.length === 0) {
    if (jsonl) {
      console.error("--jsonl requires one or more file arguments");
      process.exit(1);
    }
    runBatch(cmd, backend, slow, timeLimit, extraFlags, configPath);
    return;
  }
  if (files.length > 1) {
    if ((cmd === "extract" || (cmd === "info" && typedInfo)) && !jsonl) {
      const label = cmd === "info" ? "info --typed" : cmd;
      console.error(`Multiple files with \`${label}\` require --jsonl`);
      process.exit(1);
    }
    if (!supportsMultiFile) {
      console.error(`Too many file arguments for \`${cmd}\` (got ${files.length}; expected at most 1)`);
      process.exit(1);
    }
  }
  if (jsonl) {
    await runMultiFileJsonl(
      cmd as "extract" | "info" | "gen",
      files,
      backend,
      configPath,
      includeBodies,
      includeAxioms,
    );
    return;
  }
  if (files.length > 1) {
    runMultiFileGen(files, backend, configPath);
    return;
  }
  runFile(cmd, files[0], backend, timeLimit, extraFlags, noVerify, typedInfo, configPath, undefined, includeBodies, includeAxioms);
}

// LemmaScript-files.txt, parsed: `filepath [timeout_in_seconds] [extra dafny
// flags…]` per line; no timeout = Dafny default. Exits if the file is absent.
function readEntries(): { file: string; timeout?: number; flags?: string }[] {
  if (!existsSync("LemmaScript-files.txt")) {
    console.error("No file given and no LemmaScript-files.txt found.");
    process.exit(1);
  }
  return readFileSync("LemmaScript-files.txt", "utf8")
    .split("\n").map(s => s.trim()).filter(Boolean)
    .map(entry => {
      const [file, second, ...rest] = entry.split(/\s+/);
      const timeout = second && /^[1-9]\d*$/.test(second) ? parseInt(second) : undefined;
      const flags = (timeout === undefined ? [second, ...rest] : rest).filter(Boolean).join(" ") || undefined;
      return { file, timeout, flags };
    });
}

function effectiveOptions(
  sourcePath: string,
  sourceText: string,
  configPath?: string,
): { options: LscOptions; configFile: string | null } {
  const loaded = loadConfigOptions(sourcePath, configPath);
  const fileOptions = parseFileOptions(sourceText, sourcePath);
  const options = resolveOptions({ ...loaded.explicit, ...fileOptions }, sourcePath);
  return { options, configFile: loaded.configFile };
}

/** Imported contracts must retain the string model used by their source files. */
function stringModelValidator(source: SourceFile, options: LscOptions, configPath?: string): (source: SourceFile) => void {
  const seen = new Set<SourceFile>();
  return start => {
    const pending = [start];
    while (pending.length > 0) {
      const dependency = pending.pop()!;
      if (seen.has(dependency)) continue;
      seen.add(dependency);
      pending.push(...dependency.getReferencedSourceFiles());
      // Declaration files describe host APIs; follow re-exports through them,
      // but compare models only for source files that can carry verified code.
      if (dependency === source || dependency.isDeclarationFile()) continue;
      const { options: imported } = effectiveOptions(dependency.getFilePath(), dependency.getFullText(), configPath);
      if (imported["string-semantics"] !== options["string-semantics"]) {
        throw new Error(`${source.getFilePath()}: string-semantics=${options["string-semantics"]} differs from `
          + `${dependency.getFilePath()} (string-semantics=${imported["string-semantics"]}); `
          + "use the same string model across source dependencies");
      }
    }
  };
}

/** `lsc config [file.ts]` — report discovery, effective values, and routing. */
function runConfig(filePath: string | undefined, configPath?: string): void {
  if (!filePath) {
    // loadConfigOptions starts discovery at a source file's parent, so use a
    // synthetic path under cwd for the directory-oriented command form.
    const probe = path.join(process.cwd(), ".lemmascript-config-probe.ts");
    const loaded = loadConfigOptions(probe, configPath);
    const options = resolveOptions(loaded.explicit, loaded.configFile ?? process.cwd());
    console.log(JSON.stringify({ configFile: loaded.configFile, options }, null, 2));
    return;
  }

  const sourcePath = path.resolve(filePath);
  if (!existsSync(sourcePath)) throw new Error(`File not found: ${sourcePath}`);
  const sourceText = readFileSync(sourcePath, "utf8");
  const { options, configFile } = effectiveOptions(sourcePath, sourceText, configPath);
  const artifactDir = resolveDafnyArtifactDir(sourcePath, configFile, options);
  console.log(JSON.stringify({ configFile, options, artifactDir }, null, 2));
}

// Write one line to stdout, respecting pipe backpressure so large JSONL
// batches do not buffer unboundedly in memory while downstream readers catch up.
async function writeStdoutLine(line: string): Promise<void> {
  if (process.stdout.write(line + "\n")) return;
  await new Promise<void>((resolve, reject) => {
    const cleanup = () => {
      process.stdout.off("drain", onDrain);
      process.stdout.off("error", onError);
      process.stdout.off("close", onClose);
    };
    const onDrain = () => { cleanup(); resolve(); };
    const onError = (err: Error) => { cleanup(); reject(err); };
    const onClose = () => { cleanup(); resolve(); };
    process.stdout.once("drain", onDrain);
    process.stdout.once("error", onError);
    process.stdout.once("close", onClose);
  });
}

// Multi-file JSONL mode for `extract`, `info --typed`, and `gen`: shares one
// SourceProjects across all input files, keeps each file's result/error
// isolated as one JSON line on stdout, and continues past per-file failures.
async function runMultiFileJsonl(
  cmd: "extract" | "info" | "gen",
  files: string[],
  backend: "lean" | "dafny",
  configPath: string | undefined,
  includeBodies: boolean,
  includeAxioms: boolean,
): Promise<void> {
  const projects = new SourceProjects();
  let failed = false;
  for (const file of files) {
    let line: string;
    try {
      const result = runFile(
        cmd, file, backend, undefined, undefined, false, cmd === "info",
        configPath, projects, includeBodies, includeAxioms, true,
      );
      line = JSON.stringify({ file, ok: true, exitCode: 0, result });
    } catch (err) {
      failed = true;
      const error = err instanceof Error ? err.message : String(err);
      line = JSON.stringify({ file, ok: false, exitCode: 1, error });
    }
    await writeStdoutLine(line);
  }
  if (failed) process.exitCode = 1;
}

// Multi-file plain-text `lsc gen <file1> <file2> ...`: shares one SourceProjects
// and continues past per-file failures.
function runMultiFileGen(
  files: string[],
  backend: "lean" | "dafny",
  configPath?: string,
): void {
  const projects = new SourceProjects();
  let failed = false;
  for (const file of files) {
    try {
      runFile("gen", file, backend, undefined, undefined, false, false, configPath, projects);
    } catch (err) {
      failed = true;
      console.error(`ERROR (${file}): ${err instanceof Error ? err.message : String(err)}`);
    }
  }
  if (failed) process.exitCode = 1;
}

// Batch over LemmaScript-files.txt. Without --slow or an explicit --time-limit,
// Dafny check entries with manifest timeouts above 60s run gen-check only.
// Fail-fast: the first failing entry exits.
function runBatch(
  cmd: string,
  backend: "lean" | "dafny",
  slow: boolean,
  timeLimit?: number,
  extraFlags?: string,
  configPath?: string,
) {
  if (cmd !== "gen" && cmd !== "gen-check" && cmd !== "check") {
    console.error(`No file given, and batch mode supports gen|gen-check|check (not ${cmd}).`);
    process.exit(1);
  }
  const verifySlow = slow || timeLimit !== undefined;
  const projects = new SourceProjects();
  for (const e of readEntries()) {
    const timeout = timeLimit ?? e.timeout;
    const flags = extraFlags ?? e.flags;
    if (cmd === "check" && backend === "dafny" && !verifySlow && timeout !== undefined && timeout > 60) {
      console.log(`=== ${path.basename(e.file)} (timeout ${timeout}s > 60s, gen-check only) ===`);
      runFile("gen-check", e.file, backend, undefined, undefined, false, false, configPath, projects);
    } else {
      runFile(cmd, e.file, backend, timeout, flags, false, false, configPath, projects);
    }
  }
}

function prepareDafnyModule(
  typed: ReturnType<typeof autoHavocModule>,
  absPath: string,
  filePath: string,
  configFile: string | null,
  options: LscOptions,
) {
  let { typesFile, defFile } = transformModuleDafny(typed);
  if (typesFile) typesFile = peepholeModule(typesFile, "dafny");
  defFile = peepholeModule(defFile, "dafny");
  const merged = { ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] };
  const base = path.basename(filePath, ".ts");
  const artifactDir = resolveDafnyArtifactDir(absPath, configFile, options);
  const resolvedPreambles = resolveDafnyPreambles(configFile, artifactDir, options);
  const text = emitDafnyFile(merged, path.basename(filePath), options, resolvedPreambles);

  // Check only the `include` targets actively used by this module before writing any artifacts.
  const activeIncludePaths: string[] = [];
  const seenInclude = new Set<string>();
  for (const key of activePreambleKeys()) {
    const entry = resolvedPreambles[key];
    if (!entry?.includeAbs) continue;
    if (!existsSync(entry.includeAbs)) {
      throw new Error(
        `${configFile ?? "lemmascript.json"}: dafny-preambles['${key}'].include not found: ` +
        `${entry.includeConfig} (resolved to ${entry.includeAbs})`,
      );
    }
    if (!seenInclude.has(entry.includeAbs)) {
      seenInclude.add(entry.includeAbs);
      activeIncludePaths.push(entry.includeAbs);
    }
  }

  return {
    base,
    artifactDir,
    genPath: path.join(artifactDir, `${base}.dfy.gen`),
    dfyPath: path.join(artifactDir, `${base}.dfy`),
    basePath: path.join(artifactDir, `${base}.dfy.base`),
    text,
    preambleIncludes: readDafnyPreambleIncludes(activeIncludePaths),
  };
}

function guardRelocatedDafnyProof(
  sourceDir: string,
  artifactDir: string,
  base: string,
  targetDfyPath: string,
): void {
  if (path.resolve(sourceDir) === path.resolve(artifactDir) || existsSync(targetDfyPath)) return;
  const legacyPaths = [
    path.join(sourceDir, `${base}.dfy`),
    path.join(sourceDir, `${base}.dfy.base`),
    path.join(sourceDir, `${base}.dfy.merged`),
  ].filter(existsSync);
  if (legacyPaths.length === 0) return;

  throw new Error(
    `proof-dir maps '${base}' to ${artifactDir}, but existing proof state would be left behind:\n` +
    legacyPaths.map(p => `  ${p}`).join("\n") +
    `\nMove the hand-written .dfy to ${targetDfyPath}, inspect or remove stale .dfy.base/.dfy.merged files, then rerun. The .dfy.gen file is regeneratable.`,
  );
}

function runFile(
  cmd: string,
  filePath: string,
  backend: "lean" | "dafny",
  timeLimit: number | undefined,
  extraFlags: string | undefined,
  noVerify = false,
  typedInfo = false,
  configPath?: string,
  projects = new SourceProjects(),
  includeBodies = false,
  includeAxioms = false,
  capture = false,
): unknown {
  const absPath = path.resolve(filePath);
  if (!existsSync(absPath)) {
    throw new Error(`File not found: ${absPath}`);
  }

  const sourceFile = projects.load(absPath);

  const fullText = sourceFile.getFullText();
  const { options, configFile } = effectiveOptions(absPath, fullText, configPath);
  // Checked here, for every command, so a bad LSC_RUN_LOG fails like a bad config value.
  const runLogOn = runLogEnabled(options["run-log"], process.env.LSC_RUN_LOG);

  // Check //@ backend directive — skip if backend doesn't match.
  // `extract` and `info` are backend-neutral and always run.
  const backendDirective = fullText.match(/\/\/@ backend (\w+)/);
  if (cmd !== "extract" && cmd !== "info" && backendDirective && backendDirective[1] !== backend) {
    if (capture) {
      return { skipped: true, backendDirective: backendDirective[1], generated: [], created: [] };
    }
    console.log(`Skipped: ${path.basename(filePath)} (//@ backend ${backendDirective[1]}, current: ${backend})`);
    return;
  }

  // `//@ lean-module <name>` overrides the Lean module base (default: file
  // basename). Lean module names are flat/global, so two identically-named
  // `.ts` files (e.g. an in-place fork's duplicated `compaction.ts`) would emit
  // colliding `foo.types`/`foo.def` modules; this gives one a distinct base so
  // both can be separate Lean libraries. Lean-only — Dafny is unaffected.
  const leanModuleDirective = fullText.match(/\/\/@ lean-module ([A-Za-z0-9_.\-]+)/);
  const leanModuleOverride = leanModuleDirective ? leanModuleDirective[1] : undefined;
  // `//@ lean-import <module>` imports an already-verified Lean module's
  // `«<module>.types»` instead of re-emitting its types or turning its pure
  // functions into `opaque` + `axiom` stubs (Lean-only, zero-axiom cross-file).
  const leanImports = [...new Set([...fullText.matchAll(/\/\/@ lean-import ([A-Za-z0-9_.\-]+)/g)].map(m => m[1]))];

  // Validate the actual dependency graph, not unrelated files in the tsconfig.
  // Library selection may differ; only the string model changes contract meaning.
  const validateDependency = stringModelValidator(sourceFile, options, configPath);
  validateDependency(sourceFile);

  // Extract: ts-morph → Raw IR
  const raw = extractModule(sourceFile, options, validateDependency);

  if (cmd === "extract") {
    if (capture) return raw;
    console.log(JSON.stringify(raw, null, 2));
    return;
  }

  if (cmd === "info" && !typedInfo) {
    const outPath = path.join(path.dirname(absPath), `${path.basename(filePath, ".ts")}.ts.json`);
    runInfo(raw, outPath);
    return;
  }

  // Resolve: Raw IR → Typed IR
  const resolved = assertNoLiveAliasMutations(resolveModule(raw));
  // Narrow: Typed IR → Typed IR (rewrites optional-narrowing patterns to someMatch)
  // auto-havoc (//@ autohavoc): replace unmodellable expressions with arbitrary
  // values so verification rests only on the declared contracts (a sound
  // over-approximation). No-op unless a function opts in.
  const typed = autoHavocModule(narrowModule(resolved));

  if (cmd === "info") {
    // --typed: the satellite contract. Run a lightweight in-memory Dafny
    // emission to harvest emitted names (no disk reads of preamble includes or
    // proof files). With `--axioms`, also resolve active `dafny-preambles`
    // includes and emit axiom inventory, companion paths, genHash, and verifier
    // flags; any failure degrades to `dafny.error` without failing the command.
    let dafnyInfo: TypedInfoDafny;
    try {
      if (!includeAxioms) {
        let { typesFile, defFile } = transformModuleDafny(typed);
        if (typesFile) typesFile = peepholeModule(typesFile, "dafny");
        defFile = peepholeModule(defFile, "dafny");
        const merged = { ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] };
        emitDafnyFile(merged, path.basename(filePath), options);
        dafnyInfo = { emittedNames: Object.fromEntries(emittedNameMap()) };
      } else {
        const { genPath, dfyPath, text, preambleIncludes } = prepareDafnyModule(
          typed, absPath, filePath, configFile, options,
        );
        const proofFilePaths = resolveDafnyProofFiles(absPath, configFile, options).filter(existsSync);
        const extraTexts = [
          ...proofFilePaths.map(f => readFileSync(f, "utf8")),
          ...preambleIncludes.map(p => p.text),
        ];
        if (existsSync(dfyPath) && readFileSync(dfyPath, "utf8").includes("Std.")) {
          extraTexts.push("// Std.");
        }
        const verifyResult = dafnyVerifyArgs(
          [text, ...extraTexts].join("\n"),
          undefined,
          undefined,
          preambleIncludes.length > 0,
        );
        if (verifyResult.error) throw new Error(verifyResult.error);

        const axioms = emittedAxioms();
        const unprobedAxioms = [
          ...emittedUnprobedAxioms(),
          ...preambleIncludes.flatMap(p => findAxiomTokens(p.text, { file: p.file })),
        ];
        dafnyInfo = {
          emittedNames: Object.fromEntries(emittedNameMap()),
          genPath,
          genHash: createHash("sha256").update(text).digest("hex"),
          dfyPath,
          verifyFlags: verifyResult.args.slice(1),
          axioms,
          unprobedAxioms,
        };
      }
    } catch (err) {
      dafnyInfo = { error: err instanceof Error ? err.message : String(err) };
    }
    const out = buildTypedInfo(raw, typed, lscVersion(), backendDirective ? backendDirective[1] : null, options, dafnyInfo, includeBodies);
    if (capture) return out;
    console.log(JSON.stringify(out, null, 2));
    return;
  }

  const dir = path.dirname(absPath);
  const base = path.basename(filePath, ".ts");

  // ── Dafny backend ─────────────────────────────────────────
  if (backend === "dafny") {
    const { artifactDir, genPath, dfyPath, basePath, text, preambleIncludes } = prepareDafnyModule(
      typed, absPath, filePath, configFile, options,
    );

    guardRelocatedDafnyProof(dir, artifactDir, base, dfyPath);
    mkdirSync(artifactDir, { recursive: true });

    // Record check/regen runs in the run log. Created after the proof-dir guard
    // so an aborted run leaves no snapshot; each helper records the stage it detects.
    const proofFiles = resolveDafnyProofFiles(absPath, configFile, options);
    const loggedProofFiles = [...proofFiles, ...preambleIncludes.map(p => p.file)];
    const logCmd = cmd === "check" || cmd === "regen" ? cmd : null;
    const log = logCmd && runLogOn
      ? new RunLog({
        logDir: resolveLogDir(absPath, configFile), cmd: logCmd, sourcePath: absPath,
        proofFiles: loggedProofFiles, extraFlags, lscVersion: safely(lscVersion),
      })
      : undefined;

    if (cmd === "gen") {
      const genResult = dafnyGen(genPath, dfyPath, text, basePath, capture);
      return capture ? { skipped: false, ...genResult } : undefined;
    }
    const proofs = readDafnyProofFiles(proofFiles, dfyPath, log);
    if (cmd === "gen-check") {
      dafnyGen(genPath, dfyPath, text, basePath);
      if (!dafnyCheckDiff(genPath, dfyPath, undefined, basePath)) process.exit(1);
      return;
    }
    if (cmd === "check") {
      dafnyGen(genPath, dfyPath, text, basePath);
      if (!dafnyCheckDiff(genPath, dfyPath, log, basePath)) process.exit(1);
      if (!dafnyVerify(dfyPath, artifactDir, timeLimit, extraFlags, log, proofs, preambleIncludes)) process.exit(1);
      return;
    }
    if (cmd === "regen") { dafnyRegen(genPath, dfyPath, basePath, text, artifactDir, timeLimit, extraFlags, noVerify, log, proofs, preambleIncludes); return; }
    console.error(`Unknown command: ${cmd}`);
    process.exit(1);
  }

  // ── Lean backend ──────────────────────────────────────────
  // Dafny-only profile: Lean's `String` is a sequence of Unicode scalars and
  // LemmaScript has no UTF-16 encoding for it (DESIGN_STRINGS.md §4). Refuse
  // rather than emit scalar Lean for a code-unit claim.
  if (options["string-semantics"] === "javascript-utf16") {
    throw new Error('"string-semantics": "javascript-utf16" is not available for --backend=lean; use --backend=dafny or select "unicode-scalar" in lemmascript.json or a //@ option directive.');
  }
  const leanBase = leanModuleOverride ?? base;
  const specPath = path.join(dir, `${leanBase}.spec.lean`);
  const specImport = existsSync(specPath) ? `«${leanBase}.spec»` : undefined;
  let { typesFile, defFile } = transformModuleLean(typed, specImport, leanModuleOverride, leanImports);
  if (typesFile) typesFile = peepholeModule(typesFile, "lean");
  defFile = peepholeModule(defFile, "lean");

  resetLeanModule();  // clear per-module emitter state so batch mode doesn't leak into this module
  const typesPath = typesFile ? path.join(dir, `${leanBase}.types.lean`) : null;
  const typesText = typesFile ? emitLeanFile(typesFile) : null;
  const defPath = path.join(dir, `${leanBase}.def.lean`);
  const defText = emitLeanFile(defFile);

  if (cmd === "gen") {
    const genResult = leanGen(typesPath, defPath, typesText, defText, capture);
    return capture ? { skipped: false, ...genResult } : undefined;
  }
  if (cmd === "check") {
    leanGen(typesPath, defPath, typesText, defText);
    if (!leanCheck(dir, leanBase)) process.exit(1);
    return;
  }
  console.error(`Unknown command: ${cmd}`);
  process.exit(1);
}

main().catch(e => {
  console.error(`ERROR: ${e instanceof Error ? e.message : String(e)}`);
  process.exitCode = 1;
});
