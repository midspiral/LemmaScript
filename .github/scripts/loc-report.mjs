#!/usr/bin/env node
/**
 * LemmaScript LoC tracker (internal CI & local utility).
 *
 * Delegates all line counting to `cloc` — zero custom parsers or npm deps.
 *
 * Modes:
 *   node .github/scripts/loc-report.mjs                     Current snapshot (Markdown)
 *   node .github/scripts/loc-report.mjs --base <rev>        PR / commit delta vs <rev> (Markdown)
 *   node .github/scripts/loc-report.mjs --chart <out.html>  Self-contained local HTML history chart
 *
 * Optional flags:
 *   --head <rev>     Target revision (default: HEAD)
 *   --json           Emit raw JSON instead of Markdown (snapshot or delta mode)
 *   --github-check   Publish a neutral GitHub Check Run (uses GITHUB_TOKEN / LOC_CHECK_SHA)
 */

import { execFile, execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { cpus, tmpdir } from "node:os";
import { basename, join } from "node:path";
import { promisify } from "node:util";

const execFileAsync = promisify(execFile);
const EXEC_OPTS = { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 };

const CATEGORIES = [
  { key: "core",     label: "Core TS (`tools/src/*.ts`)",          short: "Core TS",      color: "#3b82f6", on: true  },
  { key: "tests",    label: "Tests (`tools/tests/*.ts`)",          short: "Tests",        color: "#10b981", on: true  },
  { key: "fuzz",     label: "Fuzzers (`tools/fuzz/*.ts`)",         short: "Fuzz",         color: "#f59e0b", on: true  },
  { key: "lean",     label: "Lean runtime (`LemmaScript/*.lean`)", short: "Lean runtime", color: "#8b5cf6", on: false },
  { key: "examples", label: "Examples (`examples/*.ts`)",          short: "Examples TS",  color: "#ec4899", on: false },
];

function classifyPath(p) {
  if (p.endsWith(".ts")) {
    if (p.startsWith("tools/src/") || (p.startsWith("tools/") && !p.slice(6).includes("/"))) return "core";
    if (p.startsWith("tools/tests/")) return "tests";
    if (p.startsWith("tools/fuzz/")) return "fuzz";
    if (p.startsWith("examples/")) return "examples";
    return null;
  }
  if (p === "LemmaScript.lean" || (p.startsWith("LemmaScript/") && p.endsWith(".lean"))) {
    return "lean";
  }
  return null;
}

async function run(cmd, args) {
  const { stdout } = await execFileAsync(cmd, args, EXEC_OPTS);
  return stdout;
}

async function runCloc(args) {
  try {
    return await run("cloc", args);
  } catch (err) {
    if (err?.code === "ENOENT") {
      throw new Error("`cloc` is required on PATH (install via `brew install cloc` or `apt-get install cloc`).");
    }
    throw err;
  }
}

/** List tracked files in a git tree revision. Returns Map<path, { cat, oid, key }>. */
async function readTree(rev) {
  const out = await run("git", [
    "-c", "core.quotePath=false", "ls-tree", "-r", rev, "--",
    "tools", "examples", "LemmaScript", "LemmaScript.lean",
  ]);
  const files = new Map();
  for (const line of out.split("\n")) {
    if (!line) continue;
    const tab = line.indexOf("\t");
    const filePath = line.slice(tab + 1);
    const cat = classifyPath(filePath);
    if (!cat) continue;
    const [mode, type, oid] = line.slice(0, tab).split(" ");
    if (type !== "blob" || (mode !== "100644" && mode !== "100755")) continue;
    const ext = filePath.endsWith(".lean") ? "lean" : "ts";
    files.set(filePath, { cat, oid, key: `${oid}.${ext}` });
  }
  return files;
}

/** Materialize each unique git blob once into temp chunks and count with parallel `cloc`. */
async function countBlobs(keyToOid) {
  const counts = new Map();
  const entries = [...keyToOid.entries()];
  if (entries.length === 0) return counts;

  const tmp = mkdtempSync(join(tmpdir(), "loc-"));
  try {
    const buf = execFileSync("git", ["cat-file", "--batch"], {
      input: entries.map(([, oid]) => oid).join("\n") + "\n",
      maxBuffer: 256 * 1024 * 1024,
    });
    const workers = Math.max(1, Math.min(8, cpus().length, Math.ceil(entries.length / 80)));
    const dirs = Array.from({ length: workers }, (_, i) => {
      const d = join(tmp, String(i));
      mkdirSync(d);
      return d;
    });

    let pos = 0;
    for (let i = 0; i < entries.length; i++) {
      const [key] = entries[i];
      const nl = buf.indexOf(10, pos);
      const size = Number(buf.subarray(pos, nl).toString("utf8").split(" ")[2]);
      pos = nl + 1;
      writeFileSync(join(dirs[i % workers], key), buf.subarray(pos, pos + size));
      pos += size + 1;
    }

    const outputs = await Promise.all(
      dirs.map(d => runCloc(["--by-file", "--json", "--skip-uniqueness", d])),
    );
    for (const raw of outputs) {
      if (!raw.trim()) continue;
      for (const [filePath, stats] of Object.entries(JSON.parse(raw))) {
        if (filePath === "header" || filePath === "SUM") continue;
        const sloc = stats.code ?? 0;
        const total = sloc + (stats.comment ?? 0) + (stats.blank ?? 0);
        counts.set(basename(filePath), { sloc, total });
      }
    }
  } finally {
    rmSync(tmp, { recursive: true, force: true });
  }
  return counts;
}

function summarizeTree(files, blobCounts) {
  const byCat = Object.fromEntries(CATEGORIES.map(c => [c.key, { files: 0, sloc: 0, total: 0 }]));
  const perFile = new Map();
  for (const [filePath, { cat, key }] of files) {
    const { sloc, total } = blobCounts.get(key) ?? { sloc: 0, total: 0 };
    byCat[cat].files += 1;
    byCat[cat].sloc += sloc;
    byCat[cat].total += total;
    perFile.set(filePath, { cat, sloc, total });
  }
  return { byCat, perFile };
}

const fmtNum = n => n.toLocaleString("en-US");
const fmtDelta = d => (d === 0 ? "0" : `${d > 0 ? "+" : ""}${d.toLocaleString("en-US")}`);
const ratioStr = byCat => (byCat.core.sloc > 0 ? `${((byCat.tests.sloc + byCat.fuzz.sloc) / byCat.core.sloc).toFixed(2)}×` : "—");

function formatSnapshotTitle(snap) {
  const tf = snap.byCat.tests.sloc + snap.byCat.fuzz.sloc;
  return `Core TS ${fmtNum(snap.byCat.core.sloc)} SLOC · Tests+Fuzz ${fmtNum(tf)} (${ratioStr(snap.byCat)})`;
}

function formatDeltaTitle(baseSnap, headSnap) {
  const d = key => headSnap.byCat[key].sloc - baseSnap.byCat[key].sloc;
  const anyChange = CATEGORIES.some(c => d(c.key) !== 0);
  const beforeRatio = ratioStr(baseSnap.byCat);
  const afterRatio = ratioStr(headSnap.byCat);
  const ratioPart = beforeRatio === afterRatio ? `Ratio ${afterRatio}` : `Ratio ${beforeRatio} → ${afterRatio}`;

  if (!anyChange) {
    const tf = headSnap.byCat.tests.sloc + headSnap.byCat.fuzz.sloc;
    return `No tracked LoC change · Core TS ${fmtNum(headSnap.byCat.core.sloc)} · Tests+Fuzz ${fmtNum(tf)} (${afterRatio})`;
  }

  const parts = [`Core TS ${fmtDelta(d("core"))} (${fmtNum(headSnap.byCat.core.sloc)})`];
  if (d("tests") !== 0) parts.push(`Tests ${fmtDelta(d("tests"))} (${fmtNum(headSnap.byCat.tests.sloc)})`);
  if (d("fuzz") !== 0) parts.push(`Fuzz ${fmtDelta(d("fuzz"))}`);
  if (d("lean") !== 0) parts.push(`Lean ${fmtDelta(d("lean"))}`);
  if (d("examples") !== 0) parts.push(`Examples ${fmtDelta(d("examples"))}`);
  parts.push(ratioPart);
  return parts.join(" · ");
}

function formatSnapshotMarkdown(headShort, snap) {
  const lines = [
    `## LoC Snapshot (\`${headShort}\`)`,
    "",
    "| Category | Files | SLOC | Total lines |",
    "|---|---:|---:|---:|",
    ...CATEGORIES.map(c => {
      const s = snap.byCat[c.key];
      return `| ${c.label} | ${fmtNum(s.files)} | **${fmtNum(s.sloc)}** | ${fmtNum(s.total)} |`;
    }),
    "",
    `- **Core (TS + Lean)**: ${fmtNum(snap.byCat.core.sloc + snap.byCat.lean.sloc)} SLOC | **Tests + Fuzz**: ${fmtNum(snap.byCat.tests.sloc + snap.byCat.fuzz.sloc)} SLOC | **(Tests + Fuzz) / Core TS**: **${ratioStr(snap.byCat)}**`,
  ];

  const topCore = [...snap.perFile.entries()]
    .filter(([, v]) => v.cat === "core")
    .sort((a, b) => b[1].sloc - a[1].sloc)
    .slice(0, 10);
  if (topCore.length > 0) {
    lines.push(
      "",
      "<details><summary>Largest files in <code>tools/src/*.ts</code></summary>",
      "",
      "| File | SLOC | Total |",
      "|---|---:|---:|",
      ...topCore.map(([p, v]) => `| \`${p.replace(/^tools\/src\//, "")}\` | ${fmtNum(v.sloc)} | ${fmtNum(v.total)} |`),
      "",
      "</details>",
    );
  }
  return lines.join("\n") + "\n";
}

function formatDeltaMarkdown(baseShort, headShort, baseSnap, headSnap) {
  const lines = [
    `## LoC Delta (\`${baseShort}..${headShort}\`)`,
    "",
    "| Category | Files | Δ Files | SLOC | Δ SLOC | Total | Δ Total |",
    "|---|---:|---:|---:|---:|---:|---:|",
    ...CATEGORIES.map(c => {
      const b = baseSnap.byCat[c.key];
      const h = headSnap.byCat[c.key];
      const dSloc = h.sloc - b.sloc;
      const slocCell = dSloc === 0 ? "0" : `**${fmtDelta(dSloc)}**`;
      return `| ${c.label} | ${fmtNum(h.files)} | ${fmtDelta(h.files - b.files)} | ${fmtNum(h.sloc)} | ${slocCell} | ${fmtNum(h.total)} | ${fmtDelta(h.total - b.total)} |`;
    }),
    "",
    `- **(Tests + Fuzz) / Core TS**: ${ratioStr(baseSnap.byCat)} → **${ratioStr(headSnap.byCat)}**`,
  ];

  const changedCore = [];
  const changedOther = [];
  for (const p of new Set([...baseSnap.perFile.keys(), ...headSnap.perFile.keys()])) {
    const b = baseSnap.perFile.get(p);
    const h = headSnap.perFile.get(p);
    const bSloc = b?.sloc ?? 0, hSloc = h?.sloc ?? 0;
    const bTot = b?.total ?? 0, hTot = h?.total ?? 0;
    if (bSloc === hSloc && bTot === hTot) continue;
    const cat = h?.cat ?? b.cat;
    const status = !b ? " *(new)*" : !h ? " *(deleted)*" : "";
    const row = { path: p, cat, status, sloc: hSloc, dSloc: hSloc - bSloc, total: hTot, dTot: hTot - bTot };
    (cat === "core" ? changedCore : changedOther).push(row);
  }
  const byImpact = (a, b) => Math.abs(b.dSloc) - Math.abs(a.dSloc) || Math.abs(b.dTot) - Math.abs(a.dTot);
  changedCore.sort(byImpact);
  changedOther.sort(byImpact);

  if (changedCore.length > 0) {
    lines.push(
      "",
      "### Changed `tools/src/*.ts` files",
      "",
      "| File | SLOC | Δ SLOC | Total | Δ Total |",
      "|---|---:|---:|---:|---:|",
      ...changedCore.map(r => `| \`${r.path.replace(/^tools\/src\//, "")}\`${r.status} | ${fmtNum(r.sloc)} | **${fmtDelta(r.dSloc)}** | ${fmtNum(r.total)} | ${fmtDelta(r.dTot)} |`),
    );
  } else {
    lines.push("- No changes in `tools/src/*.ts`.");
  }

  if (changedOther.length > 0) {
    lines.push(
      "",
      `<details><summary>Other tracked files changed (${changedOther.length})</summary>`,
      "",
      "| File | Category | SLOC | Δ SLOC | Total | Δ Total |",
      "|---|---|---:|---:|---:|---:|",
      ...changedOther.slice(0, 40).map(r => `| \`${r.path}\`${r.status} | ${r.cat} | ${fmtNum(r.sloc)} | ${fmtDelta(r.dSloc)} | ${fmtNum(r.total)} | ${fmtDelta(r.dTot)} |`),
      ...(changedOther.length > 40 ? [`| *…and ${changedOther.length - 40} more* | | | | | |`] : []),
      "",
      "</details>",
    );
  }
  return lines.join("\n") + "\n";
}

/** Walk first-parent history once, then run `cloc` once on all unique blobs across active days. */
async function computeHistory(headRev) {
  const raw = await run("git", [
    "-c", "core.quotePath=false", "log", "-m", "--first-parent", "--raw", "--reverse",
    "--no-renames", "--no-abbrev", "--format=COMMIT\t%H\t%cs", headRev,
  ]);

  let currentDate = null;
  let commitCount = 0;
  const state = new Map();
  const dayTrees = new Map();
  const flush = () => {
    if (currentDate) dayTrees.set(currentDate, new Map(state));
  };

  for (const line of raw.split("\n")) {
    if (line.startsWith("COMMIT\t")) {
      flush();
      currentDate = line.split("\t")[2];
      commitCount++;
    } else if (line.startsWith(":")) {
      const tab = line.indexOf("\t");
      const filePath = line.slice(tab + 1);
      const cat = classifyPath(filePath);
      if (!cat) continue;
      const [, dstMode, , dstOid, status] = line.slice(1, tab).split(" ");
      if (status === "D" || (dstMode !== "100644" && dstMode !== "100755")) {
        state.delete(filePath);
      } else {
        const ext = filePath.endsWith(".lean") ? "lean" : "ts";
        state.set(filePath, { cat, oid: dstOid, key: `${dstOid}.${ext}` });
      }
    }
  }
  flush();

  const keyToOid = new Map();
  for (const files of dayTrees.values()) {
    for (const { oid, key } of files.values()) keyToOid.set(key, oid);
  }
  const blobCounts = await countBlobs(keyToOid);

  let latest = null;
  const series = [];
  for (const [date, files] of dayTrees) {
    latest = summarizeTree(files, blobCounts);
    series.push([
      date,
      ...CATEGORIES.map(c => latest.byCat[c.key].sloc),
      ...CATEGORIES.map(c => latest.byCat[c.key].total),
    ]);
  }
  const topCore = [...latest.perFile.entries()]
    .filter(([, v]) => v.cat === "core")
    .map(([p, v]) => ({ file: p.replace(/^tools\/src\//, ""), sloc: v.sloc, total: v.total }))
    .sort((a, b) => b.sloc - a.sloc)
    .slice(0, 15);

  return { series, topCore, commitCount };
}

async function publishCheckRun(title, summary) {
  const token = process.env.GITHUB_TOKEN;
  const repo = process.env.GITHUB_REPOSITORY;
  const headSha = process.env.LOC_CHECK_SHA || process.env.GITHUB_SHA;
  if (!token || !repo || !headSha) return;

  const url = `${process.env.GITHUB_API_URL || "https://api.github.com"}/repos/${repo}/check-runs`;
  const res = await fetch(url, {
    method: "POST",
    headers: {
      Authorization: `Bearer ${token}`,
      Accept: "application/vnd.github+json",
      "X-GitHub-Api-Version": "2022-11-28",
      "Content-Type": "application/json",
    },
    body: JSON.stringify({
      name: "LoC",
      head_sha: headSha,
      status: "completed",
      conclusion: "neutral",
      output: { title, summary },
    }),
  });
  if (!res.ok) {
    const body = await res.text().catch(() => "");
    console.warn(`Note: skipped publishing LoC check run (${res.status}): ${body.slice(0, 200)}`);
  }
}

function parseArgs(argv) {
  const opts = { base: null, head: "HEAD", chart: null, json: false, githubCheck: false };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--base") opts.base = argv[++i];
    else if (a.startsWith("--base=")) opts.base = a.slice("--base=".length);
    else if (a === "--head") opts.head = argv[++i];
    else if (a.startsWith("--head=")) opts.head = a.slice("--head=".length);
    else if (a === "--chart") opts.chart = argv[++i];
    else if (a.startsWith("--chart=")) opts.chart = a.slice("--chart=".length);
    else if (a === "--json") opts.json = true;
    else if (a === "--github-check") opts.githubCheck = true;
    else if (a === "-h" || a === "--help") {
      console.log("Usage: node .github/scripts/loc-report.mjs [--base <rev>] [--head <rev>] [--chart <out.html>] [--json] [--github-check]");
      process.exit(0);
    } else {
      throw new Error(`Unknown argument: ${a}`);
    }
  }
  return opts;
}

async function main() {
  const opts = parseArgs(process.argv.slice(2));
  const headShort = (await run("git", ["rev-parse", "--short", opts.head])).trim();

  if (opts.chart) {
    const history = await computeHistory(opts.head);
    const template = readFileSync(new URL("./loc-chart.html", import.meta.url), "utf8");
    const payload = {
      head: headShort,
      commitCount: history.commitCount,
      series: CATEGORIES.map(c => ({ key: c.key, label: c.short, color: c.color, on: c.on })),
      rows: history.series,
      topCore: history.topCore,
    };
    const html = template.replace(
      "/*__LOC_DATA__*/",
      () => JSON.stringify(payload).replace(/</g, "\\u003c"),
    );
    writeFileSync(opts.chart, html, "utf8");
    console.log(`Wrote ${opts.chart} (${history.series.length} active days across ${history.commitCount} first-parent commits).`);
    return;
  }

  let title, markdown, jsonPayload;
  if (opts.base) {
    const [baseShort, baseFiles, headFiles] = await Promise.all([
      run("git", ["rev-parse", "--short", opts.base]).then(s => s.trim()),
      readTree(opts.base),
      readTree(opts.head),
    ]);
    const keyToOid = new Map();
    for (const { oid, key } of baseFiles.values()) keyToOid.set(key, oid);
    for (const { oid, key } of headFiles.values()) keyToOid.set(key, oid);
    const blobCounts = await countBlobs(keyToOid);
    const baseSnap = summarizeTree(baseFiles, blobCounts);
    const headSnap = summarizeTree(headFiles, blobCounts);
    title = formatDeltaTitle(baseSnap, headSnap);
    markdown = formatDeltaMarkdown(baseShort, headShort, baseSnap, headSnap);
    jsonPayload = { base: baseShort, head: headShort, title, before: baseSnap.byCat, after: headSnap.byCat };
  } else {
    const headFiles = await readTree(opts.head);
    const keyToOid = new Map();
    for (const { oid, key } of headFiles.values()) keyToOid.set(key, oid);
    const headSnap = summarizeTree(headFiles, await countBlobs(keyToOid));
    title = formatSnapshotTitle(headSnap);
    markdown = formatSnapshotMarkdown(headShort, headSnap);
    jsonPayload = { head: headShort, title, categories: headSnap.byCat };
  }

  if (opts.githubCheck) await publishCheckRun(title, markdown);

  if (opts.json) console.log(JSON.stringify(jsonPayload, null, 2));
  else process.stdout.write(markdown);
}

await main();
