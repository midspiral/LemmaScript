#!/usr/bin/env node
/**
 * LemmaScript LoC tracker (internal CI & local utility).
 *
 * Zero dependencies — uses only Node built-ins and `git`.
 *
 * Modes:
 *   node .github/scripts/loc-report.mjs                     Current snapshot (Markdown)
 *   node .github/scripts/loc-report.mjs --base <rev>        PR / commit delta vs <rev> (Markdown)
 *   node .github/scripts/loc-report.mjs --chart <out.html>  Self-contained local HTML history chart
 *
 * Optional flags:
 *   --head <rev>   Target revision (default: HEAD)
 *   --json         Emit raw JSON instead of Markdown (snapshot or delta mode)
 */

import { execFileSync } from "node:child_process";
import { writeFileSync } from "node:fs";

const CATEGORIES = [
  { key: "core",     label: "Core TS (`tools/src/*.ts`)",         short: "Core TS",      color: "#3b82f6", defaultOn: true  },
  { key: "tests",    label: "Tests (`tools/tests/*.ts`)",         short: "Tests",        color: "#10b981", defaultOn: true  },
  { key: "fuzz",     label: "Fuzzers (`tools/fuzz/*.ts`)",        short: "Fuzz",         color: "#f59e0b", defaultOn: true  },
  { key: "lean",     label: "Lean runtime (`LemmaScript/*.lean`)", short: "Lean runtime", color: "#8b5cf6", defaultOn: false },
  { key: "examples", label: "Examples (`examples/*.ts`)",         short: "Examples TS",  color: "#ec4899", defaultOn: false },
];

const ZERO_OID = "0".repeat(40);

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

function git(args, opts = {}) {
  return execFileSync("git", args, {
    encoding: "utf8",
    maxBuffer: 256 * 1024 * 1024,
    ...opts,
  });
}

function gitBuffer(args, input) {
  return execFileSync("git", args, {
    input,
    maxBuffer: 256 * 1024 * 1024,
  });
}

/** Count (totalLines, sloc) for a TypeScript file buffer. */
function countTs(text) {
  if (!text) return [0, 0];
  const lines = text.split(/\r?\n/);
  if (lines.length > 0 && lines[lines.length - 1] === "") lines.pop();
  const total = lines.length;
  let sloc = 0;
  let inBlock = false;
  let inTemplate = false;
  for (const line of lines) {
    const n = line.length;
    let i = 0;
    let hasCode = false;
    while (i < n) {
      if (inBlock) {
        const end = line.indexOf("*/", i);
        if (end === -1) {
          i = n;
        } else {
          inBlock = false;
          i = end + 2;
        }
      } else if (inTemplate) {
        hasCode = true;
        const ch = line[i];
        if (ch === "\\") {
          i += 2;
        } else if (ch === "`") {
          inTemplate = false;
          i += 1;
        } else {
          i += 1;
        }
      } else {
        const ch = line[i];
        const next = line[i + 1];
        if (ch === "/" && next === "/") {
          break;
        } else if (ch === "/" && next === "*") {
          inBlock = true;
          i += 2;
        } else if (ch === '"' || ch === "'") {
          hasCode = true;
          const q = ch;
          i += 1;
          while (i < n) {
            if (line[i] === "\\") i += 2;
            else if (line[i] === q) { i += 1; break; }
            else i += 1;
          }
        } else if (ch === "`") {
          hasCode = true;
          inTemplate = true;
          i += 1;
        } else if (ch > " ") {
          hasCode = true;
          i += 1;
        } else {
          i += 1;
        }
      }
    }
    if (hasCode) sloc += 1;
  }
  return [total, sloc];
}

/** Count (totalLines, sloc) for a Lean 4 file buffer (nested `/- ... -/` + `--`). */
function countLean(text) {
  if (!text) return [0, 0];
  const lines = text.split(/\r?\n/);
  if (lines.length > 0 && lines[lines.length - 1] === "") lines.pop();
  const total = lines.length;
  let sloc = 0;
  let blockDepth = 0;
  for (const line of lines) {
    const n = line.length;
    let i = 0;
    let hasCode = false;
    while (i < n) {
      const ch = line[i];
      const next = line[i + 1];
      if (blockDepth > 0) {
        if (ch === "/" && next === "-") { blockDepth += 1; i += 2; }
        else if (ch === "-" && next === "/") { blockDepth -= 1; i += 2; }
        else i += 1;
      } else {
        if (ch === "-" && next === "-") {
          break;
        } else if (ch === "/" && next === "-") {
          blockDepth += 1;
          i += 2;
        } else if (ch === '"') {
          hasCode = true;
          i += 1;
          while (i < n) {
            if (line[i] === "\\") i += 2;
            else if (line[i] === '"') { i += 1; break; }
            else i += 1;
          }
        } else if (ch > " ") {
          hasCode = true;
          i += 1;
        } else {
          i += 1;
        }
      }
    }
    if (hasCode) sloc += 1;
  }
  return [total, sloc];
}

/** Batch-read unique blobs via `git cat-file --batch` and count (total, sloc). */
function countBlobs(oidKinds) {
  // oidKinds: Map<oid, "ts" | "lean">
  const oids = [...oidKinds.keys()];
  const counts = new Map();
  if (oids.length === 0) return counts;

  // Process in chunks of 500 blobs to keep memory bounded even on large repos.
  const CHUNK = 500;
  for (let start = 0; start < oids.length; start += CHUNK) {
    const batch = oids.slice(start, start + CHUNK);
    const out = gitBuffer(["cat-file", "--batch"], batch.join("\n") + "\n");
    let offset = 0;
    for (const oid of batch) {
      const nl = out.indexOf(0x0a, offset);
      const header = out.subarray(offset, nl).toString("ascii");
      offset = nl + 1;
      const parts = header.split(" ");
      if (parts[1] === "missing") {
        counts.set(oid, [0, 0]);
        continue;
      }
      const size = Number(parts[2]);
      const text = out.subarray(offset, offset + size).toString("utf8");
      offset += size + 1; // trailing LF
      const kind = oidKinds.get(oid);
      counts.set(oid, kind === "lean" ? countLean(text) : countTs(text));
    }
  }
  return counts;
}

/** List classified files at a revision: Map<path, { cat, oid, lang }>. */
function snapshotTree(rev) {
  const out = git(["ls-tree", "-r", rev]);
  const files = new Map();
  for (const line of out.split("\n")) {
    if (!line) continue;
    const tab = line.indexOf("\t");
    const meta = line.slice(0, tab).split(" ");
    if (meta[1] !== "blob") continue;
    const filePath = line.slice(tab + 1);
    const cat = classifyPath(filePath);
    if (!cat) continue;
    files.set(filePath, { cat, oid: meta[2], lang: cat === "lean" ? "lean" : "ts" });
  }
  return files;
}

function summarizeSnapshot(files, blobCounts) {
  const byCat = Object.fromEntries(CATEGORIES.map(c => [c.key, { files: 0, sloc: 0, total: 0 }]));
  const perFile = new Map();
  for (const [p, info] of files) {
    const [total, sloc] = blobCounts.get(info.oid) ?? [0, 0];
    byCat[info.cat].files += 1;
    byCat[info.cat].sloc += sloc;
    byCat[info.cat].total += total;
    perFile.set(p, { cat: info.cat, sloc, total });
  }
  return { byCat, perFile };
}

function fmtNum(n) {
  return n.toLocaleString("en-US");
}

function fmtDelta(d) {
  if (d === 0) return "0";
  return `${d > 0 ? "+" : ""}${d.toLocaleString("en-US")}`;
}

function ratioStr(byCat) {
  if (byCat.core.sloc === 0) return "—";
  return `${((byCat.tests.sloc + byCat.fuzz.sloc) / byCat.core.sloc).toFixed(2)}×`;
}

function formatSnapshotMarkdown(headRev, headShort, snap) {
  const lines = [];
  lines.push(`## LoC Snapshot (\`${headShort}\`)`);
  lines.push("");
  lines.push("| Category | Files | SLOC | Total lines |");
  lines.push("|---|---:|---:|---:|");
  for (const c of CATEGORIES) {
    const s = snap.byCat[c.key];
    lines.push(`| ${c.label} | ${fmtNum(s.files)} | **${fmtNum(s.sloc)}** | ${fmtNum(s.total)} |`);
  }
  const corePlusLeanSloc = snap.byCat.core.sloc + snap.byCat.lean.sloc;
  const testPlusFuzzSloc = snap.byCat.tests.sloc + snap.byCat.fuzz.sloc;
  lines.push("");
  lines.push(`- **Core (TS + Lean)**: ${fmtNum(corePlusLeanSloc)} SLOC | **Tests + Fuzz**: ${fmtNum(testPlusFuzzSloc)} SLOC | **(Tests + Fuzz) / Core TS**: **${ratioStr(snap.byCat)}**`);

  const topCore = [...snap.perFile.entries()]
    .filter(([, v]) => v.cat === "core")
    .sort((a, b) => b[1].sloc - a[1].sloc)
    .slice(0, 10);
  if (topCore.length > 0) {
    lines.push("");
    lines.push("<details><summary>Largest files in <code>tools/src/*.ts</code></summary>");
    lines.push("");
    lines.push("| File | SLOC | Total |");
    lines.push("|---|---:|---:|");
    for (const [p, v] of topCore) {
      lines.push(`| \`${p.replace(/^tools\/src\//, "")}\` | ${fmtNum(v.sloc)} | ${fmtNum(v.total)} |`);
    }
    lines.push("");
    lines.push("</details>");
  }
  return lines.join("\n") + "\n";
}

function formatDeltaMarkdown(baseShort, headShort, baseSnap, headSnap) {
  const lines = [];
  lines.push(`## LoC Delta (\`${baseShort}..${headShort}\`)`);
  lines.push("");
  lines.push("| Category | Files | Δ Files | SLOC | Δ SLOC | Total | Δ Total |");
  lines.push("|---|---:|---:|---:|---:|---:|---:|");
  for (const c of CATEGORIES) {
    const b = baseSnap.byCat[c.key];
    const h = headSnap.byCat[c.key];
    const dFiles = h.files - b.files;
    const dSloc = h.sloc - b.sloc;
    const dTot = h.total - b.total;
    const slocDeltaCell = dSloc === 0 ? "0" : `**${fmtDelta(dSloc)}**`;
    lines.push(`| ${c.label} | ${fmtNum(h.files)} | ${fmtDelta(dFiles)} | ${fmtNum(h.sloc)} | ${slocDeltaCell} | ${fmtNum(h.total)} | ${fmtDelta(dTot)} |`);
  }

  lines.push("");
  lines.push(`- **(Tests + Fuzz) / Core TS**: ${ratioStr(baseSnap.byCat)} → **${ratioStr(headSnap.byCat)}**`);

  const allPaths = new Set([...baseSnap.perFile.keys(), ...headSnap.perFile.keys()]);
  const changedCore = [];
  const changedOther = [];
  for (const p of allPaths) {
    const b = baseSnap.perFile.get(p);
    const h = headSnap.perFile.get(p);
    const bSloc = b?.sloc ?? 0;
    const hSloc = h?.sloc ?? 0;
    const bTot = b?.total ?? 0;
    const hTot = h?.total ?? 0;
    if (bSloc === hSloc && bTot === hTot) continue;
    const cat = h?.cat ?? b.cat;
    const status = !b ? " *(new)*" : !h ? " *(deleted)*" : "";
    const row = { path: p, cat, status, sloc: hSloc, dSloc: hSloc - bSloc, total: hTot, dTot: hTot - bTot };
    if (cat === "core") changedCore.push(row);
    else changedOther.push(row);
  }
  changedCore.sort((a, b) => Math.abs(b.dSloc) - Math.abs(a.dSloc) || Math.abs(b.dTot) - Math.abs(a.dTot));
  changedOther.sort((a, b) => Math.abs(b.dSloc) - Math.abs(a.dSloc) || Math.abs(b.dTot) - Math.abs(a.dTot));

  if (changedCore.length > 0) {
    lines.push("");
    lines.push("### Changed `tools/src/*.ts` files");
    lines.push("");
    lines.push("| File | SLOC | Δ SLOC | Total | Δ Total |");
    lines.push("|---|---:|---:|---:|---:|");
    for (const r of changedCore) {
      lines.push(`| \`${r.path.replace(/^tools\/src\//, "")}\`${r.status} | ${fmtNum(r.sloc)} | **${fmtDelta(r.dSloc)}** | ${fmtNum(r.total)} | ${fmtDelta(r.dTot)} |`);
    }
  } else {
    lines.push("- No changes in `tools/src/*.ts`.");
  }

  if (changedOther.length > 0) {
    lines.push("");
    lines.push(`<details><summary>Other tracked files changed (${changedOther.length})</summary>`);
    lines.push("");
    lines.push("| File | Category | SLOC | Δ SLOC | Total | Δ Total |");
    lines.push("|---|---|---:|---:|---:|---:|");
    for (const r of changedOther.slice(0, 40)) {
      lines.push(`| \`${r.path}\`${r.status} | ${r.cat} | ${fmtNum(r.sloc)} | ${fmtDelta(r.dSloc)} | ${fmtNum(r.total)} | ${fmtDelta(r.dTot)} |`);
    }
    if (changedOther.length > 40) {
      lines.push(`| *…and ${changedOther.length - 40} more* | | | | | |`);
    }
    lines.push("");
    lines.push("</details>");
  }

  return lines.join("\n") + "\n";
}

/** Walk first-parent history incrementally in one `git log` + one batch `cat-file`. */
function computeHistory(headRev) {
  const rawLog = git([
    "log", "--first-parent", "-m", "--root", "--reverse",
    "--raw", "--no-abbrev", "--no-renames",
    "--format=@@%H%x09%cs",
    headRev,
  ]);

  const commits = [];
  let cur = null;
  const oidKinds = new Map();

  for (const line of rawLog.split("\n")) {
    if (!line) continue;
    if (line.startsWith("@@")) {
      const [sha, date] = line.slice(2).split("\t");
      cur = { sha, date, changes: [] };
      commits.push(cur);
      continue;
    }
    if (!cur || !line.startsWith(":")) continue;
    const tab = line.indexOf("\t");
    if (tab === -1) continue;
    const filePath = line.slice(tab + 1);
    const cat = classifyPath(filePath);
    if (!cat) continue;
    const parts = line.slice(1, tab).split(" ");
    const newOid = parts[3];
    const status = parts[4]?.[0];
    cur.changes.push({ path: filePath, cat, newOid, status });
    if (newOid && newOid !== ZERO_OID) {
      oidKinds.set(newOid, cat === "lean" ? "lean" : "ts");
    }
  }

  const blobCounts = countBlobs(oidKinds);
  const tree = new Map(); // path -> { cat, oid }
  const totals = Object.fromEntries(CATEGORIES.map(c => [c.key, { sloc: 0, total: 0 }]));
  const daily = new Map();

  for (const c of commits) {
    for (const ch of c.changes) {
      const prev = tree.get(ch.path);
      if (prev) {
        const [pt, ps] = blobCounts.get(prev.oid) ?? [0, 0];
        totals[prev.cat].total -= pt;
        totals[prev.cat].sloc -= ps;
        tree.delete(ch.path);
      }
      if (ch.status !== "D" && ch.newOid !== ZERO_OID) {
        const [nt, ns] = blobCounts.get(ch.newOid) ?? [0, 0];
        totals[ch.cat].total += nt;
        totals[ch.cat].sloc += ns;
        tree.set(ch.path, { cat: ch.cat, oid: ch.newOid });
      }
    }
    daily.set(c.date, [
      c.date,
      totals.core.sloc, totals.tests.sloc, totals.fuzz.sloc, totals.lean.sloc, totals.examples.sloc,
      totals.core.total, totals.tests.total, totals.fuzz.total, totals.lean.total, totals.examples.total,
    ]);
  }

  const series = [...daily.entries()].sort((a, b) => a[0].localeCompare(b[0])).map(([, row]) => row);
  const topCore = [...tree.entries()]
    .filter(([, v]) => v.cat === "core")
    .map(([p, v]) => {
      const [total, sloc] = blobCounts.get(v.oid) ?? [0, 0];
      return { file: p.replace(/^tools\/src\//, ""), sloc, total };
    })
    .sort((a, b) => b.sloc - a.sloc);

  return { series, topCore, commitCount: commits.length };
}

function renderHtmlChart(headShort, history) {
  const dataJson = JSON.stringify(history.series);
  const topCoreJson = JSON.stringify(history.topCore.slice(0, 15));
  const seriesMeta = JSON.stringify(
    CATEGORIES.map(c => ({ key: c.key, label: c.short, color: c.color, on: c.defaultOn })),
  );

  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>LemmaScript LoC History (${headShort})</title>
<style>
  :root {
    --bg: #ffffff; --card: #f8fafc; --fg: #0f172a; --muted: #64748b;
    --border: #e2e8f0; --accent: #2563eb; --accent-fg: #ffffff;
  }
  @media (prefers-color-scheme: dark) {
    :root {
      --bg: #0b1120; --card: #111827; --fg: #f1f5f9; --muted: #94a3b8;
      --border: #1e293b; --accent: #3b82f6; --accent-fg: #ffffff;
    }
  }
  * { box-sizing: border-box; }
  body { margin: 0; padding: 24px; background: var(--bg); color: var(--fg); font: 14px/1.5 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; }
  .wrap { max-width: 980px; margin: 0 auto; }
  h1 { margin: 0 0 4px; font-size: 20px; }
  .sub { margin: 0 0 18px; color: var(--muted); font-size: 13px; }
  .bar { display: flex; flex-wrap: wrap; gap: 10px; align-items: center; justify-content: space-between; padding-bottom: 12px; border-bottom: 1px solid var(--border); margin-bottom: 12px; }
  .group { display: inline-flex; border: 1px solid var(--border); border-radius: 6px; padding: 2px; background: var(--card); }
  .group button, .pill { border: 0; background: transparent; color: var(--muted); font: 12px/1.4 inherit; padding: 4px 10px; border-radius: 4px; cursor: pointer; }
  .group button.active { background: var(--accent); color: var(--accent-fg); font-weight: 600; }
  .legend { display: flex; flex-wrap: wrap; gap: 6px; }
  .pill { display: inline-flex; align-items: center; gap: 6px; border: 1px solid var(--border); border-radius: 999px; background: var(--card); color: var(--fg); }
  .pill.off { opacity: 0.45; }
  .dot { width: 9px; height: 9px; border-radius: 50%; display: inline-block; }
  #chart-wrap { width: 100%; }
  svg { display: block; width: 100%; overflow: visible; }
  .readout { display: flex; flex-wrap: wrap; justify-content: space-between; gap: 8px 18px; padding-top: 10px; margin-top: 8px; border-top: 1px solid var(--border); font: 12px/1.5 ui-monospace, SFMono-Regular, Menlo, monospace; color: var(--muted); }
  .readout strong { color: var(--fg); }
  table { width: 100%; border-collapse: collapse; margin-top: 24px; font-size: 13px; }
  th, td { text-align: left; padding: 6px 10px; border-bottom: 1px solid var(--border); }
  th:not(:first-child), td:not(:first-child) { text-align: right; font-variant-numeric: tabular-nums; font-family: ui-monospace, SFMono-Regular, Menlo, monospace; }
  th { color: var(--muted); font-weight: 600; }
</style>
</head>
<body>
<div class="wrap">
  <h1>LemmaScript LoC Over Time</h1>
  <p class="sub">Generated locally at <code>${headShort}</code> across ${history.commitCount} first-parent commits (${history.series.length} active days).</p>
  <div class="bar">
    <div style="display:flex;gap:8px;flex-wrap:wrap">
      <div class="group"><button id="btn-sloc" class="active">SLOC</button><button id="btn-tot">Total</button></div>
      <div class="group"><button id="btn-line" class="active">Lines</button><button id="btn-stack">Stacked</button></div>
    </div>
    <div id="legend" class="legend"></div>
  </div>
  <div id="chart-wrap"><svg id="chart" height="320"></svg></div>
  <div id="readout" class="readout"></div>
  <table>
    <thead><tr><th>Largest files in <code>tools/src/*.ts</code></th><th>SLOC</th><th>Total lines</th></tr></thead>
    <tbody id="top-files"></tbody>
  </table>
</div>
<script>
const RAW = ${dataJson};
const TOP_CORE = ${topCoreJson};
const SERIES = ${seriesMeta};
const DATA = RAW.map(r => ({
  date: r[0], t: Date.parse(r[0] + "T00:00:00Z"),
  sloc: { core: r[1], tests: r[2], fuzz: r[3], lean: r[4], examples: r[5] },
  tot:  { core: r[6], tests: r[7], fuzz: r[8], lean: r[9], examples: r[10] },
}));
const state = { metric: "sloc", mode: "line", hoverIdx: DATA.length - 1, hovering: false };
const svg = document.getElementById("chart");
const wrap = document.getElementById("chart-wrap");
const legendEl = document.getElementById("legend");
const readoutEl = document.getElementById("readout");
const NS = "http://www.w3.org/2000/svg";
const el = (t, a, txt) => { const n = document.createElementNS(NS, t); for (const [k, v] of Object.entries(a || {})) n.setAttribute(k, String(v)); if (txt !== undefined) n.textContent = txt; return n; };
const fmt = n => n.toLocaleString("en-US");
const fmtK = n => n === 0 ? "0" : n >= 1000 ? (n % 1000 === 0 ? n / 1000 : (n / 1000).toFixed(1)) + "k" : String(n);

document.getElementById("top-files").innerHTML = TOP_CORE.map(f =>
  \`<tr><td><code>\${f.file}</code></td><td>\${fmt(f.sloc)}</td><td>\${fmt(f.total)}</td></tr>\`
).join("");

function renderLegend() {
  legendEl.innerHTML = "";
  for (const s of SERIES) {
    const b = document.createElement("button");
    b.className = "pill" + (s.on ? "" : " off");
    b.innerHTML = \`<span class="dot" style="background:\${s.color}"></span>\${s.label}\`;
    b.onclick = () => { if (s.on && SERIES.filter(x => x.on).length === 1) return; s.on = !s.on; renderLegend(); renderChart(); };
    legendEl.appendChild(b);
  }
}

function renderReadout(idx) {
  const d = DATA[idx], v = d[state.metric], active = SERIES.filter(s => s.on);
  const sum = active.reduce((a, s) => a + v[s.key], 0);
  const ratio = v.core > 0 ? ((v.tests + v.fuzz) / v.core).toFixed(2) + "×" : "—";
  readoutEl.innerHTML =
    \`<div><strong>\${d.date}</strong> &nbsp; \` +
    active.map(s => \`<span style="margin-right:10px"><span class="dot" style="background:\${s.color};margin-right:4px"></span><strong>\${s.label}: \${fmt(v[s.key])}</strong></span>\`).join("") +
    \`</div><div>Shown: <strong>\${fmt(sum)}</strong> | (Tests+Fuzz)/Core: <strong>\${ratio}</strong></div>\`;
}

let layout = null;
function renderChart() {
  const w = Math.max(320, Math.floor(wrap.clientWidth)), h = 320;
  const pad = { top: 16, right: 16, bottom: 28, left: 46 };
  const pw = w - pad.left - pad.right, ph = h - pad.top - pad.bottom;
  svg.setAttribute("width", w); svg.setAttribute("height", h); svg.setAttribute("viewBox", \`0 0 \${w} \${h}\`);
  svg.innerHTML = "";
  const active = SERIES.filter(s => s.on);
  const minT = DATA[0].t, maxT = Math.max(minT + 86400000, DATA[DATA.length - 1].t);
  const xOf = t => pad.left + ((t - minT) / (maxT - minT)) * pw;
  let rawMax = 0;
  for (const d of DATA) {
    if (state.mode === "stack") rawMax = Math.max(rawMax, active.reduce((a, s) => a + d[state.metric][s.key], 0));
    else for (const s of active) rawMax = Math.max(rawMax, d[state.metric][s.key]);
  }
  const step = rawMax <= 15000 ? 5000 : 10000;
  const yMax = Math.max(1000, Math.ceil(rawMax / step) * step);
  const yOf = v => pad.top + ph - (v / yMax) * ph;

  for (let i = 0; i <= 4; i++) {
    const v = (yMax / 4) * i, y = Math.round(yOf(v)) + 0.5;
    svg.appendChild(el("line", { x1: pad.left, x2: w - pad.right, y1: y, y2: y, stroke: "var(--border)", "stroke-dasharray": i ? "3 3" : "" }));
    svg.appendChild(el("text", { x: pad.left - 8, y: y + 4, "text-anchor": "end", "font-size": 12, fill: "var(--muted)" }, fmtK(v)));
  }

  const startD = new Date(minT), endD = new Date(maxT);
  const cur = new Date(Date.UTC(startD.getUTCFullYear(), startD.getUTCMonth() + 1, 1));
  const ticks = [];
  while (cur.getTime() <= endD.getTime()) {
    ticks.push([cur.getTime(), cur.toLocaleString("en-US", { month: "short", timeZone: "UTC" }) + (cur.getUTCMonth() === 0 ? " " + cur.getUTCFullYear() : "")]);
    cur.setUTCMonth(cur.getUTCMonth() + 1);
  }
  const stride = Math.max(1, Math.ceil(ticks.length / Math.max(4, Math.floor(pw / 60))));
  ticks.forEach(([t, lbl], idx) => {
    if (idx % stride !== 0) return;
    const x = xOf(t);
    svg.appendChild(el("line", { x1: x, x2: x, y1: pad.top + ph, y2: pad.top + ph + 4, stroke: "var(--border)" }));
    svg.appendChild(el("text", { x, y: pad.top + ph + 18, "text-anchor": "middle", "font-size": 12, fill: "var(--muted)" }, lbl));
  });

  const pts = {};
  if (state.mode === "stack") {
    const base = new Array(DATA.length).fill(0);
    for (const s of active) {
      const top = DATA.map((d, i) => base[i] + d[state.metric][s.key]);
      pts[s.key] = top;
      const topD = DATA.map((d, i) => \`\${i ? "L" : "M"}\${xOf(d.t).toFixed(1)},\${yOf(top[i]).toFixed(1)}\`).join(" ");
      const botD = DATA.map((d, i) => { const j = DATA.length - 1 - i; return \`L\${xOf(DATA[j].t).toFixed(1)},\${yOf(base[j]).toFixed(1)}\`; }).join(" ");
      svg.appendChild(el("path", { d: \`\${topD} \${botD} Z\`, fill: s.color, "fill-opacity": 0.22 }));
      svg.appendChild(el("path", { d: topD, fill: "none", stroke: s.color, "stroke-width": 2 }));
      for (let i = 0; i < DATA.length; i++) base[i] = top[i];
    }
  } else {
    for (const s of active) {
      const vals = DATA.map(d => d[state.metric][s.key]);
      pts[s.key] = vals;
      const dStr = DATA.map((d, i) => \`\${i ? "L" : "M"}\${xOf(d.t).toFixed(1)},\${yOf(vals[i]).toFixed(1)}\`).join(" ");
      svg.appendChild(el("path", { d: dStr, fill: "none", stroke: s.color, "stroke-width": 2.2, "stroke-linejoin": "round" }));
    }
  }

  const hoverG = el("g");
  svg.appendChild(hoverG);
  const hit = el("rect", { x: pad.left, y: pad.top, width: pw, height: ph, fill: "transparent", cursor: "crosshair" });
  svg.appendChild(hit);
  layout = { pad, ph, xOf, yOf, active, pts, hoverG };
  drawHover();
  const move = cx => {
    const px = cx - svg.getBoundingClientRect().left;
    let best = 0, dist = Infinity;
    for (let i = 0; i < DATA.length; i++) { const d = Math.abs(xOf(DATA[i].t) - px); if (d < dist) { dist = d; best = i; } }
    state.hovering = true; state.hoverIdx = best; drawHover();
  };
  hit.onpointermove = e => move(e.clientX);
  hit.onpointerdown = e => move(e.clientX);
  hit.onpointerleave = () => { state.hovering = false; state.hoverIdx = DATA.length - 1; drawHover(); };
}

function drawHover() {
  if (!layout) return;
  const { pad, ph, xOf, yOf, active, pts, hoverG } = layout;
  hoverG.innerHTML = "";
  const idx = state.hoverIdx, x = xOf(DATA[idx].t);
  if (state.hovering) hoverG.appendChild(el("line", { x1: x, x2: x, y1: pad.top, y2: pad.top + ph, stroke: "var(--muted)", "stroke-opacity": 0.6 }));
  for (const s of active) hoverG.appendChild(el("circle", { cx: x, cy: yOf(pts[s.key][idx]), r: state.hovering ? 4 : 3, fill: s.color, stroke: "var(--bg)", "stroke-width": 1.5 }));
  renderReadout(idx);
}

const bindToggle = (idA, idB, field, valA, valB) => {
  const a = document.getElementById(idA), b = document.getElementById(idB);
  a.onclick = () => { state[field] = valA; a.classList.add("active"); b.classList.remove("active"); renderChart(); };
  b.onclick = () => { state[field] = valB; b.classList.add("active"); a.classList.remove("active"); renderChart(); };
};
bindToggle("btn-sloc", "btn-tot", "metric", "sloc", "tot");
bindToggle("btn-line", "btn-stack", "mode", "line", "stack");
renderLegend(); renderChart();
new ResizeObserver(renderChart).observe(wrap);
</script>
</body>
</html>
`;
}

function formatDeltaTitle(baseSnap, headSnap) {
  const parts = [];
  const dCore = headSnap.byCat.core.sloc - baseSnap.byCat.core.sloc;
  const dTests = headSnap.byCat.tests.sloc - baseSnap.byCat.tests.sloc;
  const dFuzz = headSnap.byCat.fuzz.sloc - baseSnap.byCat.fuzz.sloc;
  const dLean = headSnap.byCat.lean.sloc - baseSnap.byCat.lean.sloc;
  const dEx = headSnap.byCat.examples.sloc - baseSnap.byCat.examples.sloc;

  const anyChange = dCore !== 0 || dTests !== 0 || dFuzz !== 0 || dLean !== 0 || dEx !== 0;
  const beforeRatio = ratioStr(baseSnap.byCat);
  const afterRatio = ratioStr(headSnap.byCat);
  const ratioPart = beforeRatio === afterRatio ? `Ratio ${afterRatio}` : `Ratio ${beforeRatio} → ${afterRatio}`;

  if (!anyChange) {
    const tf = headSnap.byCat.tests.sloc + headSnap.byCat.fuzz.sloc;
    return `No tracked LoC change · Core TS ${fmtNum(headSnap.byCat.core.sloc)} · Tests+Fuzz ${fmtNum(tf)} (${afterRatio})`;
  }

  parts.push(`Core TS ${fmtDelta(dCore)} (${fmtNum(headSnap.byCat.core.sloc)})`);
  if (dTests !== 0) parts.push(`Tests ${fmtDelta(dTests)} (${fmtNum(headSnap.byCat.tests.sloc)})`);
  if (dFuzz !== 0) parts.push(`Fuzz ${fmtDelta(dFuzz)}`);
  if (dLean !== 0) parts.push(`Lean ${fmtDelta(dLean)}`);
  if (dEx !== 0) parts.push(`Examples ${fmtDelta(dEx)}`);
  parts.push(ratioPart);
  return parts.join(" · ");
}

function formatSnapshotTitle(snap) {
  const tf = snap.byCat.tests.sloc + snap.byCat.fuzz.sloc;
  return `Core TS ${fmtNum(snap.byCat.core.sloc)} SLOC · Tests+Fuzz ${fmtNum(tf)} (${ratioStr(snap.byCat)})`;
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
      conclusion: "success",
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
  const headShort = git(["rev-parse", "--short", opts.head]).trim();

  if (opts.chart) {
    const history = computeHistory(opts.head);
    const html = renderHtmlChart(headShort, history);
    writeFileSync(opts.chart, html, "utf8");
    console.log(`Wrote ${opts.chart} (${history.series.length} active days across ${history.commitCount} first-parent commits).`);
    return;
  }

  const headFiles = snapshotTree(opts.head);
  const oidKinds = new Map();
  for (const info of headFiles.values()) oidKinds.set(info.oid, info.lang);

  let title;
  let markdown;
  let jsonPayload;

  if (opts.base) {
    const baseShort = git(["rev-parse", "--short", opts.base]).trim();
    const baseFiles = snapshotTree(opts.base);
    for (const info of baseFiles.values()) oidKinds.set(info.oid, info.lang);
    const blobCounts = countBlobs(oidKinds);
    const baseSnap = summarizeSnapshot(baseFiles, blobCounts);
    const headSnap = summarizeSnapshot(headFiles, blobCounts);
    title = formatDeltaTitle(baseSnap, headSnap);
    markdown = formatDeltaMarkdown(baseShort, headShort, baseSnap, headSnap);
    jsonPayload = { base: baseShort, head: headShort, title, before: baseSnap.byCat, after: headSnap.byCat };
  } else {
    const blobCounts = countBlobs(oidKinds);
    const headSnap = summarizeSnapshot(headFiles, blobCounts);
    title = formatSnapshotTitle(headSnap);
    markdown = formatSnapshotMarkdown(opts.head, headShort, headSnap);
    jsonPayload = { head: headShort, title, categories: headSnap.byCat };
  }

  if (opts.githubCheck) {
    await publishCheckRun(title, markdown);
  }

  if (opts.json) {
    console.log(JSON.stringify(jsonPayload, null, 2));
  } else {
    process.stdout.write(markdown);
  }
}

await main();
