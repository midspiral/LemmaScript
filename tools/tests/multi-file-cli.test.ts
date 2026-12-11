import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const cli = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));

const tsconfig = JSON.stringify({ compilerOptions: { strict: true, types: [] }, include: ["*.ts"] });
const events = "export interface EventMap { start: number; stop: number; }\n";
const augmentation = 'import "./events";\ndeclare module "./events" { interface EventMap { pause: number; } }\n';

const sourceWithAugmentation = `import type { EventMap } from "./events";
type EventName = keyof EventMap;
export function supported(event: EventName): boolean {
  //@ verify
  //@ ensures \\result
  return event === "start" || event === "stop";
}
`;

const clampSource = `export function clamp(x: number, lo: number, hi: number): number {
  //@ requires lo <= hi
  //@ ensures \\result >= lo && \\result <= hi
  if (x < lo) return lo;
  if (x > hi) return hi;
  return x;
}
`;

const loopSource = `export function sumTo(n: number): number {
  //@ requires n >= 0
  //@ ensures \\result >= 0
  let total = 0;
  let i = 0;
  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ invariant total >= 0
    total = total + i;
    i = i + 1;
  }
  return total;
}
`;

const nestedSource = `type EventName = keyof EventMap;
export function supported(event: EventName): boolean {
  return event === "pause";
}
`;

interface JsonlRecord {
  file: string;
  ok: boolean;
  exitCode: number;
  result?: unknown;
  error?: string;
}

function withFiles(files: Record<string, string>, fn: (dir: string) => void) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-multi-file-")));
  try {
    for (const [name, text] of Object.entries(files)) {
      const target = join(dir, name);
      mkdirSync(dirname(target), { recursive: true });
      writeFileSync(target, text);
    }
    fn(dir);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

function runCli(dir: string, args: string[]) {
  const result = spawnSync(process.execPath, [cli, ...args], {
    cwd: dir,
    env: { ...process.env, LSC_RUN_LOG: "false" },
    encoding: "utf8",
    timeout: 30_000,
  });
  assert.ifError(result.error);
  return result;
}

function parseJsonl(stdout: string): JsonlRecord[] {
  const trimmed = stdout.trimEnd();
  if (!trimmed) return [];
  return trimmed.split("\n").map(line => JSON.parse(line) as JsonlRecord);
}

test("extract --jsonl matches single-file runs byte-for-byte across shared and nested tsconfigs", () => {
  withFiles({
    "tsconfig.json": tsconfig,
    "events.ts": events,
    "extra-events.d.ts": augmentation,
    "source.ts": sourceWithAugmentation,
    "clamp.ts": clampSource,
    "nested/tsconfig.json": tsconfig,
    "nested/globals.d.ts": "interface EventMap { pause: number; resume: number; }\n",
    "nested/source.ts": nestedSource,
  }, dir => {
    const entries = ["source.ts", "clamp.ts", "nested/source.ts"];
    const expected = new Map<string, string>();
    for (const entry of entries) {
      const single = runCli(dir, ["extract", entry]);
      assert.equal(single.status, 0, single.stderr);
      expected.set(entry, single.stdout);
    }

    // Multi-file --jsonl
    const multi = runCli(dir, ["extract", "--jsonl", ...entries]);
    assert.equal(multi.status, 0, multi.stderr);
    const records = parseJsonl(multi.stdout);
    assert.equal(records.length, entries.length);
    for (let i = 0; i < entries.length; i++) {
      assert.equal(records[i].file, entries[i]);
      assert.equal(records[i].ok, true);
      assert.equal(records[i].exitCode, 0);
      assert.equal(JSON.stringify(records[i].result, null, 2) + "\n", expected.get(entries[i]));
    }

    // Single-file --jsonl uses the same envelope shape
    const one = runCli(dir, ["extract", "--jsonl", "clamp.ts"]);
    assert.equal(one.status, 0, one.stderr);
    const oneRecords = parseJsonl(one.stdout);
    assert.equal(oneRecords.length, 1);
    assert.deepEqual(oneRecords[0], records[1]);
  });
});

for (const extraFlags of [[], ["--bodies"], ["--axioms"], ["--bodies", "--axioms"]]) {
  test(`info --typed --jsonl ${extraFlags.join(" ")} matches single-file runs byte-for-byte`, () => {
    withFiles({
      "tsconfig.json": tsconfig,
      "events.ts": events,
      "extra-events.d.ts": augmentation,
      "source.ts": sourceWithAugmentation,
      "clamp.ts": clampSource,
      "leanOnly.ts": "//@ backend lean\n" + clampSource,
    }, dir => {
      const entries = ["source.ts", "clamp.ts", "leanOnly.ts"];
      const expected = new Map<string, string>();
      for (const entry of entries) {
        const single = runCli(dir, ["info", "--typed", ...extraFlags, entry]);
        assert.equal(single.status, 0, single.stderr);
        expected.set(entry, single.stdout);
      }

      const multi = runCli(dir, ["info", "--typed", ...extraFlags, "--jsonl", ...entries]);
      assert.equal(multi.status, 0, multi.stderr);
      const records = parseJsonl(multi.stdout);
      assert.equal(records.length, entries.length);
      for (let i = 0; i < entries.length; i++) {
        assert.equal(records[i].file, entries[i]);
        assert.equal(records[i].ok, true);
        assert.equal(records[i].exitCode, 0);
        assert.equal(JSON.stringify(records[i].result, null, 2) + "\n", expected.get(entries[i]));
      }
    });
  });
}

for (const backend of ["dafny", "lean"] as const) {
  test(`gen --jsonl (--backend=${backend}) matches single-file artifacts byte-for-byte and handles backend skips`, () => {
    const otherBackend = backend === "dafny" ? "lean" : "dafny";
    const files = {
      "tsconfig.json": tsconfig,
      "events.ts": events,
      "extra-events.d.ts": augmentation,
      "source.ts": sourceWithAugmentation,
      "clamp.ts": clampSource,
      "loop.ts": loopSource,
      "skipped.ts": `//@ backend ${otherBackend}\n` + clampSource,
    };
    const entries = ["source.ts", "clamp.ts", "loop.ts", "skipped.ts"];
    const extensions = backend === "dafny" ? [".dfy.gen", ".dfy"] : [".types.lean", ".def.lean"];

    const expected = new Map<string, string>();
    withFiles(files, dir => {
      for (const entry of entries) {
        const single = runCli(dir, ["gen", `--backend=${backend}`, entry]);
        assert.equal(single.status, 0, single.stderr);
        for (const ext of extensions) {
          const artifact = join(dir, entry.replace(/\.ts$/, ext));
          if (existsSync(artifact)) expected.set(entry.replace(/\.ts$/, ext), readFileSync(artifact, "utf8"));
        }
      }
    });

    withFiles(files, dir => {
      const multi = runCli(dir, ["gen", `--backend=${backend}`, "--jsonl", ...entries]);
      assert.equal(multi.status, 0, multi.stderr);
      const records = parseJsonl(multi.stdout);
      assert.equal(records.length, entries.length);

      for (let i = 0; i < 3; i++) {
        const rec = records[i];
        assert.equal(rec.file, entries[i]);
        assert.equal(rec.ok, true);
        assert.equal(rec.exitCode, 0);
        const res = rec.result as { skipped: boolean; generated: string[]; created: string[] };
        assert.equal(res.skipped, false);
        assert.ok(res.generated.length > 0);
        if (backend === "dafny") {
          assert.equal(res.created.length, 1);
        }
      }

      const skippedRec = records[3];
      assert.equal(skippedRec.file, "skipped.ts");
      assert.equal(skippedRec.ok, true);
      assert.equal(skippedRec.exitCode, 0);
      assert.deepEqual(skippedRec.result, {
        skipped: true,
        backendDirective: otherBackend,
        generated: [],
        created: [],
      });

      for (const [rel, text] of expected) {
        assert.equal(readFileSync(join(dir, rel), "utf8"), text, rel);
      }
      for (const ext of extensions) {
        assert.equal(existsSync(join(dir, `skipped${ext}`)), false);
      }

      // On a second Dafny gen run, .dfy already exists so created is empty.
      if (backend === "dafny") {
        const rerun = runCli(dir, ["gen", "--backend=dafny", "--jsonl", "clamp.ts"]);
        assert.equal(rerun.status, 0, rerun.stderr);
        const [rec] = parseJsonl(rerun.stdout);
        const res = rec.result as { skipped: boolean; generated: string[]; created: string[] };
        assert.equal(res.skipped, false);
        assert.equal(res.generated.length, 1);
        assert.deepEqual(res.created, []);
      }
    });
  });
}

test("multi-file --jsonl continues past failures and isolates state across errors", () => {
  const badOption = "//@ option bogus-option true\n" + clampSource;
  const utf16File = "//@ option string-semantics javascript-utf16\nexport function size(s: string): number { return s.length; }\n";
  const badExtract = `export function broken(x: number): number {
  //@ requires x >
  return x;
}
`;
  const files = {
    "tsconfig.json": tsconfig,
    "events.ts": events,
    "extra-events.d.ts": augmentation,
    "badOption.ts": badOption,
    "utf16.ts": utf16File,
    "badExtract.ts": badExtract,
    "source.ts": sourceWithAugmentation,
    "loop.ts": loopSource,
  };

  withFiles(files, dir => {
    // Capture clean single-file baselines for the valid files.
    const expectedExtract = runCli(dir, ["extract", "loop.ts"]);
    assert.equal(expectedExtract.status, 0, expectedExtract.stderr);
    const expectedInfo = runCli(dir, ["info", "--typed", "source.ts"]);
    assert.equal(expectedInfo.status, 0, expectedInfo.stderr);

    // 1. extract --jsonl with missing + bad option + valid file
    const extRes = runCli(dir, ["extract", "--jsonl", "missing.ts", "badOption.ts", "loop.ts"]);
    assert.equal(extRes.status, 1);
    const extRecs = parseJsonl(extRes.stdout);
    assert.equal(extRecs.length, 3);
    assert.equal(extRecs[0].file, "missing.ts");
    assert.equal(extRecs[0].ok, false);
    assert.equal(extRecs[0].exitCode, 1);
    assert.match(extRecs[0].error ?? "", /File not found/);
    assert.equal(extRecs[1].file, "badOption.ts");
    assert.equal(extRecs[1].ok, false);
    assert.equal(extRecs[1].exitCode, 1);
    assert.ok((extRecs[1].error ?? "").length > 0);
    assert.equal(extRecs[2].file, "loop.ts");
    assert.equal(extRecs[2].ok, true);
    assert.equal(extRecs[2].exitCode, 0);
    assert.equal(JSON.stringify(extRecs[2].result, null, 2) + "\n", expectedExtract.stdout);

    // 2. info --typed --jsonl with resolve failure + valid file
    const infoRes = runCli(dir, ["info", "--typed", "--jsonl", "badExtract.ts", "missing.ts", "source.ts"]);
    assert.equal(infoRes.status, 1);
    const infoRecs = parseJsonl(infoRes.stdout);
    assert.equal(infoRecs.length, 3);
    assert.equal(infoRecs[0].ok, false);
    assert.equal(infoRecs[1].ok, false);
    assert.equal(infoRecs[2].ok, true);
    assert.equal(JSON.stringify(infoRecs[2].result, null, 2) + "\n", expectedInfo.stdout);

    // 3. Lean gen --jsonl with javascript-utf16 failure + missing + valid file
    const leanRes = runCli(dir, ["gen", "--backend=lean", "--jsonl", "utf16.ts", "missing.ts", "loop.ts"]);
    assert.equal(leanRes.status, 1);
    const leanRecs = parseJsonl(leanRes.stdout);
    assert.equal(leanRecs.length, 3);
    assert.equal(leanRecs[0].ok, false);
    assert.match(leanRecs[0].error ?? "", /javascript-utf16/);
    assert.equal(leanRecs[1].ok, false);
    assert.equal(leanRecs[2].ok, true);
    assert.equal(existsSync(join(dir, "loop.def.lean")), true);
  });
});

test("plain multi-file lsc gen shares project, continues past errors, and exits 1 if any fail", () => {
  withFiles({
    "tsconfig.json": tsconfig,
    "clamp.ts": clampSource,
    "loop.ts": loopSource,
  }, dir => {
    const res = runCli(dir, ["gen", "--backend=dafny", "clamp.ts", "missing.ts", "loop.ts"]);
    assert.equal(res.status, 1);
    assert.match(res.stderr, /missing\.ts/);
    assert.equal(existsSync(join(dir, "clamp.dfy.gen")), true);
    assert.equal(existsSync(join(dir, "loop.dfy.gen")), true);
  });
});

test("rejects extra positional arguments and invalid --jsonl combinations instead of ignoring them", () => {
  withFiles({
    "a.ts": clampSource,
    "b.ts": loopSource,
  }, dir => {
    // Previously `lsc extract a.ts b.ts` silently ignored b.ts and exited 0.
    const extMulti = runCli(dir, ["extract", "a.ts", "b.ts"]);
    assert.equal(extMulti.status, 1);
    assert.equal(extMulti.stdout, "");
    assert.match(extMulti.stderr, /require --jsonl/);

    const infoTypedMulti = runCli(dir, ["info", "--typed", "a.ts", "b.ts"]);
    assert.equal(infoTypedMulti.status, 1);
    assert.equal(infoTypedMulti.stdout, "");
    assert.match(infoTypedMulti.stderr, /require --jsonl/);

    for (const args of [
      ["check", "a.ts", "b.ts"],
      ["gen-check", "a.ts", "b.ts"],
      ["regen", "a.ts", "b.ts"],
      ["info", "a.ts", "b.ts"],
      ["config", "a.ts", "b.ts"],
    ]) {
      const res = runCli(dir, args);
      assert.equal(res.status, 1, args.join(" "));
      assert.equal(res.stdout, "");
      assert.match(res.stderr, /Too many file arguments/);
    }

    for (const args of [
      ["check", "--jsonl", "a.ts"],
      ["gen-check", "--jsonl", "a.ts"],
      ["regen", "--jsonl", "a.ts"],
      ["info", "--jsonl", "a.ts"],
      ["config", "--jsonl", "a.ts"],
    ]) {
      const res = runCli(dir, args);
      assert.equal(res.status, 1, args.join(" "));
      assert.equal(res.stdout, "");
      assert.match(res.stderr, /--jsonl is only valid/);
    }

    for (const args of [
      ["extract", "--jsonl"],
      ["info", "--typed", "--jsonl"],
      ["gen", "--jsonl"],
    ]) {
      const res = runCli(dir, args);
      assert.equal(res.status, 1, args.join(" "));
      assert.equal(res.stdout, "");
      assert.match(res.stderr, /--jsonl requires one or more file arguments/);
    }
  });
});

test("multi-file gen preserves keyof and computed string-union constructor order across gen-check", () => {
  const aSource = `export type Side = "west" | "east";
export function isWest(s: Side): boolean {
  return s === "west";
}
`;
  const bSource = `interface Compass { east: number; west: number; }
export type Other = keyof Compass;
export function isEast(d: Other): boolean {
  return d === "east";
}
`;
  const cSource = `const DIRS = ["east", "west"] as const;
export type TupleDir = (typeof DIRS)[number];
export type Filtered = Exclude<"west" | "east" | "north", "north">;
export function check(a: TupleDir, b: Filtered): boolean {
  return a === "east" && b === "east";
}
`;
  const files = {
    "tsconfig.json": tsconfig,
    "a.ts": aSource,
    "b.ts": bSource,
    "c.ts": cSource,
  };

  let singleB = "";
  let singleC = "";
  withFiles(files, dir => {
    assert.equal(runCli(dir, ["gen", "b.ts"]).status, 0);
    assert.equal(runCli(dir, ["gen", "c.ts"]).status, 0);
    singleB = readFileSync(join(dir, "b.dfy.gen"), "utf8");
    singleC = readFileSync(join(dir, "c.dfy.gen"), "utf8");
  });

  assert.match(singleB, /datatype Other = east \| west/);
  assert.match(singleC, /datatype TupleDir = east \| west/);
  assert.match(singleC, /datatype Filtered = east \| west/);

  withFiles(files, dir => {
    const multi = runCli(dir, ["gen", "--jsonl", "a.ts", "b.ts", "c.ts"]);
    assert.equal(multi.status, 0, multi.stderr);
    const records = parseJsonl(multi.stdout);
    assert.equal(records.length, 3);
    assert.ok(records.every(r => r.ok && r.exitCode === 0));

    assert.equal(readFileSync(join(dir, "b.dfy.gen"), "utf8"), singleB);
    assert.equal(readFileSync(join(dir, "c.dfy.gen"), "utf8"), singleC);

    // Single-file gen-check immediately after multi-file gen must pass.
    const checkB = runCli(dir, ["gen-check", "b.ts"]);
    assert.equal(checkB.status, 0, checkB.stdout + checkB.stderr);
    const checkC = runCli(dir, ["gen-check", "c.ts"]);
    assert.equal(checkC.status, 0, checkC.stdout + checkC.stderr);
  });
});

test("multi-file gen matches single-file full output for keyof Record/mapped types and shared tagged-interface unions", () => {
  const sharedTypes = `export interface East { kind: "east"; e: number; }
export interface West { kind: "west"; w: number; }
`;
  const aSource = `import type { East, West } from "./types";
export type Side = "west" | "east";
export type A = West | East;
export function fromA(s: Side, a: A): number {
  if (s === "west") return a.kind === "west" ? a.w : a.e;
  return 0;
}
`;
  const bRecordKeySource = `interface Compass { east: number; west: number; north: number; }
type CustomMap<K extends string> = { [P in K]: number };
export type Key = keyof Record<"east" | "west", number>;
export type PickKey = keyof Pick<Compass, "east" | "west">;
export type OmitKey = keyof Omit<Compass, "north">;
export type MappedKey = keyof CustomMap<"east" | "west">;
export function isEast(k: Key, p: PickKey, o: OmitKey, m: MappedKey): boolean {
  return k === "east" && p === "east" && o === "east" && m === "east";
}
`;
  const bUnionSource = `import type { East, West } from "./types";
export type B = East | West;
export function score(x: B): number {
  if (x.kind === "east") return x.e;
  return x.w;
}
`;
  const files = {
    "tsconfig.json": tsconfig,
    "types.ts": sharedTypes,
    "a.ts": aSource,
    "b-record.ts": bRecordKeySource,
    "b-union.ts": bUnionSource,
  };

  for (const backend of ["dafny", "lean"] as const) {
    const extensions = backend === "dafny" ? [".dfy.gen", ".dfy"] : [".types.lean", ".def.lean"];
    const expected = new Map<string, string>();
    withFiles(files, dir => {
      for (const entry of ["b-record.ts", "b-union.ts"]) {
        const single = runCli(dir, ["gen", `--backend=${backend}`, entry]);
        assert.equal(single.status, 0, single.stderr);
        for (const ext of extensions) {
          const rel = entry.replace(/\.ts$/, ext);
          const full = join(dir, rel);
          if (existsSync(full)) expected.set(rel, readFileSync(full, "utf8"));
        }
      }
    });

    if (backend === "dafny") {
      assert.match(expected.get("b-record.dfy.gen")!, /datatype Key = east \| west/);
      assert.match(expected.get("b-record.dfy.gen")!, /datatype PickKey = east \| west/);
      assert.match(expected.get("b-union.dfy.gen")!, /datatype B = east\(e: int\) \| west\(w: int\)/);
      const unionGen = expected.get("b-union.dfy.gen")!;
      assert.ok(unionGen.indexOf("datatype East =") < unionGen.indexOf("datatype West ="), unionGen);
    }

    withFiles(files, dir => {
      const multi = runCli(dir, ["gen", `--backend=${backend}`, "--jsonl", "a.ts", "b-record.ts", "b-union.ts"]);
      assert.equal(multi.status, 0, multi.stderr);
      const records = parseJsonl(multi.stdout);
      assert.equal(records.length, 3);
      assert.ok(records.every(r => r.ok && r.exitCode === 0));

      // Full generated-file parity (not just the union constructor line).
      for (const [rel, text] of expected) {
        assert.equal(readFileSync(join(dir, rel), "utf8"), text, `${backend}: ${rel}`);
      }

      if (backend === "dafny") {
        for (const entry of ["b-record.ts", "b-union.ts"]) {
          const check = runCli(dir, ["gen-check", entry]);
          assert.equal(check.status, 0, `${entry}: ${check.stdout}${check.stderr}`);
        }
      }
    });
  }
});

test("multi-file gen matches single-file full output for dual-tag discriminants, generic Exclude unions, and interfaces extending Record", () => {
  const sharedTypes = `export interface DualEast { kind: "east"; role: "left"; e: number; }
export interface DualWest { role: "right"; kind: "west"; w: number; }
export interface ISide<K extends string> { kind: K; v: number; }
export type TSide<K extends string> = { kind: K; v: number };
`;
  const aSource = `import type { DualEast, DualWest, ISide, TSide } from "./types";
export type RevStr = "west" | "east";
export type RevDual = DualWest | DualEast;
export type RevISide = ISide<"west"> | ISide<"east">;
export type RevTSide = TSide<"west"> | TSide<"east">;
export function fromA(s: RevStr, d: RevDual, i: RevISide, t: RevTSide): number {
  if (s === "west") return (d.role === "right" ? d.w : d.e) + i.v + t.v;
  return 0;
}
`;
  const bDiscSource = `import type { DualEast, DualWest } from "./types";
export type B = DualEast | DualWest;
export function score(x: B): number {
  if (x.kind === "west") return x.w;
  return x.e;
}
`;
  const bGenericSource = `import type { ISide, TSide } from "./types";
export type U1 = Exclude<ISide<"east"> | ISide<"west"> | undefined, undefined>;
export type U2 = Exclude<TSide<"east"> | TSide<"west"> | undefined, undefined>;
export function sum(a: U1, b: U2): number {
  return (a.kind === "east" ? a.v : 0) + (b.kind === "east" ? b.v : 0);
}
`;
  const bExtendsSource = `export interface Compass extends Record<"east" | "west", number> {}
export interface LabeledCompass extends Record<"east" | "west", number> { label: string; }
export function total(c: Compass, l: LabeledCompass): number {
  return c.east + c.west + l.east + l.west;
}
`;
  const files = {
    "tsconfig.json": tsconfig,
    "types.ts": sharedTypes,
    "a.ts": aSource,
    "b-disc.ts": bDiscSource,
    "b-generic.ts": bGenericSource,
    "b-extends.ts": bExtendsSource,
  };
  const targets = ["b-disc.ts", "b-generic.ts", "b-extends.ts"];

  for (const backend of ["dafny", "lean"] as const) {
    const extensions = backend === "dafny" ? [".dfy.gen", ".dfy"] : [".types.lean", ".def.lean"];
    const expected = new Map<string, string>();
    withFiles(files, dir => {
      for (const entry of targets) {
        const single = runCli(dir, ["gen", `--backend=${backend}`, entry]);
        assert.equal(single.status, 0, single.stderr);
        for (const ext of extensions) {
          const rel = entry.replace(/\.ts$/, ext);
          const full = join(dir, rel);
          if (existsSync(full)) expected.set(rel, readFileSync(full, "utf8"));
        }
      }
    });

    if (backend === "dafny") {
      assert.match(expected.get("b-disc.dfy.gen")!, /datatype B = east\([^)]*\) \| west\([^)]*\)/);
      assert.match(expected.get("b-generic.dfy.gen")!, /datatype U1 = east\(v: int\) \| west\(v: int\)/);
      assert.match(expected.get("b-generic.dfy.gen")!, /datatype U2 = east\(v: int\) \| west\(v: int\)/);
      assert.match(expected.get("b-extends.dfy.gen")!, /datatype Compass = Compass\(east: int, west: int\)/);
      assert.match(expected.get("b-extends.dfy.gen")!, /datatype LabeledCompass = LabeledCompass\(label_: string, east: int, west: int\)/);
    }

    withFiles(files, dir => {
      const multi = runCli(dir, ["gen", `--backend=${backend}`, "--jsonl", "a.ts", ...targets]);
      assert.equal(multi.status, 0, multi.stderr);
      const records = parseJsonl(multi.stdout);
      assert.equal(records.length, 4);
      assert.ok(records.every(r => r.ok && r.exitCode === 0));

      for (const [rel, text] of expected) {
        assert.equal(readFileSync(join(dir, rel), "utf8"), text, `${backend}: ${rel}`);
      }

      if (backend === "dafny") {
        for (const entry of targets) {
          const check = runCli(dir, ["gen-check", entry]);
          assert.equal(check.status, 0, `${entry}: ${check.stdout}${check.stderr}`);
        }
      }
    });
  }
});
