import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { chmodSync, existsSync, mkdtempSync, readdirSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { readRecords } from "../src/run-log.ts";

const cli = fileURLToPath(new URL("../dist/lsc.js", import.meta.url));
const source = "export function identity(value: number): number { return value; }\n";

function runCli(files: Record<string, string>, args: string[]) {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-commands-")));
  try {
    for (const [name, contents] of Object.entries(files)) writeFileSync(join(dir, name), contents);
    const result = spawnSync(process.execPath, [cli, ...args], {
      cwd: dir, env: { ...process.env, LSC_RUN_LOG: "false" }, encoding: "utf8", timeout: 30_000,
    });
    assert.ifError(result.error);
    return { ...result, files: readdirSync(dir).sort() };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("a failed registered law points to its own source in single-file and workspace checks", () => {
  const files = {
    "source.ts": source,
    "LemmaScript-files.txt": "source.ts\n",
    "lemmascript.json": JSON.stringify({ "proof-files": { "source.ts": ["laws.dfy"] } }),
    "laws.dfy": "lemma ItChangesTheValue(x: int)\n  ensures identity(x) != x\n{}\n",
  };
  for (const args of [["check", "source.ts"], ["check"]]) {
    const result = runCli(files, args);
    assert.equal(result.status, 1);
    assert.match(result.stdout + result.stderr, /laws\.dfy\(2,\d+\): Related location: this is the postcondition/);
  }
});

for (const args of [["check", "source.ts"], ["check"], ["regen", "source.ts"]]) {
  test(`${args.join(" ")} reports a registered proof fix as proof, not flaky`, () => {
    const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-commands-proof-hash-")));
    try {
      writeFileSync(join(dir, "source.ts"), source);
      writeFileSync(join(dir, "LemmaScript-files.txt"), "source.ts\n");
      writeFileSync(join(dir, "lemmascript.json"), JSON.stringify({
        "proof-dir": "generated", "proof-files": { "source.ts": ["laws.dfy"], "other.ts": ["unrelated.dfy"] },
      }));
      const run = (flags: string[]) => {
        const result = spawnSync(process.execPath, [cli, ...flags], {
          cwd: dir, env: { ...process.env, LSC_RUN_LOG: "true" }, encoding: "utf8", timeout: 30_000,
        });
        assert.ifError(result.error);
        return result;
      };
      for (const op of ["!=", "=="]) {
        writeFileSync(join(dir, "laws.dfy"), `lemma IdentityLaw(x: int)\n  ensures identity(x) ${op} x\n{}\n`);
        const result = run(["--backend=dafny", ...args]);
        assert.equal(result.status, op === "!=" ? 1 : 0, result.stdout + result.stderr);
      }
      const records = readRecords(dir);
      assert.equal(records.length, 2);
      const [failed, fixed] = records;
      assert.equal(failed.stage, "verify");
      assert.equal(fixed.stage, "ok");
      assert.equal(failed.tsHash, fixed.tsHash);
      assert.notEqual(failed.dfyHash, null);
      assert.notEqual(fixed.dfyHash, null);
      assert.notEqual(failed.dfyHash, fixed.dfyHash);
      const report = run(["runs", "--json"]);
      assert.equal(report.status, 0, report.stdout + report.stderr);
      assert.deepEqual(JSON.parse(report.stdout).catches.map((c: { kind: string }) => c.kind), ["proof"]);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
}

const cases: { name: string; files: Record<string, string>; args: string[] }[] = [
  { name: "without a file", files: {}, args: [] },
  { name: "with a missing file", files: {}, args: ["missing.ts"] },
  { name: "with an ordinary file", files: { "source.ts": source }, args: ["source.ts"] },
  {
    name: "with a Lean-only file under the default Dafny backend",
    files: { "source.ts": "//@ backend lean\n" + source }, args: ["source.ts"],
  },
  {
    name: "with a Dafny-only file under the Lean backend",
    files: { "source.ts": "//@ backend dafny\n" + source }, args: ["--backend=lean", "source.ts"],
  },
  {
    name: "before loading invalid project configuration",
    files: { "source.ts": source, "lemmascript.json": "{" }, args: ["source.ts"],
  },
];

for (const { name, files, args } of cases) {
  test(`rejects an unknown command ${name}`, () => {
    const result = runCli(files, ["not-a-command", ...args]);
    assert.equal(result.status, 1, result.stdout + result.stderr);
    assert.equal(result.stdout, "");
    assert.equal(result.stderr, "Unknown command: not-a-command\n");
    assert.deepEqual(result.files, Object.keys(files).sort(), "unknown commands must not write artifacts");
  });
}

for (const cmd of ["gen", "gen-check", "check", "regen"]) {
  test(`${cmd} still skips a file for the other backend`, () => {
    const result = runCli({ "source.ts": "//@ backend lean\n" + source }, [cmd, "source.ts"]);
    assert.equal(result.status, 0, result.stderr);
    assert.match(result.stdout, /^Skipped: source\.ts /);
    assert.deepEqual(result.files, ["source.ts"]);
  });
}

for (const intermediate of ["gen", "gen-check", "check"] as const) {
  test(`lsc ${intermediate} between an edit and regen preserves the merge base`, () => {
    const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-commands-base-")));
    try {
      const tsPath = join(dir, "t.ts");
      const dfyPath = join(dir, "t.dfy");
      const basePath = join(dir, "t.dfy.base");
      const run = (args: string[]) => spawnSync(process.execPath, [cli, ...args], {
        cwd: dir, env: { ...process.env, LSC_RUN_LOG: "false" }, encoding: "utf8", timeout: 30_000,
      });

      const v1 = [
        "export function inc(n: number): number {",
        "  //@ requires n >= 0",
        "  //@ ensures \\result > n",
        "  return n + 1;",
        "}",
        "",
      ].join("\n");
      writeFileSync(tsPath, v1);

      const init = run(["regen", "--backend=dafny", "--no-verify", "t.ts"]);
      assert.equal(init.status, 0, init.stdout + init.stderr);
      writeFileSync(dfyPath, readFileSync(dfyPath, "utf8") + "\nlemma UserProof() {}\n");

      // Repeated gen-check on an unchanged file does not create a base file.
      const cleanCheck = run(["gen-check", "--backend=dafny", "t.ts"]);
      assert.equal(cleanCheck.status, 0, cleanCheck.stdout + cleanCheck.stderr);
      assert.equal(existsSync(basePath), false);

      // Edit source and run the intermediate command before regen.
      writeFileSync(tsPath, v1.replace("return n + 1;", "return n + 2;"));
      const mid = run([intermediate, "--backend=dafny", "t.ts"]);
      assert.equal(mid.status, intermediate === "gen" ? 0 : 1, mid.stdout + mid.stderr);
      assert.equal(existsSync(basePath), true);

      // regen three-way merges using the saved base and removes it on success.
      const merged = run(["regen", "--backend=dafny", "--no-verify", "t.ts"]);
      assert.equal(merged.status, 0, merged.stdout + merged.stderr);
      assert.equal(existsSync(basePath), false);
      const proof = readFileSync(dfyPath, "utf8");
      assert.match(proof, /\(n \+ 2\)/);
      assert.match(proof, /lemma UserProof\(\) \{\}/);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
}

test("lsc gen-check removes a leftover base file once the proof matches again", () => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-commands-revert-")));
  try {
    const tsPath = join(dir, "t.ts");
    const basePath = join(dir, "t.dfy.base");
    const run = (args: string[]) => spawnSync(process.execPath, [cli, ...args], {
      cwd: dir, env: { ...process.env, LSC_RUN_LOG: "false" }, encoding: "utf8", timeout: 30_000,
    });

    const v1 = "export function inc(n: number): number { return n + 1; }\n";
    writeFileSync(tsPath, v1);
    assert.equal(run(["regen", "--backend=dafny", "--no-verify", "t.ts"]).status, 0);

    writeFileSync(tsPath, v1.replace("n + 1", "n + 2"));
    assert.equal(run(["gen-check", "--backend=dafny", "t.ts"]).status, 1);
    assert.equal(existsSync(basePath), true);

    writeFileSync(tsPath, v1);
    const reverted = run(["gen-check", "--backend=dafny", "t.ts"]);
    assert.equal(reverted.status, 0, reverted.stdout + reverted.stderr);
    assert.equal(existsSync(basePath), false);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("--backend=bayleaf accepts //@ backend dafny and skips //@ backend lean", () => {
  const skipped = runCli({ "lean-only.ts": "//@ backend lean\n" + source }, ["gen", "--backend=bayleaf", "lean-only.ts"]);
  assert.equal(skipped.status, 0, skipped.stderr);
  assert.match(skipped.stdout, /^Skipped: lean-only\.ts /);

  const generated = runCli({ "dafny-only.ts": "//@ backend dafny\n" + source }, ["gen", "--backend=bayleaf", "dafny-only.ts"]);
  assert.equal(generated.status, 0, generated.stderr);
  assert.ok(generated.files.includes("dafny-only.dfy"), generated.files.join(", "));
});

test("--backend=bayleaf invokes LSC_BAYLEAF_BINARY on check and reports missing binary clearly", { skip: process.platform === "win32" }, () => {
  const dir = realpathSync(mkdtempSync(join(tmpdir(), "lsc-commands-bayleaf-")));
  try {
    const tsPath = join(dir, "t.ts");
    const argsLog = join(dir, "bayleaf-args.txt");
    const fakeBayleaf = join(dir, "fake-bayleaf.sh");
    writeFileSync(tsPath, "//@ backend dafny\n" + source);
    writeFileSync(fakeBayleaf, `#!/bin/sh\nprintf '%s\\n' "$@" > "${argsLog}"\nexit 0\n`);
    chmodSync(fakeBayleaf, 0o755);

    const ok = spawnSync(process.execPath, [cli, "check", "--backend=bayleaf", "t.ts"], {
      cwd: dir,
      env: { ...process.env, LSC_RUN_LOG: "false", LSC_BAYLEAF_BINARY: fakeBayleaf },
      encoding: "utf8",
      timeout: 30_000,
    });
    assert.equal(ok.status, 0, ok.stdout + ok.stderr);
    assert.match(ok.stdout, /Running bayleaf verify\.\.\./);
    const recorded = readFileSync(argsLog, "utf8").trim().split("\n");
    assert.equal(recorded[0], "verify");
    assert.ok(recorded.includes("--unicode-char:true"));
    assert.ok(recorded.some(arg => arg.endsWith("t.dfy")));

    const missing = spawnSync(process.execPath, [cli, "check", "--backend=bayleaf", "t.ts"], {
      cwd: dir,
      env: { ...process.env, LSC_RUN_LOG: "false", LSC_BAYLEAF_BINARY: join(dir, "no-such-bayleaf") },
      encoding: "utf8",
      timeout: 30_000,
    });
    assert.equal(missing.status, 1, missing.stdout + missing.stderr);
    assert.match(missing.stderr, /not found on PATH — verification never ran\. Install bayleaf or set LSC_BAYLEAF_BINARY\./);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
