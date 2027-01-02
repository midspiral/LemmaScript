import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

function compileDafny(tsText: string): string {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile("/dafny_nat_ascription.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  const { typesFile, defFile } = transformModuleDafny(mod);
  const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(combined);
}

function verifyDafny(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-dafny-nat-"));
  try {
    const p = join(dir, "dafny_nat_ascription.dfy");
    const dfy = compileDafny(tsText);
    writeFileSync(p, dfy);
    const stdlib = dfy.includes("Std.") ? ["--standard-libraries"] : [];
    const res = spawnSync("dafny", ["verify", ...stdlib, "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr, dfy };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("Dafny enforces nat and nat-alias subset constraints on local bindings", () => {
  const mustFail: [string, string][] = [
    ["pure negative nat const", `//@ verify
export function negNatConst(): number {
  //@ type x nat
  //@ ensures \\result === 1
  const x = -1;
  return x % 2;
}`],
    ["pure reduce with nat accumulator returning negative", `//@ verify
export function reduced(): number {
  //@ type x nat
  //@ ensures \\result === 1
  const x = [-1].reduce((sum, v) => sum + v, 0);
  return x % 2;
}`],
    ["impure unguarded int assigned to nat local", `//@ verify
export function negNatAssign(n: number): number {
  //@ type x nat
  let x = 0;
  x = n;
  return x % 2;
}`],
    ["decrementing nat local below 0", `//@ verify
export function decNat(): number {
  //@ type x nat
  let x = 0;
  x = x - 1;
  return x % 2;
}`],
    ["pushing negative into nat[]", `//@ verify
export function natArrayPush(): number {
  //@ type xs nat[]
  const xs = [0];
  xs.push(-1);
  return xs[1] % 2;
}`],
    ["negative element in nat[] literal", `//@ verify
export function natArrayLit(): number {
  //@ type xs nat[]
  const xs = [0, -1];
  return xs[1] % 2;
}`],
    ["concat adding negative to nat[]", `//@ verify
export function concatted(): number {
  //@ type xs nat[]
  const xs = [0].concat([-1]);
  return xs[1] % 2;
}`],
    ["with replacing element with negative in nat[]", `//@ verify
export function withNeg(): number {
  //@ type xs nat[]
  const xs = [0].with(0, -1);
  return xs[0] % 2;
}`],
    ["for...of assigning negative element into nat local", `//@ verify
export function forOfNeg(): number {
  //@ type x nat
  //@ ensures \\result === 1
  let x = 0;
  for (const e of [0].with(0, -1)) {
    x = e;
  }
  return x % 2;
}`],
    ["sibling nat local with for...of binder", `//@ verify
export function sibling(flag: boolean): number {
  //@ type k nat
  //@ type x nat
  //@ ensures \\result === 1
  if (flag) {
    const k = 1;
    return k;
  }
  for (const k of [0].with(0, -1)) {
    const x = k;
    return x % 2;
  }
  return 1;
}`],
    ["named nat alias local with negative value", `//@ type nat
type Count = number;
//@ verify
export function negCount(): number {
  const c: Count = -1;
  return c % 2;
}`],
    ["local string overridden to nat", `//@ verify
export function strAsNat(): boolean {
  //@ type s nat
  const s = "0";
  return s < "1";
}`],
    ["real division overridden to nat", `//@ verify
export function divAsNat(): number {
  //@ type x nat
  const x = 3 / 2;
  return x;
}`],
    ["pure map.get overridden to nat|undefined", `//@ verify
export function mapGetPure(m: Map<number, number>): number {
  //@ type x nat|undefined
  //@ ensures \\result >= 0
  const x = m.get(0);
  if (x === undefined) return 0;
  return x % 2;
}`],
    ["impure map.get overridden to nat|undefined", `//@ verify
export function mapGetImpure(m: Map<number, number>): number {
  //@ type x nat|undefined
  //@ ensures \\result >= 0
  let out = 0;
  const x = m.get(0);
  if (x === undefined) return out;
  out = x % 2;
  return out;
}`],
  ];

  for (const [label, src] of mustFail) {
    const res = verifyDafny(src);
    assert.notEqual(res.status, 0, `${label} must fail Dafny verification:\n${res.output}\n${res.dfy}`);
    assert.doesNotMatch(res.output, /unresolved identifier|not a sequence|parse errors/i,
      `${label} failed for an unrelated reason:\n${res.output}\n${res.dfy}`);
    assert.match(res.output, /not known to be an instance of type|subset (?:type )?constraints?|does not match type of bound variable|used as if it had type|cannot be assigned to|not assignable to|RHS .* not assignable|expected type/i,
      `${label} should fail on type/subset enforcement:\n${res.output}\n${res.dfy}`);
    if (label.includes("for...of")) {
      assert.match(res.dfy, /var (e|k) := /, `${label} should keep loop binder untyped int so assignment to x is what fails:\n${res.dfy}`);
    }
  }
});

test("valid nat locals verify cleanly with explicit Dafny ascriptions", () => {
  const ok = verifyDafny(`//@ type nat
type Count = number;

//@ verify
//@ requires n >= 0
//@ ensures \\result === n % 2
export function okNatAssign(n: number): number {
  //@ type x nat
  let x = 0;
  x = n;
  return x % 2;
}

//@ verify
//@ requires n >= 0
//@ ensures \\result === n
export function countUp(n: number): number {
  //@ type i nat
  let i = 0;
  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ decreases n - i
    i = i + 1;
  }
  return i;
}

//@ verify
//@ ensures \\result === 1
export function okCount(): number {
  const c: Count = 1;
  return c;
}
`);
  assert.equal(ok.status, 0, `valid nat programs should verify:\n${ok.output}\n${ok.dfy}`);
  assert.match(ok.dfy, /var x: nat := 0;/);
  assert.match(ok.dfy, /var i: nat := 0;/);
  assert.match(ok.dfy, /var c: Count := 1;/);

  // Unannotated loops over .with / .concat / reassigned [1] must keep verifying.
  const unannotatedLoops = verifyDafny(`//@ verify
//@ ensures \\result === -1
export function firstWith(): number {
  for (const e of [0].with(0, -1)) return e;
  return -1;
}

//@ verify
//@ ensures \\result === -1
export function lastConcat(): number {
  let out = 0;
  for (const e of [0].concat([-1])) {
    //@ invariant _e_idx === 0 ==> out === 0
    //@ invariant _e_idx === 1 ==> out === 0
    //@ invariant _e_idx === 2 ==> out === -1
    out = e;
  }
  return out;
}

//@ verify
//@ ensures \\result === -1
export function reassignLoopElem(): number {
  for (let e of [1]) {
    e = -1;
    return e;
  }
  return 0;
}

//@ verify
//@ ensures \\result === -1
export function firstReduce(): number {
  for (const e of [[-1].reduce((sum, v) => sum + v, 0)]) return e;
  return 0;
}
`);
  assert.equal(unannotatedLoops.status, 0, `unannotated loops should verify:\n${unannotatedLoops.output}\n${unannotatedLoops.dfy}`);
});
