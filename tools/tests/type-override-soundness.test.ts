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
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function compile(tsText: string, backend: "dafny" | "lean" = "dafny"): string {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile("/override_soundness.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  const mod = narrowModule(resolveModule(extractModule(sf)));
  resetLeanModule();
  const { typesFile, defFile } = (backend === "dafny" ? transformModuleDafny : transformModuleLean)(mod);
  if (backend === "dafny") {
    const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
    return emitDafnyFile(combined);
  }
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return [optTypes ? emitLeanFile(optTypes) : "", emitLeanFile(optDef)].filter(Boolean).join("\n\n");
}

function verifyDafny(tsText: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-override-soundness-"));
  try {
    const p = join(dir, "override_soundness.dfy");
    const dfy = compile(tsText, "dafny");
    writeFileSync(p, dfy);
    const stdlib = dfy.includes("Std.") ? ["--standard-libraries"] : [];
    const res = spawnSync("dafny", ["verify", ...stdlib, "--verification-time-limit=15", p], { encoding: "utf8", timeout: 120_000 });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr, dfy };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("shadowed parameter //@ type nat does not leak onto for...in or block locals", () => {
  const trueSrc = `//@ verify
export function compareForIn(k: number, arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures \\result
  for (const k in arr) return k < "1";
  return false;
}

//@ verify
export function compareBlock(k: number): boolean {
  //@ type k nat
  //@ ensures \\result
  {
    const k = "0";
    return k < "1";
  }
}

//@ verify
export function compareLocalOuter(arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures \\result
  const k = 0;
  for (const k in arr) return k < "1";
  return k === 0;
}

//@ verify
export function compareNestedLocalShadow(): boolean {
  //@ type k nat
  //@ ensures \\result
  const k = 0;
  {
    const k = "0";
    return k < "1";
  }
}

//@ verify
export function compareNestedBeforeEnclosing(flag: boolean): boolean {
  //@ type k nat
  //@ ensures \\result
  if (flag) {
    const k = "0";
    return k < "1";
  }
  const k = 0;
  return k === 0;
}

//@ verify
export function compareGlobalRenamedOuterShadow(flag: boolean): boolean {
  //@ type Map nat
  //@ requires flag
  //@ ensures \\result
  if (flag) {
    const Map = 0;
    for (const _ of [0]) {
      const Map = "0";
      return Map < "1";
    }
    return Map === 0;
  }
  return false;
}
`;
  const ok = verifyDafny(trueSrc);
  assert.equal(ok.status, 0, `true postconditions should verify:\n${ok.output}\n${ok.dfy}`);
  assert.match(ok.dfy, /method compareForIn\(k: nat,/);
  assert.match(ok.dfy, /JSStringLt\(k_2, "1"\)/);

  const falseForIn = verifyDafny(`//@ verify
export function compare(k: number, arr: string[]): boolean {
  //@ type k nat
  //@ requires arr.length === 1 && arr[0] === "0"
  //@ ensures !\\result
  for (const k in arr) return k < "1";
  return false;
}
`);
  assert.notEqual(falseForIn.status, 0, `false postcondition must fail:\n${falseForIn.output}`);

  const falseBlock = verifyDafny(`//@ verify
export function compare2(k: number): boolean {
  //@ type k nat
  //@ ensures !\\result
  {
    const k = "0";
    return k < "1";
  }
}
`);
  assert.notEqual(falseBlock.status, 0, `false block postcondition must fail:\n${falseBlock.output}`);

  const lean = compile(`//@ verify
export function compare2(k: number): boolean {
  //@ type k nat
  {
    const k = "0";
    return k < "1";
  }
}
`, "lean");
  assert.match(lean, /\(k : Nat\)/);
  assert.match(lean, /let k_2 := "0"/);
});

test("contradictory primitive //@ type overrides are rejected at compile time", () => {
  const badCases: [string, string][] = [
    ["string param as nat", `//@ verify
export function f(s: string): boolean {
  //@ type s nat
  return typeof s === "number";
}`],
    ["number param as string", `//@ verify
export function f(n: number): boolean {
  //@ type n string
  return typeof n === "string";
}`],
    ["boolean param as nat", `//@ verify
export function f(b: boolean): boolean {
  //@ type b nat
  return typeof b === "number";
}`],
    ["bigint param as nat", `//@ verify
export function f(b: bigint): boolean {
  //@ type b nat
  return typeof b === "number";
}`],
    ["number param as bigint", `//@ verify
export function f(n: number): boolean {
  //@ type n bigint
  return typeof n === "bigint";
}`],
    ["constrained type param as nat", `//@ verify
export function f<T extends string>(s: T): boolean {
  //@ type s nat
  return typeof s === "number";
}`],
    ["nullable constrained type param T | undefined as nat", `//@ verify
export function f<T extends string>(s: T | undefined): boolean {
  //@ type s nat
  return typeof s === "number";
}`],
    ["destructured string param as nat", `//@ verify
export function f({ s }: { s: string }): boolean {
  //@ type s nat
  return typeof s === "number";
}`],
    ["renamed destructured string param as nat", `//@ verify
export function f({ a: s }: { a: string }): boolean {
  //@ type s nat
  return typeof s === "number";
}`],
    ["string return as nat", `//@ verify
export function f(s: string): string {
  //@ type \\result nat
  return s;
}`],
    ["async Promise<string> return as nat", `//@ verify
export async function f(s: string): Promise<string> {
  //@ type \\result nat
  return s;
}`],
    ["local string as nat", `//@ verify
export function f(): boolean {
  //@ type s nat
  const s = "0";
  return s < "1";
}`],
    ["unshadowed for...in key as nat", `//@ verify
export function f(arr: string[]): boolean {
  //@ type k nat
  for (const k in arr) return k < "1";
  return false;
}`],
    ["sibling block reuse string as nat", `//@ verify
export function f(): boolean {
  //@ type k nat
  { const k = 0; if (k < 0) return false; }
  { const k = "0"; return k < "1"; }
}`],
    ["type alias string as nat", `//@ type nat
type Bad = string;
//@ verify
export function f(x: Bad): Bad { return x; }`],
    ["interface string field as nat", `interface Bad {
  s: string; //@ type nat
}
//@ verify
export function f(b: Bad): boolean { return typeof b.s === "number"; }`],
    ["class string field as nat", `class Bad {
  s: string = ""; //@ type nat
  //@ verify
  m(): boolean { return typeof this.s === "number"; }
}`],
    ["user nat alias on string param", `//@ type nat
type Count = number;
//@ verify
export function f(s: string): boolean {
  //@ type s Count
  return typeof s === "number";
}`],
    ["user nat alias on interface string field", `//@ type nat
type Count = number;
interface Bad {
  s: string; //@ type Count
}
//@ verify
export function f(b: Bad): boolean { return typeof b.s === "number"; }`],
    ["user nat alias on local string", `//@ type nat
type Count = number;
//@ verify
export function f(): boolean {
  //@ type s Count
  const s = "0";
  return s < "1";
}`],
    ["string-union alias on number param", `type Phase = "a" | "b";
//@ verify
export function f(n: number): boolean {
  //@ type n Phase
  return typeof n === "string";
}`],
    ["record type on string param", `interface Point { x: number; }
//@ verify
export function f(s: string): boolean {
  //@ type s Point
  return typeof s === "object";
}`],
  ];

  for (const [label, src] of badCases) {
    assert.throws(
      () => compile(src, "dafny"),
      /incompatible with TypeScript type/,
      `expected compile-time rejection for ${label}`,
    );
  }
});

test("Dafny enforces local nat and numeric overrides via type ascription without churning pure nat loops", () => {
  const mustFail: [string, string][] = [
    ["pure neg nat const", `//@ verify
export function negNatConst(): number {
  //@ type x nat
  const x = -1;
  return x % 2;
}`],
    ["impure neg nat assign", `//@ verify
export function negNatAssign(n: number): number {
  //@ type x nat
  let x = 0;
  x = n;
  return x % 2;
}`],
    ["decrement nat below 0", `//@ verify
export function decNat(): number {
  //@ type x nat
  let x = 0;
  x = x - 1;
  return x % 2;
}`],
    ["push negative into nat[]", `//@ verify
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
    ["real division overridden to int", `//@ verify
export function divAsInt(): number {
  //@ type x int
  const x = 3 / 2;
  return x;
}`],
    ["reduce with nat accumulator returning negative", `//@ verify
export function reduced(): number {
  //@ type x nat
  //@ ensures \\result === 1
  const x = [-1].reduce((sum, v) => sum + v, 0);
  return x % 2;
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
    ["sibling nat local does not make for...of binder trusted", `//@ verify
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
  ];

  for (const [label, src] of mustFail) {
    const res = verifyDafny(src);
    assert.notEqual(res.status, 0, `${label} must fail Dafny verification:\n${res.output}\n${res.dfy}`);
    assert.doesNotMatch(res.output, /unresolved identifier|not a sequence|parse errors/i,
      `${label} failed for an unrelated reason:\n${res.output}\n${res.dfy}`);
    assert.match(res.output, /not known to be an instance of type|subset constraints|does not match type of bound variable|cannot be assigned to|not assignable to|RHS .* not assignable|expected type/i,
      `${label} should fail on type/subset enforcement:\n${res.output}\n${res.dfy}`);
  }

  // Valid nat reassignment with precondition verifies, and pure nat loop stays bare.
  const ok = verifyDafny(`//@ verify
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
`);
  assert.equal(ok.status, 0, `valid nat programs should verify:\n${ok.output}\n${ok.dfy}`);
  assert.match(ok.dfy, /var x: nat := 0;/);
  assert.match(ok.dfy, /var i := 0;/);

  // Integer parameter and integer-returning method call bound/assigned to a real local emit explicit `as real`.
  const realOk = verifyDafny(`//@ verify
export function toRealPure(i: number): number {
  //@ type x real
  //@ type \\result real
  const x = i;
  return x;
}

//@ verify
function impureInt(n: number): number {
  let acc = 0;
  let k = 0;
  while (k < 1) {
    //@ invariant 0 <= k && k <= 1
    //@ decreases 1 - k
    acc = n;
    k = k + 1;
  }
  return acc;
}

//@ verify
export function toRealImpure(i: number, j: number): number {
  //@ type x real
  //@ type \\result real
  let x = i;
  x = j;
  x = impureInt(j);
  return x;
}
`);
  assert.equal(realOk.status, 0, `int->real local overrides should verify:\n${realOk.output}\n${realOk.dfy}`);
  assert.match(realOk.dfy, /var x: real := \(i as real\);/);
  assert.match(realOk.dfy, /x := \(j as real\);/);
  assert.match(realOk.dfy, /x := \(i?_t\d+ as real\);/);

  // A real local in an earlier branch must not leak its type into a sibling for...of int binder.
  const siblingRealOk = verifyDafny(`//@ verify
export function siblingRealThenForOf(flag: boolean, xs: number[]): number {
  if (flag) {
    const x = 1.5;
    return Math.floor(x);
  }
  let last = 0;
  for (let x of xs) {
    x = 2;
    last = x;
  }
  return last;
}
`);
  assert.equal(siblingRealOk.status, 0, `sibling real branch must not corrupt for...of int assignment:\n${siblingRealOk.output}\n${siblingRealOk.dfy}`);
  assert.match(siblingRealOk.dfy, /x := 2;/);
});

test("legitimate overrides remain accepted (any, unknown, real, Record->Map, nullable string-union)", () => {
  const src = `type Phase = "a" | "b";
interface Box {
  phase: Phase | null; //@ type string
}

//@ verify
export function okOverrides(raw: any, s: string, n: number, m: Record<string, number>, b: Box): number {
  //@ type raw string[]
  //@ type s unknown
  //@ type n real
  //@ type m Map<string,number>
  const _ignored = s;
  const _r = n + 0.5;
  return raw.length + m.size + (b.phase ? b.phase.length : 0);
}

//@ verify
//@ type x nat
//@ type \\result nat
export const arrowNat = (x: number): number => x;
`;
  const dfy = compile(src, "dafny");
  assert.match(dfy, /raw: seq<string>/);
  assert.match(dfy, /s: Unknown/);
  assert.match(dfy, /n: real/);
  assert.match(dfy, /m: map<string, int>/);
  assert.match(dfy, /function arrowNat\(x: nat\): nat/);
});
