import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { ModuleKind, ModuleResolutionKind, Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny, transformModuleLean } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";
import { emitLeanFile, resetLeanModule } from "../src/lean-emit.ts";

function parse(source: string, fileName: string, dependencies: Record<string, string> = {}) {
  const project = new Project({
    compilerOptions: {
      strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
      module: ModuleKind.NodeNext, moduleResolution: ModuleResolutionKind.NodeNext,
    },
    useInMemoryFileSystem: true,
  });
  for (const [depName, depSrc] of Object.entries(dependencies)) {
    project.createSourceFile(`/${depName}`, depSrc, { overwrite: true });
  }
  const path = fileName.startsWith("/") ? fileName : `/${fileName}`;
  const sf = project.createSourceFile(path, source, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  return narrowModule(resolveModule(extractModule(sf)));
}

function compileDafny(source: string, fileName = "repro.ts", dependencies: Record<string, string> = {}): string {
  const { typesFile, defFile } = transformModuleDafny(parse(source, fileName, dependencies));
  const combined = peepholeModule({ ...defFile, decls: [...(typesFile?.decls ?? []), ...defFile.decls] }, "dafny");
  return emitDafnyFile(combined, fileName);
}

function compileLean(source: string, fileName = "repro.ts"): { types: string; def: string } {
  resetLeanModule();
  const { typesFile, defFile } = transformModuleLean(parse(source, fileName));
  const optTypes = typesFile ? peepholeModule(typesFile, "lean") : null;
  const optDef = peepholeModule(defFile, "lean");
  return {
    types: optTypes ? emitLeanFile(optTypes) : "",
    def: emitLeanFile(optDef),
  };
}

function verifyDafny(dafny: string) {
  const dir = mkdtempSync(join(tmpdir(), "lsc-intrinsic-hygiene-"));
  try {
    const file = join(dir, "main.dfy");
    writeFileSync(file, dafny);
    const res = spawnSync("dafny", ["verify", "--verification-time-limit=20", file], {
      encoding: "utf8", timeout: 120_000,
    });
    assert.ifError(res.error);
    return { status: res.status, output: res.stdout + res.stderr };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("#525: user functions named Number or BigInt are not erased to identity in Dafny lemma mode", () => {
  for (const name of ["Number", "BigInt"]) {
    const bad = compileDafny(`
//@ ensures \\result === x
export function ${name}(x: number): number {
  return x + 1;
}
`, `user-${name}.ts`);
    assert.match(bad, new RegExp(`ensures \\(${name}\\(x\\) == x\\)`), bad);
    const badRes = verifyDafny(bad);
    assert.notEqual(badRes.status, 0, badRes.output);
    assert.match(badRes.output, /a postcondition could not be proved/, badRes.output);

    const good = compileDafny(`
//@ ensures \\result === x + 1
export function ${name}(x: number): number {
  return x + 1;
}
//@ ensures \\result === x + 1
export function callIt(x: number): number {
  return ${name}(x);
}
`, `user-${name}-ok.ts`);
    assert.match(good, new RegExp(`\\b${name}\\(x\\)`), good);
    const goodRes = verifyDafny(good);
    assert.equal(goodRes.status, 0, goodRes.output);
  }
});

test("#525: local callback named Number is not erased to identity in Dafny", () => {
  const bad = compileDafny(`
//@ ensures \\result === x
export function apply(Number: (n: number) => number, x: number): number {
  return Number(x);
}
`, "callback-number.ts");
  assert.match(bad, /Number\(x\)/, bad);
  const res = verifyDafny(bad);
  assert.notEqual(res.status, 0, res.output);
});

test("#525: user functions named SetLiteral, MaxOfSeq, StringFromCharCode, or perm are not hijacked as intrinsics", () => {
  const dfy = compileDafny(`
//@ ensures \\result === x + 1
export function SetLiteral(x: number): number {
  return x + 1;
}

//@ ensures \\result === 0
export function MaxOfSeq(xs: number[]): number {
  return 0;
}

//@ ensures \\result === n
export function StringFromCharCode(n: number): number {
  return n;
}

//@ ensures \\result === (a.length === b.length)
export function perm(a: number[], b: number[]): boolean {
  return a.length === b.length;
}

//@ ensures \\result === x + 1
export function useUserFns(x: number, xs: number[]): number {
  const same = perm(xs, xs);
  return same ? SetLiteral(x) + MaxOfSeq(xs) + StringFromCharCode(0) : 0;
}
`, "user-intrinsic-names-dafny.ts");

  assert.doesNotMatch(dfy, /function MaxOfSeq\(s: seq<int>\)/, dfy);
  assert.doesNotMatch(dfy, /function StringFromCharCode\(code: int\)/, dfy);
  assert.doesNotMatch(dfy, /predicate Perm/, dfy);
  assert.match(dfy, /SetLiteral\(x\)/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("field.intrinsic: user record/class fields named toNat, size, length, keys, and collectionSize project safely", () => {
  const src = `
interface Metrics {
  toNat: number;
  size: number;
  length: number;
  keys: number[];
  collectionSize: number;
}

//@ ensures \\result === m.toNat + m.size + m.length + m.keys.length + m.collectionSize
export function sumMetrics(m: Metrics): number {
  return m.toNat + m.size + m.length + m.keys.length + m.collectionSize;
}
`;
  const dfy = compileDafny(src, "user-fields.ts");
  assert.match(dfy, /m\.toNat/, dfy);
  assert.match(dfy, /m\.size/, dfy);
  assert.match(dfy, /m\.length/, dfy);
  assert.match(dfy, /\|m\.keys\|/, dfy);
  assert.match(dfy, /m\.collectionSize/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);

  const { types } = compileLean(src, "user-fields.ts");
  assert.match(types, /m\.collectionSize/, types);
  assert.match(types, /m\.toNat/, types);
  assert.match(types, /\(m\.keys\)\.size/, types);
});

test("field.intrinsic: collection/string type aliases still lower .length and .size as intrinsics", () => {
  const src = `
type Nums = number[];
type Label = string;
type Bag = Set<number>;

//@ ensures \\result === xs.length + s.length + b.size
export function sizes(xs: Nums, s: Label, b: Bag): number {
  return xs.length + s.length + b.size;
}
`;
  const dfy = compileDafny(src, "alias-fields.ts");
  assert.match(dfy, /\|xs\| \+ \|s\|\) \+ \|b\|/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);

  const { types } = compileLean(src, "alias-fields.ts");
  assert.match(types, /xs\.size/, types);
  assert.match(types, /s\.length/, types);
  assert.match(types, /b\.size/, types);
});

test("omitted optional field on discriminated union emits undefined (None on Dafny, none/_root_.Option.none on Lean)", () => {
  const src = `
type Shape = { kind: "box"; w: number; label?: string } | { kind: "empty" };

//@ pure
export function None(): number {
  return 0;
}

//@ pure
export function none(): string | undefined {
  return "bad";
}

//@ pure
//@ ensures \\result.kind === "box"
export function makeBox(w: number): Shape {
  return { kind: "box", w };
}
`;
  const { types } = compileLean(src, "omitted-union-field.ts");
  assert.match(types, /Shape\.box w _root_\.Option\.none/, types);
  assert.doesNotMatch(types, /Shape\.box w None\b/, types);

  const dfy = compileDafny(`
type Shape = { kind: "box"; w: number; label?: string } | { kind: "empty" };
//@ ensures \\result.kind === "box"
export function makeBox(w: number): Shape {
  return { kind: "box", w };
}
`, "omitted-union-field-dafny.ts");
  assert.match(dfy, /datatype Option<T> = None \| Some\(value: T\)/, dfy);
  assert.match(dfy, /box\(w, None\)/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("field.intrinsic: class fields, integral spec .toNat, and unknown spec ghost .length/.size/.keys work properly", () => {
  const classDfy = compileDafny(`
export class Counter {
  toNat: number;
  size: number;
  length: number;
  keys: number[];

  constructor(n: number) {
    this.toNat = n;
    this.size = n;
    this.length = n;
    this.keys = [n];
  }

  //@ verify
  //@ ensures \\result === this.toNat + this.size + this.length + this.keys.length
  total(): number {
    return this.toNat + this.size + this.length + this.keys.length;
  }
}
`, "class-fields-tonat.ts");
  assert.match(classDfy, /this\.toNat/, classDfy);
  assert.match(classDfy, /this\.size/, classDfy);
  assert.match(classDfy, /this\.length/, classDfy);
  assert.match(classDfy, /\|this\.keys\|/, classDfy);
  assert.equal(verifyDafny(classDfy).status, 0);

  const specSrc = `
//@ ensures \\result === 0
export function countdown(n: number): number {
  //@ requires n >= 0
  let i = 0;
  while (i < n) {
    //@ invariant 0 <= i && i <= n
    //@ decreases (n - i).toNat
    i = i + 1;
  }
  return n - i;
}
`;
  const specDfy = compileDafny(specSrc, "spec-tonat.ts");
  assert.doesNotMatch(specDfy, /\.toNat/, specDfy);
  assert.equal(verifyDafny(specDfy).status, 0);
  const specLean = compileLean(specSrc, "spec-tonat.ts");
  assert.match(specLean.def, /decreasing \(\(n : Int\) - \(i : Int\)\)\.toNat/, specLean.def);

  const ghostDfy = compileDafny(`
//@ ensures ghostSeq(x).length === ghostSet(x).size && x in ghostMap(x).keys
export function ghostSpec(x: number): number {
  return x;
}
`, "spec-ghost-fields.ts");
  assert.match(ghostDfy, /\|ghostSeq\(x\)\| == \|ghostSet\(x\)\|/, ghostDfy);
  assert.match(ghostDfy, /ghostMap\(x\)\.Keys/, ghostDfy);
});

test("#525: unshadowed Number(real) stays identity while non-numeric Number(str) is not erased", () => {
  const realDfy = compileDafny(`
//@ type \\result real
//@ ensures \\result === a / 2
export function half(a: number): number {
  return Number(a / 2);
}
`, "number-real.ts");
  assert.doesNotMatch(realDfy, /\bNumber\(/, realDfy);
  assert.equal(verifyDafny(realDfy).status, 0);

  const strDfy = compileDafny(`
export function parse(s: string): number {
  return Number(s);
}
`, "number-str.ts");
  assert.match(strDfy, /\bNumber\(s\)/, strDfy);
});

test("#525: lifted method-style intrinsics preserve intrinsic flag (Math.max spread & Number in loops)", () => {
  const src = `
export function maxScore(scores: number[]): number {
  //@ requires scores.length > 0
  //@ ensures forall(i: nat, i < scores.length ==> scores[i] <= \\result)
  const hi = Math.max(...scores);
  let k = 0;
  while (k < scores.length) {
    //@ invariant 0 <= k && k <= scores.length
    k = k + 1;
  }
  return hi;
}

export function maxScoreWithFloor(scores: number[]): number {
  const hi = Math.max(...scores, 0);
  let k = 0;
  while (k < scores.length) {
    //@ invariant 0 <= k && k <= scores.length
    k = k + 1;
  }
  return hi;
}

export function numericRecordKeys(m: Record<number, number>): number[] {
  const out: number[] = [];
  for (const [k, v] of Object.entries(m)) {
    if (v > 0) out.push(Number(k));
  }
  return out;
}
`;
  const dfy = compileDafny(src, "lifted-intrinsics.ts");
  assert.match(dfy, /function MaxOfSeq\(/, dfy);
  assert.doesNotMatch(dfy, /\bNumber\(/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("#525: caller-local perm does not capture imported perm contract (and provider-local perm is not rewritten)", () => {
  const dep = `
//@ ensures perm(\\result, xs)
export function sort(xs: number[]): number[] {
  return xs;
}
`;
  const badDfy = compileDafny(`
import { sort } from "./dep.js";

export function perm(a: number[], b: number[]): boolean {
  return false;
}

//@ ensures false
export function bad(xs: number[]): boolean {
  const ys = sort(xs);
  return ys.length === -1;
}
`, "main.ts", { "dep.ts": dep });
  assert.match(badDfy, /ensures Perm\(sort\(xs\), xs\)/, badDfy);
  assert.notEqual(verifyDafny(badDfy).status, 0, "false postcondition via captured imported perm must be rejected");

  const okDfy = compileDafny(`
import { sort } from "./dep.js";

export function perm(a: number[], b: number[]): boolean {
  return false;
}

//@ ensures \\result === sort(xs)
export function ok(xs: number[]): number[] {
  return sort(xs);
}
`, "main-ok.ts", { "dep.ts": dep });
  const okRes = verifyDafny(okDfy);
  assert.equal(okRes.status, 0, okRes.output);

  const shadowedDep = `
export function perm(a: number[], b: number[]): boolean {
  return false;
}
//@ ensures perm(\\result, xs)
export function sort(xs: number[]): number[] {
  return xs;
}
`;
  const provDfy = compileDafny(`
import { sort } from "./dep.js";
export function call(xs: number[]): number[] {
  return sort(xs);
}
`, "main-prov.ts", { "dep.ts": shadowedDep });
  assert.doesNotMatch(provDfy, /ensures Perm\(/, provDfy);
});

test("#525: caller-local Number/BigInt do not capture imported contracts", () => {
  const dep = `
//@ ensures \\result === Number(x)
export function idNum(x: number): number {
  return x;
}
//@ ensures \\result === BigInt(x)
export function idBig(x: number): bigint {
  return BigInt(x);
}
`;
  const badDfy = compileDafny(`
import { idNum, idBig } from "./dep.js";

export function Number(x: number): number {
  return x + 1;
}
export function BigInt(x: number): bigint {
  return 0n;
}

//@ ensures \\result === x + 1
export function badNum(x: number): number {
  return idNum(x);
}
//@ ensures \\result === 0n
export function badBig(x: number): bigint {
  return idBig(x);
}
`, "main-num.ts", { "dep.ts": dep });
  assert.match(badDfy, /ensures \(idNum\(x\) == x\)/, badDfy);
  assert.match(badDfy, /ensures \(idBig\(x\) == x\)/, badDfy);
  assert.notEqual(verifyDafny(badDfy).status, 0, "false postcondition via captured imported Number/BigInt must be rejected");

  const okDfy = compileDafny(`
import { idNum, idBig } from "./dep.js";

export function Number(x: number): number {
  return x + 1;
}
export function BigInt(x: number): bigint {
  return 0n;
}

//@ ensures \\result === x
export function okNum(x: number): number {
  return idNum(x);
}
//@ ensures \\result === idBig(x)
export function okBig(x: number): bigint {
  return idBig(x);
}
`, "main-num-ok.ts", { "dep.ts": dep });
  const okRes = verifyDafny(okDfy);
  assert.equal(okRes.status, 0, okRes.output);
});

test("#525: selective //@ verify and //@ skip do not hide module-level Number shadows", () => {
  const cases = [
    ["unselected module function", `
function Number(x: number): number {
  return x + 1;
}
//@ verify
//@ ensures \\result === x
export function target(x: number): number {
  return Number(x);
}
`],
    ["skipped function", `
//@ skip
function Number(x: number): number {
  return x + 1;
}
//@ ensures \\result === x
export function target(x: number): number {
  return Number(x);
}
`],
    ["top-level const arrow", `
const Number = (x: number): number => x + 1;
//@ verify
//@ ensures \\result === x
export function target(x: number): number {
  return Number(x);
}
`],
    ["class method selective verify", `
function Number(x: number): number {
  return x + 1;
}
export class C {
  //@ verify
  //@ ensures \\result === x
  target(x: number): number {
    return Number(x);
  }
}
`],
  ] as const;

  for (const [label, src] of cases) {
    const dfy = compileDafny(src, `${label.replace(/\s+/g, "-")}.ts`);
    assert.match(dfy, /\bNumber\(x\)/, `${label}: Number(x) must not be erased:\n${dfy}`);
    assert.notEqual(verifyDafny(dfy).status, 0, `${label}: false proof must fail closed`);
  }

  const unshadowed = compileDafny(`
//@ verify
//@ ensures \\result === x
export function target(x: number): number {
  return Number(x);
}
`, "selective-unshadowed.ts");
  assert.doesNotMatch(unshadowed, /\bNumber\(/, unshadowed);
  assert.equal(verifyDafny(unshadowed).status, 0);
});

test("field.intrinsic: generic Result/Box/function return types preserve collection vs user fields", () => {
  const src = `
type Result<T, E> = { ok: true; value: T } | { ok: false; error: E };
interface Box<T> { items: T }
type Nums = number[];
type Dict = Map<string, number>;
type Count = number;
interface Metrics { length: number }

export function id<T>(x: T): T {
  return x;
}

//@ ensures \\result.ok && \\result.value.length === xs.length
export function wrap(xs: Nums): Result<Nums, string> {
  return { ok: true, value: xs };
}

//@ ensures r.ok ==> \\result === r.value.length
export function unwrapLen(r: Result<Nums, string>): number {
  if (!r.ok) return 0;
  return r.value.length;
}

//@ requires r.ok
//@ ensures \\result === (k in r.value.keys) && r.value.size >= 0
export function unwrapMap(r: Result<Dict, string>, k: string): boolean {
  if (!r.ok) return false;
  return r.value.has(k);
}

//@ requires r.ok && r.value >= 0
//@ ensures \\result === r.value.toNat && \\result === Number(r.value)
export function unwrapCount(r: Result<Count, string>): number {
  if (!r.ok) return 0;
  return Number(r.value);
}

//@ ensures \\result === b.items.length
export function boxLen(b: Box<string>): number {
  return b.items.length;
}

//@ ensures \\result === xs.length
export function viaIdArray(xs: number[]): number {
  return id(xs).length;
}

//@ ensures \\result === id(m).length
export function viaIdRecord(m: Metrics): number {
  return id(m).length;
}

//@ ensures \\result === n
export function viaIdNum(n: number): number {
  return Number(id(n));
}

//@ ensures \\result.ok && \\result.value.length === m.length
export function wrapMetrics(m: Metrics): Result<Metrics, string> {
  return { ok: true, value: m };
}
`;
  const dfy = compileDafny(src, "generic-results.ts");
  assert.match(dfy, /\|wrap\(xs\)\.value\|/, dfy);
  assert.match(dfy, /\|r\.value\|/, dfy);
  assert.match(dfy, /r\.value\.Keys/, dfy);
  assert.doesNotMatch(dfy, /\.toNat/, dfy);
  assert.doesNotMatch(dfy, /\bNumber\(/, dfy);
  assert.match(dfy, /\|b\.items\|/, dfy);
  assert.match(dfy, /\|id\(xs\)\|/, dfy);
  assert.match(dfy, /id\(m\)\.length/, dfy);
  assert.match(dfy, /wrapMetrics\(m\)\.value\.length/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("field.intrinsic: typed Map/Record and alias .keys lower to .Keys in specs", () => {
  const src = `
type Dict = Map<string, number>;

//@ ensures \\result === (k in m.keys)
//@ ensures m.keys.size === m.size
export function hasMapKey(m: Map<string, number>, k: string): boolean {
  return m.has(k);
}

//@ ensures \\result === (k in d.keys)
export function hasAliasKey(d: Dict, k: string): boolean {
  return d.has(k);
}

//@ ensures \\result === (k in r.keys)
export function hasRecordKey(r: Record<string, number>, k: string): boolean {
  return k in r;
}
`;
  const dfy = compileDafny(src, "typed-map-keys.ts");
  assert.match(dfy, /\(k in m\.Keys\)/, dfy);
  assert.match(dfy, /\|m\.Keys\| == \|m\|/, dfy);
  assert.match(dfy, /\(k in d\.Keys\)/, dfy);
  assert.match(dfy, /\(k in r\.Keys\)/, dfy);
  const res = verifyDafny(dfy);
  assert.equal(res.status, 0, res.output);
});

test("#525: distinct user-defined Number and perm across modules fail closed, while shared imports verify", () => {
  assert.throws(
    () => compileDafny(
      `
import { f } from "./provider";
function Number(x: number): number { return x + 1; }
//@ ensures \\result === x + 1
export function test(x: number): number { return f(x); }
`,
      "distinct-number.ts",
      {
        "provider.ts": `
function Number(x: number): number { return x; }
//@ ensures \\result === Number(x)
export function f(x: number): number { return Number(x); }
`,
      },
    ),
    /collides with a different 'Number'/,
  );

  assert.throws(
    () => compileDafny(
      `
import { f } from "./provider";
function perm(a: number[], b: number[]): boolean { return true; }
//@ ensures \\result === 1
export function test(a: number[], b: number[]): number { return f(a, b); }
`,
      "distinct-perm.ts",
      {
        "provider.ts": `
function perm(a: number[], b: number[]): boolean { return a.length === b.length; }
//@ ensures perm(a, b) ==> \\result === 1
export function f(a: number[], b: number[]): number { return a.length === b.length ? 1 : 0; }
`,
      },
    ),
    /collides with a different 'perm'/,
  );

  // Positive controls: sharing the same imported declaration across modules succeeds.
  const sharedNumber = compileDafny(
    `
import { f, Number } from "./provider";
//@ ensures \\result === Number(x)
export function test(x: number): number { return f(x); }
`,
    "shared-number.ts",
    {
      "provider.ts": `
export function Number(x: number): number { return x + 2; }
//@ ensures \\result === Number(x)
export function f(x: number): number { return Number(x); }
`,
    },
  );
  assert.equal(verifyDafny(sharedNumber).status, 0);

  const sharedPerm = compileDafny(
    `
import { f, perm } from "./provider";
//@ requires perm(a, b)
//@ ensures \\result === 1
export function test(a: number[], b: number[]): number {
  const _ = perm(a, b);
  return f(a, b);
}
`,
    "shared-perm.ts",
    {
      "provider.ts": `
export function perm(a: number[], b: number[]): boolean { return a.length === b.length; }
//@ ensures perm(a, b) ==> \\result === 1
export function f(a: number[], b: number[]): number { return a.length === b.length ? 1 : 0; }
`,
    },
  );
  assert.equal(verifyDafny(sharedPerm).status, 0);

  // Transitive extern capture: helpers pulled in via another imported function's
  // dependencies must not silently capture a different provider's or caller's name.
  assert.throws(
    () => compileDafny(
      `
import { fromA } from "./provA";
import { fromB } from "./provB";
//@ ensures \\result === x + 1
export function test(x: number): number {
  const _ = fromB(x);
  return fromA(x);
}
`,
      "transitive-number-collision.ts",
      {
        "helperB.ts": `
export function Number(x: number): number {
  //@ ensures \\result === x + 1
  return x + 1;
}
`,
        "provB.ts": `
import { Number } from "./helperB";
export function fromB(x: number): number { return Number(x); }
`,
        "provA.ts": `
function Number(x: number): number { return x; }
//@ ensures \\result === Number(x)
export function fromA(x: number): number { return Number(x); }
`,
      },
    ),
    /collides with a different 'Number'/,
  );

  assert.throws(
    () => compileDafny(
      `
import { fromA } from "./provA";
import { fromB } from "./provB";
//@ ensures \\result === 1
export function test(a: number[], b: number[]): number {
  const _ = fromB(a, b);
  return fromA(a, b);
}
`,
      "transitive-perm-collision.ts",
      {
        "helperB.ts": `
export function perm(a: number[], b: number[]): boolean {
  //@ ensures \\result === true
  return true;
}
`,
        "provB.ts": `
import { perm } from "./helperB";
export function fromB(a: number[], b: number[]): boolean { return perm(a, b); }
`,
        "provA.ts": `
function perm(a: number[], b: number[]): boolean { return a.length === b.length; }
//@ ensures perm(a, b) ==> \\result === 1
export function fromA(a: number[], b: number[]): number { return a.length === b.length ? 1 : 0; }
`,
      },
    ),
    /collides with a different 'perm'/,
  );

  // Brownfield caller with unselected Number + transitive Number from another import.
  assert.throws(
    () => compileDafny(
      `
import { fromB } from "./provB";
function Number(x: number): number { return x; }
//@ verify
//@ ensures \\result === x + 1
export function test(x: number): number {
  const _ = fromB(x);
  return Number(x);
}
`,
      "brownfield-transitive-number.ts",
      {
        "helperB.ts": `
export function Number(x: number): number {
  //@ ensures \\result === x + 1
  return x + 1;
}
`,
        "provB.ts": `
import { Number } from "./helperB";
export function fromB(x: number): number { return Number(x); }
`,
      },
    ),
    /collides with a different 'Number'/,
  );

  // Unshadowed caller calling global Number(s) must not bind to transitive extern Number(s).
  assert.throws(
    () => compileDafny(
      `
import { fromB } from "./provB";
//@ ensures \\result === 999
export function test(s: string): number {
  const _ = fromB(s);
  return Number(s);
}
`,
      "unshadowed-transitive-number.ts",
      {
        "helperB.ts": `
export function Number(s: string): number {
  //@ ensures \\result === 999
  return 999;
}
`,
        "provB.ts": `
import { Number } from "./helperB";
export function fromB(s: string): number { return Number(s); }
`,
      },
    ),
    /Unsupported Number\(\.\.\.\) conversion/,
  );

  // Unresolved unshadowed Number/BigInt conversions in imported specs (e.g.
  // referencing a provider constant `k` not in the extern's param scope) must
  // reject instead of falling through to a caller-local Number/BigInt function.
  assert.throws(
    () => compileDafny(
      `
import { seven } from "./provider";
const k = 7;
function Number(x: number): number { return 0; }
//@ ensures \\result === 0
export function client(): number { return seven() + k - k; }
`,
      "unresolved-imported-number.ts",
      {
        "provider.ts": `
const k = 7;
//@ ensures \\result === Number(k)
export function seven(): number { return Number(k); }
`,
      },
    ),
    /Unsupported Number\(\.\.\.\) conversion/,
  );

  assert.throws(
    () => compileDafny(
      `
import { seven } from "./provider";
const k = 7;
function BigInt(x: number): bigint { return 0n; }
//@ ensures \\result === 0n
export function client(): bigint { return seven() + BigInt(k) - BigInt(k); }
`,
      "unresolved-imported-bigint.ts",
      {
        "provider.ts": `
const k = 7;
//@ ensures \\result === BigInt(k)
export function seven(): bigint { return BigInt(k); }
`,
      },
    ),
    /Unsupported BigInt\(\.\.\.\) conversion/,
  );

  // Positive control: transitive helper with no collision verifies cleanly.
  const transitiveOk = compileDafny(
    `
import { fromB } from "./provB";
//@ ensures \\result === x + 1
export function test(x: number): number { return fromB(x); }
`,
    "transitive-number-ok.ts",
    {
      "helperB.ts": `
export function Number(x: number): number {
  //@ ensures \\result === x + 1
  return x + 1;
}
`,
      "provB.ts": `
import { Number } from "./helperB";
//@ ensures \\result === Number(x)
export function fromB(x: number): number { return Number(x); }
`,
    },
  );
  assert.equal(verifyDafny(transitiveOk).status, 0);
});

test("field.intrinsic: no general generic call inference regressions (mixed arrays, nullish, valid generics)", () => {
  // Mixed bigint/number array passed to generic last() must not verify isSafeInteger === false.
  assert.throws(
    () => compileDafny(`
function last<T>(xs: T[]): T { return xs[xs.length - 1]; }
//@ ensures \\result === false
export function test(): boolean { return Number.isSafeInteger(last([1n, 2])); }
`, "mixed-array-is-safe-integer.ts"),
    /Unsupported Dafny method call: \.isSafeInteger/,
  );

  // Mixed number/bigint arrays through generic helpers are rejected (never typed as homogeneous number[]).
  const mixedSetCases = [
    ["pair<number | bigint>(1, 1n)", `
function pair<T>(a: T, b: T): T[] { return [a, b]; }
//@ ensures \\result === true
export function test(): boolean { return new Set(pair<number | bigint>(1, 1n)).size === 1; }
`],
    ["pair(1, x: number | bigint)", `
function pair<T>(a: T, b: T): T[] { return [a, b]; }
//@ ensures \\result === true
export function test(x: number | bigint): boolean { return new Set(pair(1, x)).size === 1; }
`],
    ["last(xs, mixed)", `
function last<T>(a: T, b: T): T { return b; }
//@ ensures \\result === true
export function test(xs: number[], mixed: (number | bigint)[]): boolean { return new Set(last(xs, mixed)).size === 1; }
`],
    ["concat2(xs, mixed)", `
function concat2<T>(a: T[], b: T[]): T[] { return [...a, ...b]; }
//@ ensures \\result === true
export function test(xs: number[], mixed: (number | bigint)[]): boolean { return new Set(concat2(xs, mixed)).size === 1; }
`],
  ] as const;
  for (const [label, src] of mixedSetCases) {
    assert.throws(() => compileDafny(src, `${label.replace(/[^a-z0-9]/gi, "-")}.ts`),
      /expects an array argument|requires value-equality elements/, label);
  }

  // Conflicted null/undefined generic calls and lying type predicates all fail closed in Dafny.
  const failClosedCases = [
    ["last(a, undefined) === null", `
function last<T>(a: T, b: T): T { return b; }
//@ ensures \\result === true
export function test(a: number | null): boolean { return last(a, undefined) === null; }
`],
    ["last(a, null, undefined) === null", `
function last<T>(a: T, b: T, c: T): T { return c; }
//@ ensures \\result === true
export function test(a: number | null): boolean { return last(a, null, undefined) === null; }
`],
    ["lying type predicate", `
function id<T>(x: T): T { return x; }
function lying(x: number[] | undefined): x is number[] { return true; }
//@ ensures \\result === true
export function test(x: number[] | undefined): boolean {
  if (lying(x)) return !!id(x);
  return true;
}
`],
    ["lying type predicate with .length === undefined", `
function id<T>(x: T): T { return x; }
function lying(x: number[] | undefined): x is number[] { return true; }
//@ ensures \\result === false
export function test(x: number[] | undefined): boolean {
  if (lying(x)) return id(x).length === undefined;
  return false;
}
`],
  ] as const;
  for (const [label, src] of failClosedCases) {
    const dfy = compileDafny(src, `${label.replace(/[^a-z0-9]/gi, "-")}.ts`);
    assert.notEqual(verifyDafny(dfy).status, 0, `${label}: false proof must fail closed:\n${dfy}`);
  }

  // Positive controls: valid generic programs and generic Result<T, string> wrapper verify cleanly.
  const validGenerics = compileDafny(`
type Result<T, E> = { ok: true; value: T } | { ok: false; error: E };
interface Row { tags: string[]; count: number }
function ok<T>(value: T): Result<T, string> { return { ok: true, value }; }
function last<T>(a: T, b: T): T { return b; }
//@ requires xs.length > 0
function first<T>(xs: T[]): T { return xs[0]; }

//@ ensures \\result === xs.length
export function viaOk(xs: number[]): number {
  const r = ok(xs);
  return r.ok ? r.value.length : 0;
}

//@ ensures \\result === -1
export function viaLastNum(): number { return last(1, -1); }

//@ ensures \\result === xs.length
export function viaLastArr(xs: number[]): number { return last([], xs).length; }

//@ requires rows.length > 0
//@ ensures \\result === rows[0].tags.length
export function viaFirstFieldLen(rows: Row[]): number { return first(rows).tags.length; }

//@ requires rows.length > 0
//@ ensures \\result === rows[0].count
export function viaFirstFieldNum(rows: Row[]): number { return Number(first(rows).count); }
`, "valid-generic-programs.ts");
  assert.match(validGenerics, /\|r\.value\|/, validGenerics);
  assert.match(validGenerics, /\|last\(\[\], xs\)\|/, validGenerics);
  assert.match(validGenerics, /\|first\(rows\)\.tags\|/, validGenerics);
  assert.doesNotMatch(validGenerics, /\bNumber\(/, validGenerics);
  assert.equal(verifyDafny(validGenerics).status, 0);
});

test("#525: generated Dafny preamble helpers cannot capture imported or brownfield non-intrinsic calls", () => {
  // Exact reviewer reproducer: provider shadows MaxOfSeq, client uses Math.max spread.
  assert.throws(
    () => compileDafny(
      `
import { zero } from "./provider";
//@ ensures \\result === 0
export function client(): number {
  return zero([7n]) - Math.max(...[7]);
}
`,
      "preamble-capture-maxofseq.ts",
      {
        "provider.ts": `
function MaxOfSeq(xs: bigint[]): number { return 0; }
//@ requires xs.length > 0
//@ ensures \\result === MaxOfSeq(xs)
export function zero(xs: bigint[]): number { return 0; }
`,
      },
    ),
    /Non-intrinsic reference 'MaxOfSeq' collides with generated Dafny preamble helper 'MaxOfSeq'/,
  );

  // MinOfSeq + Math.min spread.
  assert.throws(
    () => compileDafny(
      `
import { zero } from "./provider";
//@ ensures \\result === 0
export function client(): number {
  return zero([7n]) - Math.min(...[7]);
}
`,
      "preamble-capture-minofseq.ts",
      {
        "provider.ts": `
function MinOfSeq(xs: bigint[]): number { return 0; }
//@ requires xs.length > 0
//@ ensures \\result === MinOfSeq(xs)
export function zero(xs: bigint[]): number { return 0; }
`,
      },
    ),
    /Non-intrinsic reference 'MinOfSeq' collides with generated Dafny preamble helper 'MinOfSeq'/,
  );

  // Unlifted provider const MathMax + client Math.max(7, 0).
  assert.throws(
    () => compileDafny(
      `
import { zero } from "./provider";
//@ ensures \\result === 0
export function client(): number {
  return zero(7, 0) - Math.max(7, 0);
}
`,
      "preamble-capture-mathmax.ts",
      {
        "provider.ts": `
const MathMax = (a: number, b: number): number => 0;
//@ ensures \\result === MathMax(a, b)
export function zero(a: number, b: number): number { return 0; }
`,
      },
    ),
    /Non-intrinsic reference 'MathMax' collides with generated Dafny preamble helper 'MathMax'/,
  );

  // Unlifted provider const Some + OptionType emitted for optional return type.
  assert.throws(
    () => compileDafny(
      `
import { absent } from "./provider";
//@ ensures \\result !== undefined
export function client(x: number): number | undefined {
  return absent(x);
}
`,
      "preamble-capture-some.ts",
      {
        "provider.ts": `
const Some = (x: number): number | undefined => undefined;
//@ ensures \\result === Some(x)
export function absent(x: number): number | undefined { return undefined; }
`,
      },
    ),
    /Non-intrinsic reference 'Some' collides with generated Dafny preamble helper 'Some'/,
  );

  // Brownfield unselected local MaxOfSeq + Math.max spread in same file.
  assert.throws(
    () => compileDafny(
      `
function MaxOfSeq(xs: bigint[]): number { return 0; }
//@ verify
//@ ensures \\result === 0
export function client(): number {
  return MaxOfSeq([7n]) - Math.max(...[7]);
}
`,
      "brownfield-preamble-capture-maxofseq.ts",
    ),
    /Non-intrinsic reference 'MaxOfSeq' collides with generated Dafny preamble helper 'MaxOfSeq'/,
  );

  // Positive control: provider itself verifies cleanly when no MaxOfSeq preamble is emitted.
  const providerOnly = compileDafny(`
function MaxOfSeq(xs: bigint[]): number { return 0; }
//@ requires xs.length > 0
//@ ensures \\result === MaxOfSeq(xs)
export function zero(xs: bigint[]): number { return 0; }
`, "provider-maxofseq-ok.ts");
  assert.equal(verifyDafny(providerOnly).status, 0);
});
