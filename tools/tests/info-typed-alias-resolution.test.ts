import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { createRequire } from "node:module";
import { mkdtempSync, readFileSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const LSC = fileURLToPath(new URL("../src/lsc.ts", import.meta.url));
const TSX_LOADER = createRequire(import.meta.url).resolve("tsx");

function runTypedInfo(source: string, extraFlags: readonly string[] = []): any {
  const dir = realpathSync(mkdtempSync(path.join(tmpdir(), "lsc-alias-info-")));
  try {
    const tsPath = path.join(dir, "main.ts");
    writeFileSync(tsPath, source, "utf8");
    const res = spawnSync(
      process.execPath,
      ["--import", TSX_LOADER, LSC, "info", "--typed", ...extraFlags, tsPath],
      { cwd: dir, encoding: "utf8" },
    );
    assert.equal(res.status, 0, res.stdout + res.stderr);
    return JSON.parse(res.stdout);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("lsc info --typed resolves structural aliases on quantifier binders and nested ops", () => {
  const info = runTypedInfo(`//@ backend dafny
export type Row = number[];
export type Matrix = Row[];
//@ type nat[]
export type NatRow = number[];
//@ type NatRow[]
export type NatMatrix = NatRow[];
//@ type nat
export type NatAlias = number;
export type Dict = Map<number, Row>;
export type Dicts = Dict[];
export interface Box {
  row: Row;
}
export type BoxAlias = Box;

export function checkMatrix(xs: Matrix[]): boolean {
  //@ ensures \\result ==> forall(m: Matrix, xs.includes(m) ==> m[0].length > 0 && m[0][0] > 0)
  return false;
}

export function checkNestedInferred(xs: Matrix[]): boolean {
  //@ ensures \\result ==> exists(m: Matrix, xs.includes(m) && forall(r, m.includes(r) ==> r[0] > 0))
  return false;
}

export function checkNatMatrix(xs: NatMatrix[]): boolean {
  //@ ensures \\result ==> forall(m: NatMatrix, xs.includes(m) ==> m[0][0] >= 0)
  return false;
}

export function checkDicts(xs: Dicts[], k: number): boolean {
  //@ ensures \\result ==> forall(ds: Dicts, xs.includes(ds) ==> ds[0].has(k) && ds[0].get(k)[0] > 0)
  return false;
}

export function checkBoxAlias(bs: BoxAlias[]): boolean {
  //@ ensures \\result ==> forall(b: BoxAlias, bs.includes(b) ==> b.row[0] > 0)
  return false;
}

export function checkNatAlias(xs: number[]): boolean {
  //@ ensures \\result ==> forall(i: NatAlias, xs.includes(i) ==> i >= 0)
  return false;
}
`);

  const byName = new Map<string, any>(info.functions.map((f: any) => [f.name, f]));

  // 1. Matrix = Row[], Row = number[]: m, m[0], m[0].length, and m[0][0] are all resolved.
  const qMat = byName.get("checkMatrix").ensures[0].right;
  assert.deepEqual(qMat.varTy, { kind: "array", elem: { kind: "array", elem: { kind: "int" } } });
  const lenCmp = qMat.body.right.left;
  assert.deepEqual(lenCmp.left.obj.ty, { kind: "array", elem: { kind: "int" } });
  assert.deepEqual(lenCmp.left.ty, { kind: "nat" });
  const idxCmp = qMat.body.right.right;
  assert.deepEqual(idxCmp.left.obj.ty, { kind: "array", elem: { kind: "int" } });
  assert.deepEqual(idxCmp.left.ty, { kind: "int" });

  // 2. Nested untyped quantifier binder `forall(r, m.includes(r) ==> r[0] > 0)` infers `r: int[]` and stamps builtinId.
  const qNested = byName.get("checkNestedInferred").ensures[0].right;
  assert.equal(qNested.kind, "exists");
  const innerForall = qNested.body.right;
  assert.deepEqual(innerForall.varTy, { kind: "array", elem: { kind: "int" } });
  assert.equal(innerForall.body.left.builtinId, "array.includes");
  assert.deepEqual(innerForall.body.right.left.ty, { kind: "int" });

  // 3. NatMatrix = NatRow[], NatRow = nat[]: preserves element `nat` through alias chain.
  const qNatMat = byName.get("checkNatMatrix").ensures[0].right;
  assert.deepEqual(qNatMat.varTy, { kind: "array", elem: { kind: "array", elem: { kind: "nat" } } });
  assert.deepEqual(qNatMat.body.right.left.obj.ty, { kind: "array", elem: { kind: "nat" } });
  assert.deepEqual(qNatMat.body.right.left.ty, { kind: "nat" });

  // 4. Dicts = Dict[], Dict = Map<number, Row>: .has/.get stamp builtinId and resolve value element type.
  const qDict = byName.get("checkDicts").ensures[0].right;
  assert.deepEqual(qDict.varTy, {
    kind: "array",
    elem: { kind: "map", key: { kind: "int" }, value: { kind: "array", elem: { kind: "int" } } },
  });
  const hasCall = qDict.body.right.left;
  assert.equal(hasCall.builtinId, "map.has");
  assert.deepEqual(hasCall.ty, { kind: "bool" });
  const getIdx = qDict.body.right.right.left;
  assert.equal(getIdx.obj.builtinId, "map.get");
  assert.deepEqual(getIdx.obj.ty, { kind: "array", elem: { kind: "int" } });
  assert.deepEqual(getIdx.ty, { kind: "int" });

  // 5. BoxAlias record carries expanded field type `Row -> int[]` so `b.row[0]` resolves to `int`.
  const qBox = byName.get("checkBoxAlias").ensures[0].right;
  assert.deepEqual(qBox.body.right.left.obj.ty, { kind: "array", elem: { kind: "int" } });
  assert.deepEqual(qBox.body.right.left.ty, { kind: "int" });

  // 6. Primitive alias `NatAlias = nat` preserves alias name on `varTy` while value uses resolve to `nat`.
  const qNatAlias = byName.get("checkNatAlias").ensures[0].right;
  assert.deepEqual(qNatAlias.varTy, { kind: "user", name: "NatAlias" });
  assert.deepEqual(qNatAlias.body.right.left.ty, { kind: "nat" });
});

test("lsc info --typed --bodies resolves structural aliases on lambdas, havoc, and ghost bindings", () => {
  const info = runTypedInfo(
    `//@ backend dafny
export type Row = number[];
export type Matrix = Row[];

export function bodyAliases(m: Matrix): number {
  //@ verify
  //@ requires m.length > 0 && m[0].length > 0
  //@ ghost let g: Matrix = m
  const fn = (x: Matrix): number => x.length;
  //@ havoc
  const h: Matrix = JSON.parse("[]") as Matrix;
  const fresh = new Map<number, Row>();
  let total = 0;
  for (const [k, row] of fresh) {
    total = total + k + row.length;
  }
  return fn(m) + h.length + total;
}
`,
    ["--bodies"],
  );

  const body = info.functions[0].body;
  const matTy = { kind: "array", elem: { kind: "array", elem: { kind: "int" } } };
  const rowTy = { kind: "array", elem: { kind: "int" } };
  const ghostStmt = body.find((s: any) => s.kind === "ghostLet");
  assert.deepEqual(ghostStmt.ty, matTy);
  const fnStmt = body.find((s: any) => s.kind === "let" && s.name === "fn");
  assert.deepEqual(fnStmt.init.params[0].ty, matTy);
  const havocStmt = body.find((s: any) => s.kind === "let" && s.name === "h");
  assert.deepEqual(havocStmt.ty, matTy);
  assert.deepEqual(havocStmt.init.ty, matTy);
  const freshStmt = body.find((s: any) => s.kind === "let" && s.name === "fresh");
  assert.deepEqual(freshStmt.ty, { kind: "map", key: { kind: "int" }, value: rowTy });
  const forOfStmt = body.find((s: any) => s.kind === "forof");
  assert.deepEqual(forOfStmt.nameTypes, [{ kind: "int" }, rowTy]);
});

test("indexing and callbacks preserve the element representation of a computed array", () => {
  const info = runTypedInfo(`
export function pick(xs: (number[] | undefined)[]): number[] | undefined {
  return [xs.at(0)][0];
}
export function missing(xs: (number[] | undefined)[]): boolean {
  return [xs.at(0)].some(x => !x);
}
`, ["--bodies"]);
  // SeqAt can return Some(None). Dropping the inner option would make
  // !![xs.at(0)][0] true for xs = [undefined].
  const [pick, missing] = info.functions.map((f: any) => f.body[0].value);
  assert.deepEqual(pick.ty, pick.obj.ty.elem);
  assert.deepEqual(missing.args[0].params[0].ty, missing.fn.obj.ty.elem);
});

test("Dafny lowers quantified aliases and preserves computed collection types", () => {
  const dir = realpathSync(mkdtempSync(path.join(tmpdir(), "lsc-alias-dfy-")));
  try {
    const tsPath = path.join(dir, "main.ts");
    writeFileSync(
      tsPath,
      `//@ backend dafny
export type Row = number[];
export type Matrix = Row[];
export type Dict = Map<number, Row>;
export type Dicts = Dict[];

export type Counts = Record<string, number>;

export function read(f: () => Counts, k: string): number {
  //@ requires k in f()
  //@ ensures \\result === f()[k]
  return f()[k];
}

export function missing(xs: (number | null)[], ys: (number | null)[]): boolean {
  //@ ensures \\result === (xs.length === 0 || ys.length === 0)
  return [xs.at(0), ys.at(0)].includes(undefined);
}

export function checkAll(xs: Matrix[], ys: Dicts[], k: number): boolean {
  //@ ensures \\result ==> forall(m: Matrix, xs.includes(m) ==> m.length > 0 && m[0].length > 0 && m[0][0] > 0)
  //@ ensures \\result ==> forall(ds: Dicts, ys.includes(ds) ==> ds.length > 0 && ds[0].has(k) && ds[0].get(k).length > 0 && ds[0].get(k)[0] > 0)
  return false;
}
`,
      "utf8",
    );
    const res = spawnSync(
      process.execPath,
      ["--import", TSX_LOADER, LSC, "check", "--backend=dafny", "--time-limit=10", tsPath],
      { cwd: dir, env: { ...process.env, LSC_RUN_LOG: "false" }, encoding: "utf8", timeout: 60_000 },
    );
    assert.ifError(res.error);
    assert.equal(res.status, 0, res.stdout + res.stderr);
    const dfy = readFileSync(path.join(dir, "main.dfy.gen"), "utf8");
    assert.doesNotMatch(dfy, /\.has\(|\.get\(|\.length\b|\.includes\(/);
    assert.match(dfy, /k in ds\[0\]/);
    assert.match(dfy, /\|m\[0\]\| > 0/);
    assert.match(dfy, /ds\[0\]\[k\]\[0\] > 0/);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("a tuple result does not turn the array being indexed into a tuple", () => {
  const info = runTypedInfo(`//@ type [number, string]
export type Pair = [number, string];
export function pick(a: Pair, b: Pair, i: number): Pair {
  //@ requires 0 <= i && i < 2
  return [a, b][i];
}
`, ["--bodies"]);
  assert.equal(info.functions[0].body[0].value.obj.ty.kind, "array");
});

test("Dafny rejects false proofs from alias resolution", async t => {
  const cases: { name: string; source: string; diagnostic?: RegExp }[] = [
    {
      name: "nested optional from .at(0) in array literal",
      source: `//@ backend dafny
export function present(xs: (number[] | undefined)[]): boolean {
  //@ ensures \\result === (xs.length > 0)
  return !![xs.at(0)][0];
}
`,
    },
    {
      name: "nested optional from .at(0) through .some() callback",
      source: `//@ backend dafny
export function presentSome(xs: (number[] | undefined)[]): boolean {
  //@ ensures \\result === (xs.length > 0)
  return [xs.at(0)].some(x => !!x);
}
`,
    },
    {
      name: "explicit int quantifier over nat[] alias",
      source: `//@ backend dafny
//@ type nat[]
export type Row = number[];
export function check(): boolean {
  //@ ensures forall(r: Row, i: int, i in r || i >= 0)
  return true;
}
`,
    },
    {
      name: "generic type parameter shadowing module alias in quantifier",
      source: `//@ backend dafny
export type T = number[];
export function ok<U>(x: U): boolean { return true; }
export function bad<T>(): boolean {
  //@ ensures forall(x: T, ok(x) ==> x !== undefined)
  return true;
}
`,
    },
    {
      name: "generic type parameter shadowing module alias in parameter",
      source: `//@ backend dafny
export type T = number[];
export function badParam<T>(x: T): boolean {
  //@ ensures \\result
  return x !== undefined;
}
`,
    },
    {
      name: "annotating the callback must preserve Some(None) for xs = [undefined]",
      diagnostic: /case bodies do not agree|negation expects a boolean|postcondition could not be proved|callback.*(optional|representation)/i,
      source: `//@ type number[] | undefined
export type Maybe = number[] | undefined;
export function present(xs: Maybe[]): boolean {
  //@ requires xs.length > 0
  //@ ensures \\result
  return ![xs.at(0)].some((x: Maybe) => !x);
}
`,
    },
    {
      name: "a generic argument can be falsy even when the module alias is an array",
      diagnostic: /negation expects a boolean|truthiness|postcondition could not be proved/i,
      source: `export type T = number[];
export function truth<T>(x: T): boolean { return !!x; }
export function bad(): boolean {
  //@ ensures \\result
  return truth(0);
}
`,
    },
    {
      name: "a generic element can trigger the default, e.g. use([undefined], 7)",
      diagnostic: /callback default.*known argument type|postcondition could not be proved/i,
      source: `export type T = number[];
export function use<T>(xs: T[], d: T): T[] {
  return xs.map((v = d) => v);
}
export function bad(xs: (number | undefined)[], d: number | undefined): (number | undefined)[] {
  //@ requires xs.length > 0 && xs[0] === undefined && d !== undefined
  //@ ensures \\result[0] === undefined
  return use(xs, d);
}
`,
    },
    {
      name: "the module's two-color Row cannot have three distinct entries",
      diagnostic: /postcondition could not be proved/,
      source: `export type T = "a" | "b";
export type Row = T[];
export function bad<T>(r: T[]): boolean {
  //@ requires r.length === 3 && r[0] !== r[1] && r[1] !== r[2] && r[2] !== r[0]
  //@ ensures exists(s: Row, s.length === 3 && s[0] !== s[1] && s[1] !== s[2] && s[2] !== s[0])
  return true;
}
`,
    },
    {
      name: "the inner Ints binder determines the domain of i, including -1",
      diagnostic: /postcondition could not be proved/,
      source: `//@ type nat[]
export type Nats = number[];
export type Ints = number[];
export function check(): boolean {
  //@ ensures forall(r: Nats, r.length > 0 ==> forall(i, forall(r: Ints, i in r || i >= 0)))
  return true;
}
`,
    },
  ];
  for (const { name, source, diagnostic } of cases) await t.test(name, () => {
    const dir = realpathSync(mkdtempSync(path.join(tmpdir(), "lsc-alias-reject-")));
    try {
      const tsPath = path.join(dir, "main.ts");
      writeFileSync(tsPath, source, "utf8");
      const res = spawnSync(
        process.execPath,
        ["--import", TSX_LOADER, LSC, "check", "--backend=dafny", "--time-limit=10", tsPath],
        { cwd: dir, env: { ...process.env, LSC_RUN_LOG: "false" }, encoding: "utf8", timeout: 60_000 },
      );
      assert.ifError(res.error);
      const combined = res.stdout + res.stderr;
      assert.doesNotMatch(combined, /could not run `dafny`/i, `${name}: dafny did not run:\n${combined}`);
      assert.equal(res.status, 1, combined);
      if (diagnostic) assert.match(combined, diagnostic);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  });
});
