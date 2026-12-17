import test from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";
import { narrowModule } from "../src/narrow.ts";
import { transformModuleDafny } from "../src/transform.ts";
import { peepholeModule } from "../src/peephole.ts";
import { emitDafnyFile } from "../src/dafny-emit.ts";

function emitDafnyFromTs(
  code: string,
  extraFiles: Record<string, string> = {},
  opts: { strictNullChecks?: boolean } = {},
): {
  raw: ReturnType<typeof extractModule>;
  dfy: string;
} {
  const dir = mkdtempSync(path.join(tmpdir(), "lsc-col-alias-"));
  try {
    const strictNullChecks = opts.strictNullChecks ?? true;
    const project = new Project({
      compilerOptions: {
        target: ScriptTarget.ES2022,
        strict: strictNullChecks,
        strictNullChecks,
        allowImportingTsExtensions: true,
        noEmit: true,
      },
    });
    for (const [rel, contents] of Object.entries(extraFiles)) {
      const p = path.join(dir, rel);
      writeFileSync(p, contents, "utf8");
      project.addSourceFileAtPath(p);
    }
    const filePath = path.join(dir, "main.ts");
    writeFileSync(filePath, code, "utf8");
    const sf = project.addSourceFileAtPath(filePath);
    const raw = extractModule(sf);
    const resolved = resolveModule(raw);
    const narrowed = narrowModule(resolved);
    let { typesFile, defFile } = transformModuleDafny(narrowed);
    if (typesFile) typesFile = peepholeModule(typesFile, "dafny");
    defFile = peepholeModule(defFile, "dafny");
    const merged = {
      ...defFile,
      decls: [...(typesFile?.decls ?? []), ...defFile.decls],
    };
    const dfy = emitDafnyFile(merged, "main.ts");
    return { raw, dfy };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
}

test("Map / ReadonlyMap / chained aliases extract as map aliases, not Map.prototype records", () => {
  const { raw, dfy } = emitDafnyFromTs(`
    export type Multiset = Map<string, number>;
    export type Bag = Multiset;
    export type ReadonlyBag = ReadonlyMap<string, number>;

    export function cloneAndAdd(m: Bag, x: string): Multiset {
      //@ verify
      const r = new Map<string, number>(m);
      r.set(x, (r.get(x) ?? 0) + 1);
      return r;
    }

    export function minSum(a: ReadonlyBag, b: Multiset): number {
      //@ verify
      let total = 0;
      for (const [k, va] of a) {
        const vb = b.get(k) ?? 0;
        total = total + Math.min(va, vb);
      }
      return total;
    }

    export function emptyUninitialized(): Multiset {
      //@ verify
      let m: Multiset;
      return m;
    }
  `);

  const byName = new Map(raw.typeDecls.map(d => [d.name, d]));
  assert.equal(byName.get("Multiset")?.kind, "alias");
  assert.deepEqual(byName.get("Multiset")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: { kind: "int" } });
  assert.equal(byName.get("Bag")?.kind, "alias");
  assert.deepEqual(byName.get("Bag")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: { kind: "int" } });
  assert.equal(byName.get("ReadonlyBag")?.kind, "alias");
  assert.deepEqual(byName.get("ReadonlyBag")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: { kind: "int" } });

  // Must not fall through to __mapFromArray or emit Map.prototype as datatype fields.
  assert.doesNotMatch(dfy, /i__mapFromArray/);
  assert.doesNotMatch(dfy, /datatype Multiset/);
  assert.match(dfy, /var r := m;/);
  assert.match(dfy, /MathMin\(va, vb\)/);
  assert.match(dfy, /var m: map<string, int> := map\[\];/);
});

test("Set / ReadonlySet aliases extract as set aliases and clone cleanly via new Set(alias)", () => {
  const { raw, dfy } = emitDafnyFromTs(`
    export type Tags = Set<string>;
    export type ReadonlyTags = ReadonlySet<string>;

    export function withTag(s: ReadonlyTags, t: string): Tags {
      //@ verify
      const r = new Set<string>(s);
      r.add(t);
      return r;
    }

    export function emptyTags(): Tags {
      //@ verify
      let s: Tags;
      return s;
    }
  `);

  const byName = new Map(raw.typeDecls.map(d => [d.name, d]));
  assert.equal(byName.get("Tags")?.kind, "alias");
  assert.deepEqual(byName.get("Tags")?.aliasOfTy, { kind: "set", elem: { kind: "string" } });
  assert.equal(byName.get("ReadonlyTags")?.kind, "alias");
  assert.deepEqual(byName.get("ReadonlyTags")?.aliasOfTy, { kind: "set", elem: { kind: "string" } });

  assert.doesNotMatch(dfy, /datatype Tags/);
  assert.doesNotMatch(dfy, /SetFromSeq/);
  assert.match(dfy, /var r := s;/);
  assert.match(dfy, /var s: set<string> := \{\};/);
});

test("Record<string, V> / Record<number, V> aliases lower to map, while finite-key Record stays a record", () => {
  const { raw, dfy } = emitDafnyFromTs(`
    export type Counts = Record<string, number>;
    export type IdMap = Record<number, string>;
    export type StatusCounts = Record<"open" | "closed", number>;

    export function getCount(c: Counts, k: string): number {
      //@ verify
      return c[k] ?? 0;
    }

    export function getLabel(m: IdMap, id: number): string {
      //@ verify
      return m[id] ?? "";
    }

    export function totalStatus(sc: StatusCounts): number {
      //@ verify
      return sc.open + sc.closed;
    }
  `);

  const byName = new Map(raw.typeDecls.map(d => [d.name, d]));
  assert.equal(byName.get("Counts")?.kind, "alias");
  assert.deepEqual(byName.get("Counts")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: { kind: "int" } });
  assert.equal(byName.get("IdMap")?.kind, "alias");
  assert.deepEqual(byName.get("IdMap")?.aliasOfTy, { kind: "map", key: { kind: "int" }, value: { kind: "string" } });
  assert.equal(byName.get("StatusCounts")?.kind, "record");
  assert.match(dfy, /datatype StatusCounts = StatusCounts\(open: int, closed: int\)/);
});

test("brownfield //@ verify mode retains element/value types nested inside collection aliases", () => {
  const { raw, dfy } = emitDafnyFromTs(`
    interface Item {
      id: string;
      qty: number;
    }
    type Inventory = Map<string, Item>;

    export function getQty(inv: Inventory, k: string): number {
      //@ verify
      const it = inv.get(k);
      return it ? it.qty : 0;
    }
  `);

  const names = new Set(raw.typeDecls.map(d => d.name));
  assert.ok(names.has("Inventory"));
  assert.ok(names.has("Item"));
  assert.match(dfy, /datatype Item = Item\(id: string, qty: int\)/);
});

test("cross-file Map and Record type aliases extract as aliases and resolve nested value types", () => {
  const { raw, dfy } = emitDafnyFromTs(
    `
      import type { Multiset, Inventory } from "./types.ts";

      export function getCount(m: Multiset, k: string): number {
        //@ verify
        return m.get(k) ?? 0;
      }

      export function getItemQty(inv: Inventory, k: string): number {
        //@ verify
        const it = inv[k];
        return it ? it.qty : 0;
      }
    `,
    {
      "types.ts": `
        export interface Item { id: string; qty: number; }
        export type Multiset = Map<string, number>;
        export type Inventory = Record<string, Item>;
      `,
    },
  );

  const byName = new Map(raw.typeDecls.map(d => [d.name, d]));
  assert.equal(byName.get("Multiset")?.kind, "alias");
  assert.equal(byName.get("Inventory")?.kind, "alias");
  assert.equal(byName.get("Item")?.kind, "record");
  assert.match(dfy, /datatype Item = Item\(id: string, qty: int\)/);
});

test("cross-file extern contracts expand collection type aliases on params and \\result", () => {
  const { dfy } = emitDafnyFromTs(
    `
      import { type Multiset, emptyBag, addBag } from "./bag.ts";

      export function oneItem(x: string): Multiset {
        //@ verify
        const m: Multiset = emptyBag();
        return addBag(m, x);
      }
    `,
    {
      "bag.ts": `
        export type Multiset = Map<string, number>;

        export function emptyBag(): Multiset {
          //@ verify
          //@ ensures forall(k: string, \\result.has(k) ==> \\result.get(k) > 0)
          //@ ensures \\result.size === 0
          return new Map<string, number>();
        }

        export function addBag(m: Multiset, x: string): Multiset {
          //@ verify
          //@ requires forall(k: string, m.has(k) ==> m.get(k) > 0)
          //@ ensures forall(k: string, \\result.has(k) ==> \\result.get(k) > 0)
          const r = new Map<string, number>(m);
          r.set(x, (r.get(x) ?? 0) + 1);
          return r;
        }
      `,
    },
  );

  assert.match(dfy, /type Multiset = map<string, int>/);
  assert.match(dfy, /function \{:axiom\} emptyBag\(\): Multiset/);
  assert.match(dfy, /ensures forall k :: \(\(k in emptyBag\(\)\) ==> \(emptyBag\(\)\[k\] > 0\)\)/);
  assert.match(dfy, /function \{:axiom\} addBag\(m: Multiset, x: string\): Multiset/);
});

test("extern signatures preserve user-to-user type alias names (flue-lemmascript regression)", () => {
  const { dfy } = emitDafnyFromTs(
    `
      import { type AgentMessage, type AssistantMessage, isRetryable } from "./msg.ts";
      //@ declare-type AgentMessage { role: string }
      //@ declare-type AssistantMessage = AgentMessage

      export function checkMsg(m: AgentMessage): boolean {
        //@ verify
        return isRetryable(m);
      }
    `,
    {
      "msg.ts": `
        export interface AgentMessage { role: string; }
        export type AssistantMessage = AgentMessage;
        export function isRetryable(message: AssistantMessage): boolean {
          return message.role === "assistant";
        }
      `,
    },
  );

  assert.match(dfy, /type AssistantMessage = AgentMessage/);
  assert.match(dfy, /function \{:axiom\} isRetryable\(message: AssistantMessage\): bool/);
});

test("collection aliases preserve declared nullable value/element types even under strictNullChecks: false", () => {
  for (const strictNullChecks of [false, true]) {
    const { raw, dfy } = emitDafnyFromTs(
      `
        export type NullableBag = Map<string, number | null>;
        export type ChainedBag = NullableBag;
        export type NullableSet = Set<string | null>;
        export type NullableRec = Record<string, number | null>;
        export type NullableDict = { [k: string]: number | null };

        export function readBag(m: ChainedBag, k: string): number {
          //@ verify
          const v = m.get(k);
          return v ?? 0;
        }

        export function hasNull(s: NullableSet): boolean {
          //@ verify
          return s.has(null);
        }

        export function readRec(r: NullableRec, d: NullableDict, k: string): number {
          //@ verify
          return (r[k] ?? 0) + (d[k] ?? 0);
        }
      `,
      {},
      { strictNullChecks },
    );

    const byName = new Map(raw.typeDecls.map(d => [d.name, d]));
    const optInt = { kind: "optional", inner: { kind: "int" }, absent: "null" };
    const optStr = { kind: "optional", inner: { kind: "string" }, absent: "null" };
    assert.deepEqual(byName.get("NullableBag")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.deepEqual(byName.get("ChainedBag")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.deepEqual(byName.get("NullableSet")?.aliasOfTy, { kind: "set", elem: optStr });
    assert.deepEqual(byName.get("NullableRec")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.deepEqual(byName.get("NullableDict")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.match(dfy, /type NullableBag = map<string, Option<int>>/);
    assert.match(dfy, /type NullableSet = set<Option<string>>/);
    assert.match(dfy, /type NullableRec = map<string, Option<int>>/);
    assert.match(dfy, /type NullableDict = map<string, Option<int>>/);
  }
});

test("//@ declare-type on an imported index-signature interface skips walking its hidden value type", () => {
  const { dfy } = emitDafnyFromTs(
    `
      import type { Dict } from "./dict.ts";
      //@ declare-type Dict = Record<string, number>

      export function lookup(d: Dict, k: string): number {
        //@ verify
        return d[k] ?? 0;
      }
    `,
    {
      "dict.ts": `
        export type Unsupported = [number, ...string[]];
        export interface Dict {
          [k: string]: Unsupported;
        }
      `,
    },
  );

  assert.match(dfy, /type Dict = map<string, int>/);
  assert.doesNotMatch(dfy, /Unsupported/);
});

test("destructuring { size } on a Map alias reads cardinality while Record alias keeps key deletion", () => {
  const { dfy } = emitDafnyFromTs(`
    export type Multiset = Map<string, number>;
    export type Counts = Record<string, number>;

    export function bagKeys(m: Multiset): number {
      //@ verify
      const { size } = m;
      return size;
    }

    export function dropKey(c: Counts, k: string): Counts {
      //@ verify
      const { [k]: _, ...rest } = c;
      return rest;
    }
  `);

  assert.match(dfy, /var size := \|m\|;/);
  assert.doesNotMatch(dfy, /"size" in m/);
  assert.match(dfy, /var rest := \(map k' \| k' in c && k' != k :: c\[k'\]\);/);
});

test("generic collection alias wrappers preserve declared type arguments (paired true/false Dafny check)", () => {
  const optInt = { kind: "optional", inner: { kind: "int" }, absent: "null" };
  const optStr = { kind: "optional", inner: { kind: "string" }, absent: "null" };

  for (const strictNullChecks of [false, true]) {
    const { raw, dfy } = emitDafnyFromTs(
      `
        type Dict<T> = Map<string, T>;
        type Wrapped = Dict<number | null>;
        type Chained<T> = Dict<T | null>;
        type WrappedChained = Chained<number>;
        type Box<T> = Set<T>;
        type WrappedSet = Box<string | null>;
        type Rec<T> = Record<string, T>;
        type WrappedRec = Rec<number | null>;
        type Lit<T> = { [k: string]: T };
        type WrappedLit = Lit<number | null>;

        export function sizeNonNeg(m: Wrapped): number {
          //@ verify
          //@ ensures \\result >= 0
          return m.size;
        }

        export function readAll(
          a: WrappedChained,
          s: WrappedSet,
          r: WrappedRec,
          l: WrappedLit,
          k: string,
        ): number {
          //@ verify
          const v = (a.get(k) ?? 0) + (r[k] ?? 0) + (l[k] ?? 0);
          return s.has(null) ? v : v;
        }
      `,
      {},
      { strictNullChecks },
    );

    const byName = new Map(raw.typeDecls.map(d => [d.name, d]));
    assert.deepEqual(byName.get("Wrapped")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.deepEqual(byName.get("WrappedChained")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.deepEqual(byName.get("WrappedSet")?.aliasOfTy, { kind: "set", elem: optStr });
    assert.deepEqual(byName.get("WrappedRec")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.deepEqual(byName.get("WrappedLit")?.aliasOfTy, { kind: "map", key: { kind: "string" }, value: optInt });
    assert.match(dfy, /type Wrapped = map<string, Option<int>>/);
    assert.match(dfy, /type WrappedChained = map<string, Option<int>>/);
    assert.match(dfy, /type WrappedSet = set<Option<string>>/);
    assert.match(dfy, /type WrappedRec = map<string, Option<int>>/);
    assert.match(dfy, /type WrappedLit = map<string, Option<int>>/);
  }

  // Paired acceptance check on the exact same `Dict<number | null>` under
  // `strictNullChecks: false`: the true claim (`m.size >= 0`) verifies in
  // Dafny, while the false claim (`m.get(k) !== null`) reaches Dafny and fails.
  const runDafny = (code: string) => {
    const { dfy } = emitDafnyFromTs(code, {}, { strictNullChecks: false });
    const dir = mkdtempSync(path.join(tmpdir(), "lsc-generic-wrap-"));
    try {
      const dfyPath = path.join(dir, "main.dfy");
      writeFileSync(dfyPath, dfy, "utf8");
      return spawnSync("dafny", ["verify", "--verification-time-limit", "15", dfyPath], {
        encoding: "utf8",
        timeout: 60_000,
      });
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  };

  const trueRes = runDafny(`
    type Dict<T> = Map<string, T>;
    type Wrapped = Dict<number | null>;

    export function sizeNonNeg(m: Wrapped): number {
      //@ verify
      //@ ensures \\result >= 0
      return m.size;
    }
  `);
  assert.ifError(trueRes.error);
  assert.equal(trueRes.status, 0, trueRes.stdout + trueRes.stderr);

  const falseRes = runDafny(`
    type Dict<T> = Map<string, T>;
    type Wrapped = Dict<number | null>;

    export function neverNull(m: Wrapped, k: string): boolean {
      //@ verify
      //@ requires m.has(k)
      //@ ensures \\result === true
      return m.get(k) !== null;
    }
  `);
  assert.ifError(falseRes.error);
  assert.notEqual(falseRes.status, 0, "Dafny must reject false non-null claim on Dict<number | null>");

  // Default type parameter referencing an earlier parameter (`V = T`) must
  // resolve in the callee's parameter scope, not the caller's.
  const defaultTrueRes = runDafny(`
    type Dict<T, V = T> = Map<string, V>;
    type Counts = Dict<number | null>;

    export function sizeNonNeg(m: Counts): number {
      //@ verify
      //@ ensures \\result >= 0
      return m.size;
    }
  `);
  assert.ifError(defaultTrueRes.error);
  assert.equal(defaultTrueRes.status, 0, defaultTrueRes.stdout + defaultTrueRes.stderr);

  const defaultFalseRes = runDafny(`
    type Dict<T, V = T> = Map<string, V>;
    type Counts = Dict<number | null>;

    export function neverNull(m: Counts, k: string): boolean {
      //@ verify
      //@ requires m.has(k)
      //@ ensures \\result === true
      return m.get(k) !== null;
    }
  `);
  assert.ifError(defaultFalseRes.error);
  assert.notEqual(defaultFalseRes.status, 0, "Dafny must reject false non-null claim on Dict<T, V = T>");

  // Indexed access inside generic wrapper (`Dict<Row["val"] | null>`) must
  // preserve the explicit `| null` under `strictNullChecks: false`, and
  // `Groups<Row["id"]>` must emit valid Dafny.
  const indexedTrueRes = runDafny(`
    interface Row { id: number; val: number; }
    type Dict<T> = Map<string, T>;
    type Wrapped = Dict<Row["val"] | null>;
    type Groups<T> = Map<string, Set<T>>;
    type WrappedGroups = Groups<Row["id"]>;

    export function sizeNonNeg(m: Wrapped, g: WrappedGroups): number {
      //@ verify
      //@ ensures \\result >= 0
      return m.size + g.size;
    }
  `);
  assert.ifError(indexedTrueRes.error);
  assert.equal(indexedTrueRes.status, 0, indexedTrueRes.stdout + indexedTrueRes.stderr);

  const indexedFalseRes = runDafny(`
    interface Row { id: number; val: number; }
    type Dict<T> = Map<string, T>;
    type Wrapped = Dict<Row["val"] | null>;

    export function neverNull(m: Wrapped, k: string): boolean {
      //@ verify
      //@ requires m.has(k)
      //@ ensures \\result === true
      return m.get(k) !== null;
    }
  `);
  assert.ifError(indexedFalseRes.error);
  assert.notEqual(indexedFalseRes.status, 0, "Dafny must reject false non-null claim on Dict<Row['val'] | null>");

  // Instantiated generic interface property (`Box<number | null>["value"]`,
  // aliased `NumBox["value"]`, and nested `Outer<number | null>["inner"]["value"]`)
  // must preserve `Option<int>` instead of emitting an uninstantiated `T`.
  for (const strictNullChecks of [true, false]) {
    const { dfy } = emitDafnyFromTs(
      `
        interface Box<T> { value: T; }
        type NumBox = Box<number | null>;

        export function nonNull(x: Box<number | null>["value"]): boolean {
          //@ verify
          //@ ensures \\result === true
          return x !== null;
        }

        export function readAliased(x: NumBox["value"]): number {
          //@ verify
          return x ?? 0;
        }
      `,
      {},
      { strictNullChecks },
    );
    assert.match(dfy, /function nonNull\(x: Option<int>\): bool/);
    assert.match(dfy, /function readAliased\(x: Option<int>\): int/);
    assert.doesNotMatch(dfy, /\bx: T\b/);

    const dir = mkdtempSync(path.join(tmpdir(), "lsc-box-indexed-"));
    try {
      const dfyPath = path.join(dir, "main.dfy");
      writeFileSync(dfyPath, dfy, "utf8");
      const res = spawnSync("dafny", ["verify", "--verification-time-limit", "15", dfyPath], {
        encoding: "utf8",
        timeout: 60_000,
      });
      assert.ifError(res.error);
      assert.notEqual(res.status, 0, `Dafny must reject nonNull(x: Box<number | null>["value"]) (strictNullChecks=${strictNullChecks})`);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }

  // Nested generic owner preserves `Option<int>` under both strict and
  // non-strict null checks (never raw `T` or erased `int`).
  for (const strictNullChecks of [true, false]) {
    const { dfy: nestedDfy } = emitDafnyFromTs(
      `
        interface Outer<T> { inner: { value: T }; }
        export function readNested(x: Outer<number | null>["inner"]["value"]): number {
          //@ verify
          return x ?? 0;
        }
      `,
      {},
      { strictNullChecks },
    );
    assert.match(nestedDfy, /function readNested\(x: Option<int>\): int/);
  }

  // Inherited fields from generic base interfaces (both non-dependent
  // `val: number | null` and generic-dependent `data: T` / multi-level
  // `Mid<U> extends Base<U | null>`) must preserve `Option<int>` under
  // `strictNullChecks: false`.
  const inheritedTrueRes = runDafny(`
    interface Base<T> { val: number | null; data: T; }
    interface Child extends Base<string> {}
    interface NullableChild extends Base<number | null> {}
    interface Mid<U> extends Base<U | null> {}
    interface Leaf extends Mid<number> {}
    type Dict<T> = Map<string, T>;
    type WrappedVal = Dict<Child["val"]>;
    type WrappedData = Dict<NullableChild["data"]>;
    type WrappedLeaf = Dict<Leaf["data"]>;

    export function sizesNonNeg(a: WrappedVal, b: WrappedData, c: WrappedLeaf): number {
      //@ verify
      //@ ensures \\result >= 0
      return a.size + b.size + c.size;
    }
  `);
  assert.ifError(inheritedTrueRes.error);
  assert.equal(inheritedTrueRes.status, 0, inheritedTrueRes.stdout + inheritedTrueRes.stderr);

  for (const [label, wrappedDef] of [
    ["Child['val']", 'type Wrapped = Dict<Child["val"]>;'],
    ["NullableChild['data']", 'type Wrapped = Dict<NullableChild["data"]>;'],
    ["Leaf['data']", 'type Wrapped = Dict<Leaf["data"]>;'],
  ] as const) {
    const inheritedFalseRes = runDafny(`
      interface Base<T> { val: number | null; data: T; }
      interface Child extends Base<string> {}
      interface NullableChild extends Base<number | null> {}
      interface Mid<U> extends Base<U | null> {}
      interface Leaf extends Mid<number> {}
      type Dict<T> = Map<string, T>;
      ${wrappedDef}

      export function neverNull(m: Wrapped, k: string): boolean {
        //@ verify
        //@ requires m.has(k)
        //@ ensures \\result === true
        return m.get(k) !== null;
      }
    `);
    assert.ifError(inheritedFalseRes.error);
    assert.notEqual(inheritedFalseRes.status, 0, `Dafny must reject false non-null claim on Dict<${label}>`);
  }

  // Class indexed access (`Entry["value"]`, `GetterEntry["value"]`) must pick
  // the instance member and skip static fields/getters sharing the same name.
  for (const strictNullChecks of [true, false]) {
    const { dfy } = emitDafnyFromTs(
      `
        class Entry {
          static value: number = 0;
          value: number | null = null;
        }
        class GetterEntry {
          static get value(): number { return 0; }
          get value(): number | null { return null; }
        }

        export function nonNull(x: Entry["value"]): boolean {
          //@ verify
          //@ ensures \\result === true
          return x !== null;
        }

        export function readGetter(x: GetterEntry["value"]): number {
          //@ verify
          return x ?? 0;
        }
      `,
      {},
      { strictNullChecks },
    );
    assert.match(dfy, /function nonNull\(x: Option<int>\): bool/);
    assert.match(dfy, /function readGetter\(x: Option<int>\): int/);

    const dir = mkdtempSync(path.join(tmpdir(), "lsc-class-static-indexed-"));
    try {
      const dfyPath = path.join(dir, "main.dfy");
      writeFileSync(dfyPath, dfy, "utf8");
      const res = spawnSync("dafny", ["verify", "--verification-time-limit", "15", dfyPath], {
        encoding: "utf8",
        timeout: 60_000,
      });
      assert.ifError(res.error);
      assert.notEqual(res.status, 0, `Dafny must reject nonNull(x: Entry["value"]) (strictNullChecks=${strictNullChecks})`);
    } finally {
      rmSync(dir, { recursive: true, force: true });
    }
  }
});

test("non-collection default-lib generic aliases (e.g. PromiseFulfilledResult) are not rejected as collection aliases", () => {
  const { raw, dfy } = emitDafnyFromTs(`
    type Success<T> = PromiseFulfilledResult<T>;
    type Result = Success<number>;

    export function getValue(r: Result): number {
      //@ verify
      return r.value;
    }
  `);

  const byName = new Map(raw.typeDecls.map(d => [d.name, d]));
  assert.equal(byName.get("Result")?.kind, "record");
  assert.match(dfy, /datatype Result = Result\(/);
  assert.match(dfy, /r\.value/);
});
