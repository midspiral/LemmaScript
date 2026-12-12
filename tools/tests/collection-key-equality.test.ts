import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";

function resolveTs(tsText: string, fileName: string) {
  const project = new Project({
    compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true },
    useInMemoryFileSystem: true,
  });
  const sf = project.createSourceFile(fileName, tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS in ${fileName}: ${JSON.stringify(diags)}`);
  return resolveModule(extractModule(sf));
}

test("rejects #468 repro: Set<number[]> and Map<number[], number>", () => {
  assert.throws(
    () => resolveTs(`
      //@ ensures \\result === true
      export function setArr(): boolean {
        const s = new Set<number[]>();
        s.add([1]);
        return s.has([1]);
      }
    `, "set-arr.ts"),
    /Set element type .* compared by reference in JavaScript/,
  );

  assert.throws(
    () => resolveTs(`
      //@ ensures \\result === true
      export function mapArr(): boolean {
        const m = new Map<number[], number>();
        m.set([1], 10);
        return m.has([1]);
      }
    `, "map-arr.ts"),
    /Map key type .* compared by reference in JavaScript/,
  );
});

test("rejects reference-compared Set elements and Map keys across types and positions", () => {
  const cases: { name: string; code: string; pattern: RegExp }[] = [
    {
      name: "record Set element",
      code: `
        interface Pair { a: number; b: number; }
        export function f(s: Set<Pair>, p: Pair): boolean { return s.has(p); }
      `,
      pattern: /Set element type Pair is compared by reference/,
    },
    {
      name: "record Map key",
      code: `
        interface Pair { a: number; b: number; }
        export function f(m: Map<Pair, number>, p: Pair): boolean { return m.has(p); }
      `,
      pattern: /Map key type Pair is compared by reference/,
    },
    {
      name: "discriminated union Set element",
      code: `
        type Shape = { kind: "a"; x: number } | { kind: "b"; y: string };
        export function f(s: ReadonlySet<Shape>, x: Shape): boolean { return s.has(x); }
      `,
      pattern: /Set element type Shape is compared by reference/,
    },
    {
      name: "tuple Set element",
      code: `
        export function f(s: Set<[number, string]>): number { return s.size; }
      `,
      pattern: /Set element type .* compared by reference/,
    },
    {
      name: "nested Set<Set<string>>",
      code: `
        export function f(s: Set<Set<string>>): number { return s.size; }
      `,
      pattern: /Set element type .* compared by reference/,
    },
    {
      name: "nested Map<Map<string, number>, number>",
      code: `
        export function f(m: ReadonlyMap<Map<string, number>, number>): number { return m.size; }
      `,
      pattern: /Map key type .* compared by reference/,
    },
    {
      name: "type alias to array in Set",
      code: `
        type Vec = number[];
        export function f(s: Set<Vec>): number { return s.size; }
      `,
      pattern: /Set element type .* compared by reference/,
    },
    {
      name: "Set<number[]> inside record field",
      code: `
        interface Box { seen: Set<number[]>; }
        export function f(b: Box): number { return b.seen.size; }
      `,
      pattern: /Set element type .* compared by reference/,
    },
    {
      name: "Map<number[], string> inside array parameter",
      code: `
        export function f(ms: Map<number[], string>[]): number { return ms.length; }
      `,
      pattern: /Map key type .* compared by reference/,
    },
    {
      name: "new Set(arrOfArrays) via setFromArray",
      code: `
        export function f(xs: number[][]): number {
          const s = new Set(xs);
          return s.size;
        }
      `,
      pattern: /Set element type .* compared by reference/,
    },
    {
      name: "unconstrained generic key type parameter",
      code: `
        export function f<K>(s: Set<K>): number { return s.size; }
      `,
      pattern: /Set element type K is compared by reference/,
    },
    {
      name: "class field with Map<number[], number>",
      code: `
        export class Cache {
          m: Map<number[], number>;
          constructor(m: Map<number[], number>) { this.m = m; }
          //@ verify
          size(): number { return this.m.size; }
        }
      `,
      pattern: /Map key type .* compared by reference/,
    },
    {
      name: "untyped new Map() local",
      code: `
        export function f(): number {
          const m = new Map();
          return m.size;
        }
      `,
      pattern: /Map key type unknown is compared by reference/,
    },
  ];

  for (const c of cases) {
    assert.throws(
      () => resolveTs(c.code, `${c.name.replace(/\W+/g, "-")}.ts`),
      c.pattern,
      `expected rejection for: ${c.name}`,
    );
  }
});

test("accepts value-equality Set/Map keys, non-primitive Map values, contextual empty collections, and ghost Sets", () => {
  const mod = resolveTs(`
    type Color = "red" | "blue";
    type UserId = string;
    interface Pair { a: number; b: number; }
    interface State {
      byUser: Map<UserId, number[]>;
      byColor: Map<Color, Pair>;
      flags: Set<boolean>;
      nums: Set<number>;
      optKeys: Set<string | undefined>;
    }

    export function initState(): State {
      return {
        byUser: new Map(),
        byColor: new Map(),
        flags: new Set(),
        nums: new Set([1, 2]),
        optKeys: new Set(),
      };
    }

    export function withGhostPairSet(n: number): number {
      //@ ghost let seen = new Set<Pair>()
      //@ ghost seen = seen.add({a: n, b: n})
      return n;
    }
  `, "valid-collections.ts");

  assert.equal(mod.functions.length, 2);
});
