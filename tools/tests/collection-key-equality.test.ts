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
    {
      name: "inline new Set().add([1]).has([1]) bypass (P1)",
      code: `
        //@ ensures \\result === true
        export function f(): boolean {
          return new Set().add([1]).has([1]);
        }
      `,
      pattern: /Set element type .* compared by reference/,
    },
    {
      name: "inline new Map().set([1], 1).has([1]) bypass (P1)",
      code: `
        //@ ensures \\result === true
        export function f(): boolean {
          return new Map().set([1], 1).has([1]);
        }
      `,
      pattern: /Map key type .* compared by reference/,
    },
    {
      name: "generic type param shadowing primitive alias (P1)",
      code: `
        type K = string;
        export function single<K>(x: K): Set<K> {
          return new Set<K>([x]);
        }
      `,
      pattern: /Set element type K is compared by reference/,
    },
    {
      name: "generic type param shadowing primitive alias in Set spread",
      code: `
        type K = string;
        export function dedup<K>(xs: K[]): K[] {
          return [...new Set(xs)];
        }
      `,
      pattern: /Spreading new Set\(\.\.\.\) into an array requires value-equality elements/,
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

test("accepts value-equality Set/Map keys, non-primitive Map values, contextual empty collections (including new Set([])), and ghost Sets", () => {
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
      const s: Set<string> = new Set([]);
      const opt: Set<string> | undefined = s.size === 0 ? new Set([]) : undefined;
      const _n = opt ? opt.size : 0;
      return {
        byUser: new Map(),
        byColor: new Map(),
        flags: new Set([]),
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

test("linear-time validation on deep diamond DAG of nested records (P2)", () => {
  const depth = 22;
  const decls = ["interface R0 { x: number; }"];
  for (let i = 1; i <= depth; i++) {
    decls.push(`interface R${i} { a: R${i - 1}; b: R${i - 1}; }`);
  }
  const code = `${decls.join("\n")}\nexport function f(r: R${depth}): number { return r.a.a ? 1 : 0; }\n`;
  const start = performance.now();
  const mod = resolveTs(code, "diamond-dag.ts");
  const elapsedMs = performance.now() - start;
  assert.equal(mod.functions.length, 1);
  assert.ok(elapsedMs < 2000, `expected linear traversal on depth-${depth} DAG, took ${elapsedMs.toFixed(1)}ms`);
});
