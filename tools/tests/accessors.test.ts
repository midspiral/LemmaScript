import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";

function extract(source: string, dependencies: Record<string, string> = {}) {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, moduleResolution: ModuleResolutionKind.NodeJs,
    lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  for (const [name, text] of Object.entries(dependencies)) project.createSourceFile(`/${name}`, text);
  const file = project.createSourceFile("/main.ts", source);
  assert.deepEqual(project.getPreEmitDiagnostics().map(d => d.getMessageText()), [], "valid TypeScript");
  return extractModule(file);
}

const counter = `export class Counter { n = 0; get next(): number { return ++this.n; } }`;

test("getters cannot become stored fields, including inherited/imported and spec-only access", () => {
  for (const setup of [counter, `${counter}\nclass Child extends Counter {}`]) {
    const type = setup.includes("Child") ? "Child" : "Counter";
    assert.throws(() => extract(`${setup}
//@ ensures c.next === c.next
export function same(c: ${type}): boolean { return true; }
`), /Accessor 'next'/);
  }
  assert.throws(() => extract(`import { Counter } from './counter';
export function same(c: Counter): boolean { return c.next === c.next; }`,
    { "counter.ts": counter }), /Accessor 'next'/);
});

test("object literal accessors and accessor discriminants cannot be dropped", () => {
  assert.throws(() => extract(`export function make() { return { get next() { return 1; } }; }`), /Accessor 'next'/);
  assert.throws(() => extract(`interface A { get kind(): "a"; n: number }
interface B { kind: "b" }
type Choice = A | B;
export function read(c: Choice) { return c.kind === "a"; }`), /Accessor 'kind'/);
});

test("static reads and writes, including indexed access, cannot bypass the accessor check", () => {
  const cls = `class C { static get next() { return 1; } static set next(n: number) {} }`;
  for (const body of ['return C.next;', 'return C["next"];', 'const key = "next"; return C[key];', 'C.next = 2; return 0;', 'C["next"] = 2; return 0;']) {
    assert.throws(() => extract(`${cls} export function read() { ${body} }`), /Accessor 'next'/);
  }
});

test("unused accessors remain outside a selectively verified surface", () => {
  assert.doesNotThrow(() => extract(`${counter}
type Unused = Counter;
interface AlsoUnused { get next(): number }
export function selected() {
 //@ verify
 return 1;
}`));
  assert.doesNotThrow(() => extract(`class C { next = 1; }
export function read(c: C) { return c.next; }`));
});


test("selected class methods and setter-only literals reject accessors", () => {
  assert.throws(() => extract(`class C {
    get next() { return 1; }
    read() {
      //@ verify
      return 0;
    }
  }`), /Accessor 'next'/);
  assert.throws(() => extract(`export function make() { return { set next(n: number) {} }; }`), /Accessor 'next'/);
});
