import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget, ModuleResolutionKind } from "ts-morph";
import { extractModule } from "../src/extract.ts";
import { resolveModule } from "../src/resolve.ts";

function extract(source: string, dependencies: Record<string, string> = {}) {
  const project = new Project({ useInMemoryFileSystem: true, compilerOptions: {
    strict: true, target: ScriptTarget.ESNext, moduleResolution: ModuleResolutionKind.NodeJs,
    lib: ["lib.esnext.d.ts"], types: [], skipLibCheck: true,
  } });
  for (const [name, text] of Object.entries(dependencies)) project.createSourceFile(`/${name}`, text);
  const file = project.createSourceFile("/main.ts", source);
  assert.deepEqual(project.getPreEmitDiagnostics().map(d => d.getMessageText()), [], "valid TypeScript");
  return resolveModule(extractModule(file));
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

test("accessor implementations cannot be erased into stored fields or discriminants", () => {
  assert.throws(() => extract(`interface Value { next: number }
export function make(): Value { return { get next() { return 1; } }; }`), /Accessor 'next'/);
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


test("selected methods reject accessor uses and setter-only literals cannot become data", () => {
  assert.throws(() => extract(`class C {
    get next() { return 1; }
    read() {
      //@ verify
      return this.next;
    }
  }`), /Accessor 'next'/);
  assert.throws(() => extract(`interface Value { next: number }
export function make(): Value { return { set next(n: number) {} }; }`), /Accessor 'next'/);
});


test("unused accessors do not block stored fields, including methods and inheritance", () => {
  for (const setup of [counter, `${counter}\nclass Child extends Counter {}`]) {
    const type = setup.includes("Child") ? "Child" : "Counter";
    const mod = extract(`${setup}
//@ ensures \\result === c.n
export function read(c: ${type}): number { return c.n; }`);
    const decl = mod.typeDecls.find(d => d.name === type)!;
    assert.deepEqual(decl.fields?.map(f => f.name), ["n"]);
    assert.deepEqual(decl.accessors, ["next"]);
  }
  assert.doesNotThrow(() => extract(`class Counter {
    n = 0;
    get next() { return ++this.n; }
    read() {
      //@ verify
      //@ ensures \\result === this.n
      return this.n;
    }
  }`));
  assert.throws(() => extract(`class Base { get next() { return 1; } }
class Child extends Base {
  check() {
    //@ verify
    //@ ensures this.next === this.next
    return true;
  }
}`), /Accessor 'next'/);
});

test("the collapsed-union pre-scan permits unreachable accessor declarations", () => {
  assert.doesNotThrow(() => extract(`type Unused = | { get kind(): "a"; n: number };
export function selected() {
  //@ verify
  return 1;
}`));
  assert.doesNotThrow(() => extract(`type Choice = | { get kind(): "a"; n: number };
//@ ensures \\result === c.n
export function read(c: Choice) { return c.n; }`));
  assert.throws(() => extract(`type Choice = | { get kind(): "a"; n: number };
//@ ensures c.kind === "a"
export function read(c: Choice) { return c.n; }`), /Accessor 'kind'/);
});

test("specification access and record copying cannot read omitted accessors", () => {
  for (const spec of ['c.next === c.next', 'c["next"] === c["next"]']) {
    assert.throws(() => extract(`${counter}
//@ ensures ${spec}
export function read(c: Counter) { return c.n; }`), /Accessor 'next'/);
  }
  for (const expr of ['{ ...c }', '{ ...c, ...c }']) {
    assert.throws(() => extract(`${counter}
export function clone(c: Counter) { return ${expr}; }`), /Accessor 'next'/);
  }
  assert.doesNotThrow(() => extract(`${counter}
//@ ensures c["n"] === c["n"]
export function read(c: Counter) { return c.n; }`));
});

test("known accessor execution in bindings and wrapped receivers is rejected", () => {
  assert.throws(() => extract(`export function read({ next }: { get next(): number }) { return next; }`), /Accessor 'next'/);
  assert.throws(() => extract(`class C { static get next() { return 1; } }
export function read() { const { next } = C; return next; }`), /Accessor 'next'/);
  assert.doesNotThrow(() => extract(`${counter}
export function read(c: Counter) { const { n } = c; return n; }`));
  assert.throws(() => extract(`class Holder { static get obj() { return { n: 0 }; } }
export function write() { (Holder.obj).n = 2; }`), /Accessor 'obj'/);
});

test("typed object literals retain unused accessors without materializing their values", () => {
  const mod = extract(`interface Counter { n: number; get next(): number }
export function make(n: number): Counter { return { n, get next() { return this.n + 1; } }; }
export function read(n: number) {
  const c: Counter = { n, get next() { return this.n + 1; } };
  return c.n;
}`);
  assert.deepEqual(mod.typeDecls.find(d => d.name === "Counter")?.fields?.map(f => f.name), ["n"]);
  assert.throws(() => extract(`interface Counter { n: number; get next(): number }
//@ ensures \\result.next === \\result.next
export function make(n: number): Counter { return { n, get next() { return this.n + 1; } }; }`), /Accessor 'next'/);
});
