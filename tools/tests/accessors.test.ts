import { test } from "node:test";
import assert from "node:assert/strict";
import { Project, ScriptTarget } from "ts-morph";
import { extractModule } from "../src/extract.ts";

function extract(tsText: string) {
  const project = new Project({
    useInMemoryFileSystem: true,
    compilerOptions: {
      strict: true,
      target: ScriptTarget.ESNext,
      lib: ["lib.esnext.d.ts"],
      types: [],
      skipLibCheck: true,
    },
  });
  const sf = project.createSourceFile("/accessors.ts", tsText, { overwrite: true });
  const diags = project.getPreEmitDiagnostics().map(d => d.getMessageText());
  assert.deepEqual(diags, [], `invalid TS: ${JSON.stringify(diags)}`);
  return extractModule(sf);
}

test("rejects class with get accessor used as parameter type (#464)", () => {
  assert.throws(() => extract(`
class Counter {
  n = 0;
  get next(): number {
    this.n = this.n + 1;
    return this.n;
  }
}

//@ ensures \\result === true
export function same(c: Counter): boolean {
  return c.next === c.next;
}
`), /next/);
});

test("rejects class with set accessor used as parameter type (#464)", () => {
  assert.throws(() => extract(`
class Box {
  _v = 0;
  set value(x: number) {
    this._v = x;
  }
}

export function read(b: Box): number {
  return b._v;
}
`), /value/);
});

test("rejects selected verified class declaring get or set accessor (#464)", () => {
  assert.throws(() => extract(`
export class Counter {
  n = 0;
  get next(): number {
    this.n = this.n + 1;
    return this.n;
  }
  //@ verify
  //@ ensures \\result >= 0
  getN(): number {
    return this.n;
  }
}
`), /Counter.*get.*next/);

  assert.throws(() => extract(`
export class Box {
  n = 0;
  set val(x: number) {
    this.n = x;
  }
  //@ verify
  getN(): number {
    return this.n;
  }
}
`), /Box.*set.*val/);
});

test("rejects object literal with get or set accessor (#464)", () => {
  assert.throws(() => extract(`
interface Value { readonly number: number; }
export function make(): Value {
  let n = 0;
  const v: Value = {
    get number(): number {
      n = n + 1;
      return n;
    },
  };
  return v;
}
`), /Object literal get accessor 'number'/);

  assert.throws(() => extract(`
export function makeSet(): number {
  let n = 0;
  const v = {
    set x(val: number) {
      n = val;
    },
  };
  return n;
}
`), /Object literal set accessor 'x'/);
});

test("rejects reading a static getter on a class (#464)", () => {
  assert.throws(() => extract(`
class Global {
  static _n = 0;
  static get tick(): number {
    Global._n = Global._n + 1;
    return Global._n;
  }
}

export function same(): boolean {
  return Global.tick === Global.tick;
}
`), /Global\.tick/);
});

test("allows unrelated unverified class with getter in selective //@ verify file (#464)", () => {
  const mod = extract(`
class Unrelated {
  n = 0;
  get next(): number {
    this.n = this.n + 1;
    return this.n;
  }
}

//@ verify
//@ ensures \\result === x + 1
export function inc(x: number): number {
  return x + 1;
}
`);
  assert.equal(mod.functions.length, 1);
  assert.equal(mod.functions[0].name, "inc");
});
