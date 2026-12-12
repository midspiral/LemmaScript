import { test } from "node:test";
import assert from "node:assert/strict";
import { parseExpr } from "../src/specparser.ts";

// A string literal in a //@ contract must denote exactly the same characters
// as the identical literal in the TypeScript function body. The function body
// is parsed by TypeScript and already accepts the full set of JS escapes, so
// the spec tokenizer must decode the same set (#479).
function strValue(spec: string): string {
  const ast = parseExpr(`x === ${spec}`) as unknown as { right: { kind: string; value: string } };
  assert.equal(ast.right.kind, "str");
  return ast.right.value;
}

test("spec strings decode the numeric escapes accepted by TypeScript literals", () => {
  assert.equal(strValue('"\\u00a0"'), "\u00a0");
  assert.equal(strValue('"\\u0041\\u0042"'), "AB");
  assert.equal(strValue('"\\x41\\x42"'), "AB");
  assert.equal(strValue('"\\x7f\\u0085\\u2028"'), "\x7f\u0085\u2028");
  assert.equal(strValue('"\\b\\f\\v"'), "\b\f\v");
});

test("spec strings decode bracketed code-point escapes and surrogate pairs", () => {
  assert.equal(strValue('"\\u{1F600}"'), "\u{1F600}");
  assert.equal(strValue('"\\u{41}"'), "A");
  assert.equal(strValue('"\\uD83D\\uDE00"'), "\u{1F600}");
  assert.equal(strValue('"a\\u{1F600}b"'), "a\u{1F600}b");
});

test("the standard escapes and quote/backslash decoding are unchanged", () => {
  assert.equal(strValue('"\\n\\r\\t\\0"'), "\n\r\t\0");
  assert.equal(strValue('"\\\\\\"\\\'"'), '\\"\'');
  assert.equal(strValue("'\\\\\\''"), "\\'");
  assert.equal(strValue('"plain"'), "plain");
});

test("malformed numeric and surrogate escapes fail closed", () => {
  for (const spec of [
    '"\\u12"',        // too few hex digits
    '"\\uZZZZ"',      // non-hex digits
    '"\\x4"',         // too few hex digits
    '"\\xGG"',        // non-hex digits
    '"\\u{}"',        // empty code point
    '"\\u{110000}"',  // beyond Unicode range
    '"\\u{D800}"',    // surrogate as a code point
    '"\\uD800"',      // unpaired high surrogate
    '"\\uDE00"',      // unpaired low surrogate
    '"\\q"',          // unknown escape (pre-existing behaviour)
  ]) {
    assert.throws(() => parseExpr(`x === ${spec}`), undefined, spec);
  }
});
