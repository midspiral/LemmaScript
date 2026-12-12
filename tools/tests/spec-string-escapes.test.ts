import { test } from "node:test";
import assert from "node:assert/strict";
import { parseExpr } from "../src/specparser.ts";
import { parseSpecType } from "../src/spec-type.ts";
import { decodeSpecStringEscape } from "../src/spec-type-parser.ts";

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
  assert.equal(strValue('"\\0a"'), "\0a");
  assert.equal(strValue('"\\\\\\"\\\'"'), '\\"\'');
  assert.equal(strValue("'\\\\\\''"), "\\'");
  assert.equal(strValue('"plain"'), "plain");
});

test("malformed numeric, surrogate, legacy octal, and unterminated strings fail closed", () => {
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
    '"\\00"',         // legacy octal escape
    '"\\01"',         // legacy octal escape
    '"\\08"',         // \0 followed by decimal digit (strict-mode error)
    '"\\1"',          // legacy octal escape
    '"\\q"',          // unknown escape (pre-existing behaviour)
    '"unterminated',  // unterminated double-quoted literal
    "'unterminated",  // unterminated single-quoted literal
    '"trailing\\',    // unterminated escape at EOF
    '"raw\nnewline"', // unescaped LF
    '"raw\rcr"',      // unescaped CR
    '"raw\u2028ls"',  // unescaped U+2028
    '"raw\u2029ps"',  // unescaped U+2029
  ]) {
    assert.throws(() => parseExpr(`x === ${spec}`), undefined, spec);
  }
});

test("decodeSpecStringEscape is shared between spec expressions and spec types", () => {
  assert.deepEqual(decodeSpecStringEscape(String.raw`\u00a0`, 0), { kind: "ok", codePoint: 0xa0, next: 6 });
  assert.deepEqual(decodeSpecStringEscape(String.raw`\u{1F600}`, 0), { kind: "ok", codePoint: 0x1f600, next: 9 });
  assert.deepEqual(decodeSpecStringEscape(String.raw`\uD83D\uDE00`, 0), { kind: "ok", codePoint: 0x1f600, next: 12 });
  assert.equal(decodeSpecStringEscape(String.raw`\01`, 0).kind, "err");

  for (const lit of [
    String.raw`"a\\b"`,
    String.raw`"c\"d"`,
    String.raw`'a\'b'`,
    String.raw`"\n\r\t\b\f\v\0"`,
    String.raw`"\0a"`,
    String.raw`"\x00\x41\x7f\xff"`,
    String.raw`"\u00a0\u00e9\u2603"`,
    String.raw`"\u{61}\u{000042}\u{2603}"`,
  ]) {
    const ty = parseSpecType(`${lit} | "__other__"`);
    assert.equal(ty.kind, "string");
    assert.ok(ty.values);
    assert.equal(strValue(lit), ty.values[0], `spec expr and spec type diverged on ${lit}`);
  }
});
