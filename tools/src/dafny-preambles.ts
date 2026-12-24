/**
 * Built-in Dafny helper preambles — single source of truth for both
 * `dafny-emit.ts` (emission) and `config.ts` (`dafny-preambles` validation).
 *
 * Each key is emitted in object-key order when requested by `needPreamble(key)`.
 * Profile-dependent entries take `utf16: boolean`.
 */

const POW2 = `function Pow2(n: int): int
  requires n >= 0
  decreases n
{
  if n == 0 then 1 else 2 * Pow2(n - 1)
}`;

const BIT_AND = `function BitAnd(x: int, y: int): int
  requires x >= 0 && y >= 0
  decreases x
{
  if x == 0 || y == 0 then 0
  else 2 * BitAnd(x / 2, y / 2) + (if x % 2 == 1 && y % 2 == 1 then 1 else 0)
}`;

const BIT_OR = `function BitOr(x: int, y: int): int
  requires x >= 0 && y >= 0
  decreases x
{
  if x == 0 then y
  else if y == 0 then x
  else 2 * BitOr(x / 2, y / 2) + (if x % 2 == 1 || y % 2 == 1 then 1 else 0)
}`;

const BIT_XOR = `function BitXor(x: int, y: int): int
  decreases (if x >= 0 then x else -x - 1)
{
  if x == 0 then y
  else if y == 0 then x
  else if x == -1 then -y - 1
  else if y == -1 then -x - 1
  else 2 * BitXor(x / 2, y / 2) + (if (x % 2) != (y % 2) then 1 else 0)
}`;

const JS_FLOOR_DIV = `function JSFloorDiv(a: int, b: int): int
  requires b != 0
{
  if b > 0 then
    if a >= 0 then a / b
    else -((-a - 1) / b) - 1
  else
    if a <= 0 then (-a) / (-b)
    else -((a - 1) / (-b)) - 1
}`;

const JS_REM = `function JSRem(a: int, b: int): int
  requires b != 0
{
  var r := (if a < 0 then -a else a) % (if b < 0 then -b else b);
  if a < 0 then -r else r
}`;

const JS_TRUNC_DIV = `function JSTruncDiv(a: int, b: int): int
  requires b != 0
{
  var q := (if a < 0 then -a else a) / (if b < 0 then -b else b);
  if (a < 0) != (b < 0) then -q else q
}`;

const JS_STRING_LT = `predicate JSStringLt(s: string, t: string)
  decreases |s|
{
  if |s| == 0 then |t| > 0
  else if |t| == 0 then false
  else if s[0] != t[0] then s[0] < t[0]
  else JSStringLt(s[1..], t[1..])
}`;

const FLOOR_REAL = `function FloorReal(x: real): int
{
  x.Floor
}`;

const CEIL_REAL = `function CeilReal(x: real): int
{
  if x == (x.Floor as real) then x.Floor
  else x.Floor + 1
}`;

const IS_SAFE_INTEGER_REAL = `predicate IsSafeIntegerReal(x: real)
{
  x.Floor as real == x && -9007199254740991 <= x.Floor <= 9007199254740991
}`;

const TRUNC_REAL = `function TruncReal(x: real): (t: int)
  ensures x >= 0.0 ==> t as real <= x < t as real + 1.0
  ensures x < 0.0 ==> t as real - 1.0 < x <= t as real
{
  if x >= 0.0 then x.Floor else -((-x).Floor)
}`;

const CALLBACK_INDICES = `function CallbackIndices(n: nat): (r: seq<int>)
  ensures |r| == n
  ensures forall i :: 0 <= i < n ==> r[i] == i
  ensures forall i :: i in r <==> 0 <= i < n
{
  if n == 0 then [] else CallbackIndices(n - 1) + [n - 1]
}`;

const SEQ_FILTER_SOME = `function SeqFilterSome<T>(xs: seq<Option<T>>): seq<T>
  ensures |SeqFilterSome(xs)| <= |xs|
{
  if |xs| == 0 then []
  else (if xs[0].Some? then [xs[0].value] else []) + SeqFilterSome(xs[1..])
}`;

const SEQ_FILTER = `function SeqFilter<T(!new)>(p: T -> bool, xs: seq<T>): seq<T>
  ensures |SeqFilter(p, xs)| <= |xs|
  ensures forall x :: x in SeqFilter(p, xs) <==> x in xs && p(x)
  ensures forall i :: 0 <= i < |SeqFilter(p, xs)| ==> SeqFilter(p, xs)[i] in xs
  decreases |xs|
{
  if |xs| == 0 then []
  else (if p(xs[0]) then [xs[0]] else []) + SeqFilter(p, xs[1..])
}`;

const SEQ_ALL = `predicate SeqAll<T>(xs: seq<T>, p: T -> bool)
  ensures SeqAll(xs, p) <==> (forall x :: x in xs ==> p(x))
  decreases |xs|
{
  |xs| == 0 || (p(xs[0]) && SeqAll(xs[1..], p))
}`;

const SEQ_FOLD_LEFT = `function SeqFoldLeft<T, A>(f: (A, T) -> A, init: A, xs: seq<T>): A
  decreases |xs|
{
  if |xs| == 0 then init
  else SeqFoldLeft(f, f(init, xs[0]), xs[1..])
}`;

const SEQ_FIND_INDEX = `function SeqFindIndex<T>(s: seq<T>, p: T -> bool): int
  ensures -1 <= SeqFindIndex(s, p) < |s|
  ensures SeqFindIndex(s, p) >= 0 ==> p(s[SeqFindIndex(s, p)])
  ensures SeqFindIndex(s, p) >= 0 ==>
    (forall i: nat :: i < SeqFindIndex(s, p) ==> !p(s[i]))
  ensures SeqFindIndex(s, p) == -1 ==> (forall i: nat :: i < |s| ==> !p(s[i]))
{
  SeqFindIndexFrom(s, p, 0)
}

function SeqFindIndexFrom<T>(s: seq<T>, p: T -> bool, from: nat): int
  requires from <= |s|
  ensures -1 <= SeqFindIndexFrom(s, p, from) < |s|
  ensures SeqFindIndexFrom(s, p, from) >= 0 ==>
    from <= SeqFindIndexFrom(s, p, from) && p(s[SeqFindIndexFrom(s, p, from)])
  ensures SeqFindIndexFrom(s, p, from) >= 0 ==>
    (forall i: nat :: from <= i < SeqFindIndexFrom(s, p, from) ==> !p(s[i]))
  ensures SeqFindIndexFrom(s, p, from) == -1 ==>
    (forall i: nat :: from <= i < |s| ==> !p(s[i]))
  decreases |s| - from
{
  if from >= |s| then -1
  else if p(s[from]) then from as int
  else SeqFindIndexFrom(s, p, from + 1)
}`;

const SEQ_INDEX_OF = `function SeqIndexOf<T(==)>(s: seq<T>, x: T): int
  ensures -1 <= SeqIndexOf(s, x) < |s|
  ensures SeqIndexOf(s, x) >= 0 ==> s[SeqIndexOf(s, x)] == x
  ensures SeqIndexOf(s, x) == -1 ==> x !in s
{
  SeqIndexOfFrom(s, x, 0)
}

function SeqIndexOfFrom<T(==)>(s: seq<T>, x: T, from: nat): int
  requires from <= |s|
  ensures -1 <= SeqIndexOfFrom(s, x, from) < |s|
  ensures SeqIndexOfFrom(s, x, from) >= 0 ==> s[SeqIndexOfFrom(s, x, from)] == x
  ensures SeqIndexOfFrom(s, x, from) == -1 ==> forall i :: from <= i < |s| ==> s[i] != x
  decreases |s| - from
{
  if from == |s| then -1
  else if s[from] == x then from as int
  else SeqIndexOfFrom(s, x, from + 1)
}`;

const SEQ_FIND_LAST_INDEX = `function SeqFindLastIndex<T>(s: seq<T>, p: T -> bool): int
  ensures -1 <= SeqFindLastIndex(s, p) < |s|
  ensures SeqFindLastIndex(s, p) >= 0 ==> p(s[SeqFindLastIndex(s, p)])
  ensures SeqFindLastIndex(s, p) >= 0 ==>
    (forall j: int :: SeqFindLastIndex(s, p) < j < |s| ==> !p(s[j]))
  ensures SeqFindLastIndex(s, p) == -1 ==> (forall i: nat :: i < |s| ==> !p(s[i]))
  decreases |s|
{
  if |s| == 0 then -1
  else if p(s[|s|-1]) then |s| - 1
  else SeqFindLastIndex(s[..|s|-1], p)
}`;

const SEQ_FIND = `function SeqFind<T>(s: seq<T>, p: T -> bool): Option<T>
  ensures SeqFind(s, p).Some? ==> p(SeqFind(s, p).value)
  ensures SeqFind(s, p).Some? ==> SeqFind(s, p).value in s
  ensures SeqFind(s, p).Some? ==>
    exists i: nat :: i < |s| && s[i] == SeqFind(s, p).value && p(s[i]) &&
                     (forall j: nat :: j < i ==> !p(s[j]))
  ensures SeqFind(s, p).None? ==> forall i :: 0 <= i < |s| ==> !p(s[i])
  decreases |s|
{
  if |s| == 0 then None
  else if p(s[0]) then Some(s[0])
  else SeqFind(s[1..], p)
}`;

const SEQ_FIND_LAST = `function SeqFindLast<T>(s: seq<T>, p: T -> bool): Option<T>
  ensures SeqFindLast(s, p).Some? ==> p(SeqFindLast(s, p).value)
  ensures SeqFindLast(s, p).Some? ==> SeqFindLast(s, p).value in s
  ensures SeqFindLast(s, p).Some? ==>
    exists i: nat :: i < |s| && s[i] == SeqFindLast(s, p).value && p(s[i]) &&
                     (forall j: nat :: i < j < |s| ==> !p(s[j]))
  ensures SeqFindLast(s, p).None? ==> forall i :: 0 <= i < |s| ==> !p(s[i])
  decreases |s|
{
  if |s| == 0 then None
  else if p(s[|s|-1]) then Some(s[|s|-1])
  else SeqFindLast(s[..|s|-1], p)
}`;

const SEQ_FLATTEN = `function SeqFlatten<T>(s: seq<seq<T>>): seq<T>
  decreases |s|
{
  if |s| == 0 then []
  else s[0] + SeqFlatten(s[1..])
}`;

const SEQ_JOIN = `function SeqJoin(s: seq<string>, sep: string): string
  decreases |s|
{
  if |s| == 0 then ""
  else if |s| == 1 then s[0]
  else s[0] + sep + SeqJoin(s[1..], sep)
}`;

const SAFE_SLICE = `function NormalizeSliceIndex(n: nat, i: int): int
  ensures 0 <= NormalizeSliceIndex(n, i) <= n as int
{
  if i < 0 then
    if n as int + i < 0 then 0 else n as int + i
  else if i > n as int then n as int
  else i
}

function SafeSlice<T>(s: seq<T>, lo: int, hi: int): seq<T>
  ensures |SafeSlice(s, lo, hi)| <= |s|
{
  var lo' := NormalizeSliceIndex(|s|, lo);
  var hi' := NormalizeSliceIndex(|s|, hi);
  if hi' < lo' then [] else s[lo'..hi']
}`;

const SEQ_SPLICE = `function SeqSplice<T>(s: seq<T>, start: int, deleteCount: int, items: seq<T>): seq<T>
  ensures |SeqSplice(s, start, deleteCount, items)| <= |s| + |items|
  ensures deleteCount <= 0 ==> |SeqSplice(s, start, deleteCount, items)| == |s| + |items|
{
  var actualStart := if start < 0 then (if |s| + start < 0 then 0 else |s| + start) else (if start > |s| then |s| else start);
  var remaining := |s| - actualStart;
  var actualDelete := if deleteCount <= 0 then 0 else if deleteCount > remaining then remaining else deleteCount;
  s[..actualStart] + items + s[actualStart + actualDelete..]
}`;

const SEQ_SPLICE_REMOVED = `function SeqSpliceRemoved<T>(s: seq<T>, start: int, deleteCount: int): seq<T>
  ensures |SeqSpliceRemoved(s, start, deleteCount)| <= |s|
{
  var actualStart := if start < 0 then (if |s| + start < 0 then 0 else |s| + start) else (if start > |s| then |s| else start);
  var remaining := |s| - actualStart;
  var actualDelete := if deleteCount <= 0 then 0 else if deleteCount > remaining then remaining else deleteCount;
  s[actualStart..actualStart + actualDelete]
}`;

const SEQ_AT = `function SeqAt<T>(s: seq<T>, i: int): Option<T>
{
  var idx := if i < 0 then |s| + i else i;
  if 0 <= idx < |s| then Some(s[idx]) else None
}`;

const STRING_AT = `function StringAt(s: string, i: int): Option<string>
{
  var idx := if i < 0 then |s| + i else i;
  if 0 <= idx < |s| then Some([s[idx]]) else None
}`;

const STRING_CHAR_AT = `function StringCharAt(s: string, i: int): string
  ensures 0 <= i < |s| ==> StringCharAt(s, i) == [s[i]]
  ensures (i < 0 || i >= |s|) ==> StringCharAt(s, i) == ""
{
  if 0 <= i < |s| then [s[i]] else ""
}`;

// First-occurrence string-to-string replacement when the replacement is a
// `$`-free literal (avoids scanning the replacement for `$` substitutions).
const STRING_REPLACE_LITERAL = `function StringReplaceLiteral(s: string, search: string, replacement: string): string
{
  var idx := StringIndexOf(s, search);
  if idx < 0 then s
  else s[..idx] + replacement + s[idx + |search|..]
}`;

// ECMA-262 GetSubstitution for plain string search (no capture groups):
// only `$$`, `$&`, `$\``, and `$'` expand; all other `$` sequences stay literal.
const STRING_SUBST = `function StringSubst(rep: string, m: string, pre: string, post: string): string
  decreases |rep|
  ensures '$' !in rep ==> StringSubst(rep, m, pre, post) == rep
{
  if |rep| == 0 then ""
  else if rep[0] == '$' && |rep| >= 2 && rep[1] in "$&\`'" then
    (if rep[1] == '$' then "$"
     else if rep[1] == '&' then m
     else if rep[1] == '\`' then pre
     else post)
    + StringSubst(rep[2..], m, pre, post)
  else [rep[0]] + StringSubst(rep[1..], m, pre, post)
}`;

// General first-occurrence string-to-string replacement with JS `$` substitution.
const STRING_REPLACE = `function StringReplace(s: string, search: string, replacement: string): string
{
  var idx := StringIndexOf(s, search);
  if idx < 0 then s
  else s[..idx] + StringSubst(replacement, search, s[..idx], s[idx + |search|..]) + s[idx + |search|..]
}`;

const STRING_SEARCH_POSITION = `function StringSearchPosition(s: string, position: int): nat
  ensures StringSearchPosition(s, position) <= |s|
{
  if position < 0 then 0 else if position > |s| then |s| else position
}`;

const STRING_STARTS_WITH_AT = `function StringStartsWithAt(s: string, sub: string, position: int): bool
{
  var start := StringSearchPosition(s, position);
  |sub| <= |s| - start && s[start..start + |sub|] == sub
}`;

const STRING_ENDS_WITH_AT = `function StringEndsWithAt(s: string, sub: string, position: int): bool
{
  var end := StringSearchPosition(s, position);
  |sub| <= end && s[end - |sub|..end] == sub
}`;

const STRING_INDEX_OF = `function StringIndexOf(s: string, sub: string): int
  ensures StringIndexOf(s, sub) == -1
       || (0 <= StringIndexOf(s, sub) <= |s| - |sub| && s[StringIndexOf(s, sub)..StringIndexOf(s, sub) + |sub|] == sub)
{
  StringIndexOfFrom(s, sub, 0)
}

function StringIndexOfFrom(s: string, sub: string, from: int): int
  ensures StringIndexOfFrom(s, sub, from) == -1
       || (0 <= StringIndexOfFrom(s, sub, from) <= |s| - |sub|
           && s[StringIndexOfFrom(s, sub, from)..StringIndexOfFrom(s, sub, from) + |sub|] == sub
           && StringIndexOfFrom(s, sub, from) >= from)
{
  StringIndexOfFromN(s, sub, if from < 0 then 0 else from)
}

function StringIndexOfFromN(s: string, sub: string, from: nat): int
  decreases |s| - from
  ensures StringIndexOfFromN(s, sub, from) == -1
       || (from <= StringIndexOfFromN(s, sub, from) <= |s| - |sub|
           && s[StringIndexOfFromN(s, sub, from)..StringIndexOfFromN(s, sub, from) + |sub|] == sub)
{
  if from + |sub| > |s| then -1
  else if s[from..from + |sub|] == sub then from as int
  else StringIndexOfFromN(s, sub, from + 1)
}`;

// JS `s.lastIndexOf(sub, position)` searches backward from the clamped
// position for the last match starting at or before it. An empty `sub` matches
// at that position. The postconditions also state that no later match exists,
// which is what lets callers reason about the not-found result.
const STRING_LAST_INDEX_OF = `predicate StringMatchesAt(s: string, sub: string, j: int)
{
  0 <= j && j + |sub| <= |s| && s[j..j + |sub|] == sub
}

function StringLastIndexOf(s: string, sub: string): int
  ensures StringLastIndexOf(s, sub) == -1
       || (0 <= StringLastIndexOf(s, sub) <= |s| - |sub| && StringMatchesAt(s, sub, StringLastIndexOf(s, sub)))
  ensures forall j {:trigger StringMatchesAt(s, sub, j)} ::
            StringLastIndexOf(s, sub) < j ==> !StringMatchesAt(s, sub, j)
{
  StringLastIndexOfFrom(s, sub, |s|)
}

function StringLastIndexOfFrom(s: string, sub: string, from: nat): int
  decreases from
  ensures StringLastIndexOfFrom(s, sub, from) == -1
       || (0 <= StringLastIndexOfFrom(s, sub, from) <= from
           && StringMatchesAt(s, sub, StringLastIndexOfFrom(s, sub, from)))
  ensures forall j {:trigger StringMatchesAt(s, sub, j)} ::
            StringLastIndexOfFrom(s, sub, from) < j <= from ==> !StringMatchesAt(s, sub, j)
{
  if StringMatchesAt(s, sub, from) then from as int
  else if from == 0 then -1
  else StringLastIndexOfFrom(s, sub, from - 1)
}`;

// `s.split(d)` in TS returns a non-empty sequence of segments. Modeled here as
// an axiom — defining it recursively would force StringIndexOf to grow ensures
// clauses that callers don't need. The two ensures cover what verification
// usually wants: result has at least one element, and every element fits
// within the source length.
const STRING_SPLIT = `function {:axiom} StringSplit(s: string, d: string): seq<string>
  requires |d| > 0
  ensures |StringSplit(s, d)| >= 1
  ensures |StringSplit(s, d)| <= |s| + 1
  ensures forall k :: 0 <= k < |StringSplit(s, d)| ==> |StringSplit(s, d)[k]| <= |s|`;

// `xs.sort(cmp)` in TS sorts in place by a comparator (negative ⟺ a before b).
// Modeled here as an axiom returning a permutation sorted by cmp. The `requires`
// is the soundness condition — cmp must be a total preorder, otherwise no sorted
// permutation exists and the axiom would be vacuous. Callers discharge it (e.g.
// `(a,b) => a.k - b.k` is total + transitive by linear arithmetic).
// Bare `.sort()`: permutation only, no sortedness (JS default order is type-dependent).
const SEQ_SORT = `function {:axiom} SeqSort<T(==,!new)>(s: seq<T>): seq<T>
  ensures multiset(SeqSort(s)) == multiset(s)
  ensures |SeqSort(s)| == |s|`;

const SEQ_SORT_BY = `function {:axiom} SeqSortBy<T(==,!new)>(s: seq<T>, cmp: (T, T) -> int): seq<T>
  requires forall a: T, b: T :: cmp(a, b) <= 0 || cmp(b, a) <= 0
  requires forall a: T, b: T, c: T :: cmp(a, b) <= 0 && cmp(b, c) <= 0 ==> cmp(a, c) <= 0
  ensures multiset(SeqSortBy(s, cmp)) == multiset(s)
  ensures |SeqSortBy(s, cmp)| == |s|
  ensures forall i: int, j: int :: 0 <= i <= j < |SeqSortBy(s, cmp)| ==> cmp(SeqSortBy(s, cmp)[i], SeqSortBy(s, cmp)[j]) <= 0`;

// TS/JS String.prototype.trim() strips ECMAScript WhiteSpace ∪ LineTerminator:
// Unicode general-category Zs plus TAB/VT/FF/CR/LF, LS/PS, and the BOM — NOT just
// U+0020, and NOT U+0085 (NEL, which is Cc). See
// https://tc39.es/ecma262/#sec-white-space and
// https://tc39.es/ecma262/#sec-line-terminators.
// `\\uXXXX` is Dafny's escape form under --unicode-char:false and `\\U{XXXX}`
// under :true (each rejects the other); STRING_TRIM_SCALAR derives the latter.
// The enumeration below is emitted Dafny source, not a decoded JS string.
const STRING_TRIM = `predicate IsJSWhitespace(c: char)
{
  c == '\\u0009' || c == '\\u000A' || c == '\\u000B' || c == '\\u000C' || c == '\\u000D' ||
  c == '\\u0020' || c == '\\u00A0' || c == '\\u1680' ||
  ('\\u2000' <= c <= '\\u200A') ||
  c == '\\u2028' || c == '\\u2029' || c == '\\u202F' || c == '\\u205F' ||
  c == '\\u3000' || c == '\\uFEFF'
}

function StringTrimLeft(s: string): string
  ensures |StringTrimLeft(s)| <= |s|
  ensures StringTrimLeft(s) == "" || (|StringTrimLeft(s)| > 0 && !IsJSWhitespace(StringTrimLeft(s)[0]))
  decreases |s|
{
  if |s| == 0 then ""
  else if IsJSWhitespace(s[0]) then StringTrimLeft(s[1..])
  else s
}

function StringTrimRight(s: string): string
  ensures |StringTrimRight(s)| <= |s|
  ensures StringTrimRight(s) == "" || (|StringTrimRight(s)| > 0 && !IsJSWhitespace(StringTrimRight(s)[|StringTrimRight(s)|-1]))
  decreases |s|
{
  if |s| == 0 then ""
  else if IsJSWhitespace(s[|s|-1]) then StringTrimRight(s[..|s|-1])
  else s
}

function StringTrim(s: string): string
{
  StringTrimRight(StringTrimLeft(s))
}`;

// The same predicate and trims under `--unicode-char:true`, which the
// `unicode-scalar` profile verifies under: byte-identical to what was always emitted.
const STRING_TRIM_SCALAR = STRING_TRIM.replace(/\\u([0-9A-F]{4})/g, "\\U{$1}");

// `s.toLowerCase()` / `s.toUpperCase()` apply JavaScript's full Unicode case
// mapping (UnicodeData plus SpecialCasing): non-ASCII letters change and the
// length can change ("ß".toUpperCase() is "SS", "İ".toLowerCase() has length 2).
// The helpers are therefore axioms that fix only the all-ASCII case, where
// JavaScript maps exactly A-Z <-> a-z and leaves every other character alone.
// Any other input has an unconstrained (but deterministic) result.
const STRING_IS_ASCII = `predicate StringIsAscii(s: string)
{
  forall i :: 0 <= i < |s| ==> (s[i] as int) < 128
}`;

const STRING_TO_LOWER = `function AsciiToLower(s: string): string
  ensures |AsciiToLower(s)| == |s|
  decreases |s|
{
  if |s| == 0 then ""
  else
    var c := s[0];
    var lower := if 'A' <= c <= 'Z' then (c - 'A' + 'a') as char else c;
    [lower] + AsciiToLower(s[1..])
}

function {:axiom} StringToLower(s: string): string
  ensures StringIsAscii(s) ==> StringToLower(s) == AsciiToLower(s)`;

const STRING_TO_UPPER = `function AsciiToUpper(s: string): string
  ensures |AsciiToUpper(s)| == |s|
  decreases |s|
{
  if |s| == 0 then ""
  else
    var c := s[0];
    var upper := if 'a' <= c <= 'z' then (c - 'a' + 'A') as char else c;
    [upper] + AsciiToUpper(s[1..])
}

function {:axiom} StringToUpper(s: string): string
  ensures StringIsAscii(s) ==> StringToUpper(s) == AsciiToUpper(s)`;

// `String.fromCharCode(n)` — the inverse of `s.charCodeAt(i)`'s `(s[i] as int)`
// in the UTF-16 code-unit model selected by dafny-commands.ts. LemmaScript
// currently admits the direct 16-bit range; JavaScript's wider ToUint16 coercion
// remains outside the verified subset.
const STRING_FROM_CHAR_CODE = `function StringFromCharCode(n: int): string
  requires 0 <= n < 0x10000
  ensures |StringFromCharCode(n)| == 1
  ensures (StringFromCharCode(n)[0] as int) == n
{
  [n as char]
}`;

// `unicode-scalar` keeps the scalar range that was always required: a surrogate
// is refused by precondition rather than admitted as a code unit.
const STRING_FROM_CHAR_CODE_SCALAR = STRING_FROM_CHAR_CODE.replace(
  "requires 0 <= n < 0x10000",
  "requires 0 <= n < 0xD800 || 0xE000 <= n < 0x110000",
);

// `s.repeat(n)` — n copies of s, concatenated. The per-index ensures is stated
// for the single-character receiver (the common case: padding with one digit).
const STRING_REPEAT = `function StringRepeat(s: string, n: int): string
  requires n >= 0
  ensures |StringRepeat(s, n)| == |s| * n
  ensures |s| == 1 ==> forall i :: 0 <= i < n ==> StringRepeat(s, n)[i] == s[0]
  decreases n
{
  if n == 0 then "" else s + StringRepeat(s, n - 1)
}`;

const MATH_MIN = `function MathMin(a: int, b: int): int { if a <= b then a else b }`;
const MATH_MAX = `function MathMax(a: int, b: int): int { if a >= b then a else b }`;
const MATH_MIN_REAL = `function MathMinReal(a: real, b: real): real { if a <= b then a else b }`;
const MATH_MAX_REAL = `function MathMaxReal(a: real, b: real): real { if a >= b then a else b }`;

const MAX_OF_SEQ = `function MaxOfSeq(s: seq<int>): int
  requires |s| > 0
  ensures forall i: nat :: i < |s| ==> s[i] <= MaxOfSeq(s)
  ensures exists i: nat :: i < |s| && s[i] == MaxOfSeq(s)
  decreases |s|
{
  if |s| == 1 then s[0]
  else MathMax(s[0], MaxOfSeq(s[1..]))
}

// Helper for proofs about MaxOfSeq applied to concatenations. Users invoke
// this in _ensures lemma bodies when Dafny doesn't automatically connect
// indices through (a + b)[i].
lemma MaxOfSeqConcat(a: seq<int>, b: seq<int>)
  requires |a| + |b| > 0
  ensures forall i: nat :: i < |a| ==> a[i] <= MaxOfSeq(a + b)
  ensures forall i: nat :: i < |b| ==> b[i] <= MaxOfSeq(a + b)
{
  forall i: nat | i < |a| ensures a[i] <= MaxOfSeq(a + b) {
    assert (a + b)[i] == a[i];
  }
  forall i: nat | i < |b| ensures b[i] <= MaxOfSeq(a + b) {
    assert (a + b)[|a| + i] == b[i];
  }
}`;

const MIN_OF_SEQ = `function MinOfSeq(s: seq<int>): int
  requires |s| > 0
  ensures forall i: nat :: i < |s| ==> MinOfSeq(s) <= s[i]
  ensures exists i: nat :: i < |s| && s[i] == MinOfSeq(s)
  decreases |s|
{
  if |s| == 1 then s[0]
  else MathMin(s[0], MinOfSeq(s[1..]))
}

lemma MinOfSeqConcat(a: seq<int>, b: seq<int>)
  requires |a| + |b| > 0
  ensures forall i: nat :: i < |a| ==> MinOfSeq(a + b) <= a[i]
  ensures forall i: nat :: i < |b| ==> MinOfSeq(a + b) <= b[i]
{
  forall i: nat | i < |a| ensures MinOfSeq(a + b) <= a[i] {
    assert (a + b)[i] == a[i];
  }
  forall i: nat | i < |b| ensures MinOfSeq(a + b) <= b[i] {
    assert (a + b)[|a| + i] == b[i];
  }
}`;

const MAX_OF_SEQ_REAL = `function MaxOfSeqReal(s: seq<real>): real
  requires |s| > 0
  ensures forall i: nat :: i < |s| ==> s[i] <= MaxOfSeqReal(s)
  ensures exists i: nat :: i < |s| && s[i] == MaxOfSeqReal(s)
  decreases |s|
{
  if |s| == 1 then s[0]
  else MathMaxReal(s[0], MaxOfSeqReal(s[1..]))
}

lemma MaxOfSeqRealConcat(a: seq<real>, b: seq<real>)
  requires |a| + |b| > 0
  ensures forall i: nat :: i < |a| ==> a[i] <= MaxOfSeqReal(a + b)
  ensures forall i: nat :: i < |b| ==> b[i] <= MaxOfSeqReal(a + b)
{
  forall i: nat | i < |a| ensures a[i] <= MaxOfSeqReal(a + b) {
    assert (a + b)[i] == a[i];
  }
  forall i: nat | i < |b| ensures b[i] <= MaxOfSeqReal(a + b) {
    assert (a + b)[|a| + i] == b[i];
  }
}`;

const MIN_OF_SEQ_REAL = `function MinOfSeqReal(s: seq<real>): real
  requires |s| > 0
  ensures forall i: nat :: i < |s| ==> MinOfSeqReal(s) <= s[i]
  ensures exists i: nat :: i < |s| && s[i] == MinOfSeqReal(s)
  decreases |s|
{
  if |s| == 1 then s[0]
  else MathMinReal(s[0], MinOfSeqReal(s[1..]))
}

lemma MinOfSeqRealConcat(a: seq<real>, b: seq<real>)
  requires |a| + |b| > 0
  ensures forall i: nat :: i < |a| ==> MinOfSeqReal(a + b) <= a[i]
  ensures forall i: nat :: i < |b| ==> MinOfSeqReal(a + b) <= b[i]
{
  forall i: nat | i < |a| ensures MinOfSeqReal(a + b) <= a[i] {
    assert (a + b)[i] == a[i];
  }
  forall i: nat | i < |b| ensures MinOfSeqReal(a + b) <= b[i] {
    assert (a + b)[|a| + i] == b[i];
  }
}`;

const SEQ_INT_TO_REAL = `function SeqIntToReal(s: seq<int>): seq<real>
  ensures |SeqIntToReal(s)| == |s|
  ensures forall i: nat :: i < |s| ==> SeqIntToReal(s)[i] == (s[i] as real)
{
  seq(|s|, i requires 0 <= i < |s| => s[i] as real)
}`;

const NAT_TO_STRING = `function NatToString(n: nat): string
  decreases n
{
  var digit := ('0' as int + n % 10) as char;
  if n < 10 then [digit]
  else NatToString(n / 10) + [digit]
}`;

const INT_TO_STRING = `function IntToString(n: int): string
{
  if n < 0 then "-" + NatToString(-n) else NatToString(n)
}`;

const MATH_ABS = `function MathAbs(x: int): nat { if x >= 0 then x else -x }`;
const MATH_ABS_REAL = `function MathAbsReal(x: real): real { if x >= 0.0 then x else -x }`;

// perm(a, b) — `a` and `b` are reorderings of each other (equal as multisets).
// Transparent (Dafny unfolds it), so hand-proofs can reason with `multiset`
// directly. The `(==)` bound requires the element type to support equality.
const PERM = `predicate Perm<T(==)>(a: seq<T>, b: seq<T>) { multiset(a) == multiset(b) }`;

const SET_FROM_SEQ = `function SetFromSeq<T(==)>(s: seq<T>): set<T> { set x | x in s }`;

const SEQ_DISTINCT = `function SeqDistinct<T(==)>(s: seq<T>): seq<T>
  ensures forall x | x in SeqDistinct(s) :: x in s
  ensures forall x | x in s :: x in SeqDistinct(s)
  ensures forall i, j :: 0 <= i < j < |SeqDistinct(s)| ==> SeqDistinct(s)[i] != SeqDistinct(s)[j]
  ensures |SeqDistinct(s)| <= |s|
  ensures |SeqDistinct(s)| == 0 <==> |s| == 0
  decreases |s|
{
  if |s| == 0 then []
  else
    var init := SeqDistinct(s[..|s| - 1]);
    if s[|s| - 1] in init then init else init + [s[|s| - 1]]
}`;

const SET_TO_SEQ = `method SetToSeq<T>(s: set<T>) returns (res: seq<T>)
  ensures forall x :: x in s <==> x in res
  ensures |res| == |s|
  ensures forall i, j :: 0 <= i < j < |res| ==> res[i] != res[j]
{
  var remaining := s;
  res := [];
  while remaining != {}
    invariant remaining <= s
    invariant forall x :: x in res <==> (x in s && x !in remaining)
    invariant |res| + |remaining| == |s|
    invariant forall i, j :: 0 <= i < j < |res| ==> res[i] != res[j]
    decreases remaining
  {
    var x :| x in remaining;
    res := res + [x];
    remaining := remaining - {x};
  }
}`;

/** Preamble code keyed by name. Emitted in this order when needed. */
export const PREAMBLE_CODE = {
  OptionType: "datatype Option<T> = None | Some(value: T)",
  NullishType: "datatype Nullish<T> = Undefined | Null | Value(value: T)",
  // Opaque carrier for `unknown`-typed values. `(==)` for compare/map-key/match;
  // `(0)` (auto-init ⇒ nonempty) so `havoc` (`:= *`) is well-formed.
  UnknownType: "type Unknown(==, 0)",
  SetToSeq: SET_TO_SEQ,
  Pow2: POW2,
  BitAnd: BIT_AND,
  BitOr: BIT_OR,
  BitXor: BIT_XOR,
  JSFloorDiv: JS_FLOOR_DIV,
  JSRem: JS_REM,
  JSTruncDiv: JS_TRUNC_DIV,
  JSStringLt: JS_STRING_LT,
  CeilReal: CEIL_REAL,
  FloorReal: FLOOR_REAL,
  IsSafeIntegerReal: IS_SAFE_INTEGER_REAL,
  TruncReal: TRUNC_REAL,
  SeqIndexOf: SEQ_INDEX_OF,
  SeqFindIndex: SEQ_FIND_INDEX,
  SeqFindLastIndex: SEQ_FIND_LAST_INDEX,
  SeqFilter: SEQ_FILTER,
  SeqAll: SEQ_ALL,
  SeqFoldLeft: SEQ_FOLD_LEFT,
  SeqFilterSome: SEQ_FILTER_SOME,
  CallbackIndices: CALLBACK_INDICES,
  SeqFind: SEQ_FIND,
  SeqFindLast: SEQ_FIND_LAST,
  SeqFlatten: SEQ_FLATTEN,
  SeqJoin: SEQ_JOIN,
  SafeSlice: SAFE_SLICE,
  SeqSplice: SEQ_SPLICE,
  SeqSpliceRemoved: SEQ_SPLICE_REMOVED,
  SeqAt: SEQ_AT,
  StringAt: STRING_AT,
  StringCharAt: STRING_CHAR_AT,
  StringIndexOf: STRING_INDEX_OF,
  StringReplaceLiteral: STRING_REPLACE_LITERAL,
  StringSubst: STRING_SUBST,
  StringReplace: STRING_REPLACE,
  StringLastIndexOf: STRING_LAST_INDEX_OF,
  StringSearchPosition: STRING_SEARCH_POSITION,
  StringStartsWithAt: STRING_STARTS_WITH_AT,
  StringEndsWithAt: STRING_ENDS_WITH_AT,
  StringSplit: STRING_SPLIT,
  SeqSort: SEQ_SORT,
  SeqSortBy: SEQ_SORT_BY,
  StringTrim: (utf16: boolean) => utf16 ? STRING_TRIM : STRING_TRIM_SCALAR,
  StringIsAscii: STRING_IS_ASCII,
  StringToLower: STRING_TO_LOWER,
  StringToUpper: STRING_TO_UPPER,
  StringFromCharCode: (utf16: boolean) => utf16 ? STRING_FROM_CHAR_CODE : STRING_FROM_CHAR_CODE_SCALAR,
  StringRepeat: STRING_REPEAT,
  NatToString: NAT_TO_STRING,
  IntToString: INT_TO_STRING,
  MathAbs: MATH_ABS,
  MathMin: MATH_MIN,
  MathMax: MATH_MAX,
  MathAbsReal: MATH_ABS_REAL,
  MathMinReal: MATH_MIN_REAL,
  MathMaxReal: MATH_MAX_REAL,
  MaxOfSeq: MAX_OF_SEQ,
  MinOfSeq: MIN_OF_SEQ,
  MaxOfSeqReal: MAX_OF_SEQ_REAL,
  MinOfSeqReal: MIN_OF_SEQ_REAL,
  SeqIntToReal: SEQ_INT_TO_REAL,
  Perm: PERM,
  SetFromSeq: SET_FROM_SEQ,
  SeqDistinct: SEQ_DISTINCT,
} as const;

export type DafnyPreambleKey = keyof typeof PREAMBLE_CODE;
export const DAFNY_PREAMBLE_KEYS = Object.keys(PREAMBLE_CODE) as readonly DafnyPreambleKey[];

export function renderPreamble(key: DafnyPreambleKey, utf16 = false): string {
  const entry = PREAMBLE_CODE[key];
  return typeof entry === "function" ? entry(utf16) : entry;
}
