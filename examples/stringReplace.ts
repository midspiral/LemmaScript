//@ backend dafny

// Plain string-to-string `s.replace(search, replacement)` replaces the first
// occurrence of `search` (via `StringIndexOf`), expanding JS `$$`, `$&`, `` $` ``,
// and `$'` patterns via `StringSubst` (using `StringReplaceLiteral` for `$`-free
// string literals).

const VALID_ID_PREFIX = "/@id/";
const NULL_BYTE_PLACEHOLDER = "__x00__";
const DUP_MATCH = "$&$&";

export function wrapId(id: string): string {
  //@ verify
  //@ inline-ensures
  //@ ensures \result.startsWith(VALID_ID_PREFIX)
  //@ ensures id.startsWith(VALID_ID_PREFIX) ==> \result === id
  return id.startsWith(VALID_ID_PREFIX)
    ? id
    : VALID_ID_PREFIX + id.replace("\0", NULL_BYTE_PLACEHOLDER);
}

export function unwrapId(id: string): string {
  //@ verify
  //@ inline-ensures
  //@ ensures !id.startsWith(VALID_ID_PREFIX) ==> \result === id
  return id.startsWith(VALID_ID_PREFIX)
    ? id.slice(VALID_ID_PREFIX.length).replace(NULL_BYTE_PLACEHOLDER, "\0")
    : id;
}

export function wrapIdIdempotent(id: string): string {
  //@ verify
  //@ ensures \result === wrapId(id)
  return wrapId(wrapId(id));
}

export function replaceAbsent(s: string, search: string, rep: string): string {
  //@ verify
  //@ requires !s.includes(search)
  //@ ensures \result === s
  return s.replace(search, rep);
}

// Positive first-occurrence literal replacement (`StringReplaceLiteral`).
export function replaceFirstDash(): string {
  //@ verify
  //@ ensures \result === "a+b-c"
  return "a-b-c".replace("-", "+");
}

// Non-literal `$` substitution via module constant (`StringReplace` + `StringSubst`).
export function dupMatchConst(): string {
  //@ verify
  //@ ensures \result === "aa"
  return "a".replace("a", DUP_MATCH);
}

// ECMA-262 substitution patterns: pre-match (`` $` ``), post-match (`$'`), and literal `$$`.
export function substPreMatch(): string {
  //@ verify
  //@ ensures \result === "xxy"
  return "xay".replace("a", "$`");
}

export function substPostMatch(): string {
  //@ verify
  //@ ensures \result === "xyy"
  return "xay".replace("a", "$'");
}

export function substEscapedDollar(): string {
  //@ verify
  //@ ensures \result === "x$y"
  return "xay".replace("a", "$$");
}

// Empty search string still expands `$'` against the trailing substring.
export function emptySearchPost(): string {
  //@ verify
  //@ ensures \result === "abcabc"
  return "abc".replace("", "$'");
}

// Non-special `$` sequences remain literal for plain string searches.
export function literalDollarGroup(): string {
  //@ verify
  //@ ensures \result === "$1"
  return "a".replace("a", "$1");
}

export function literalLoneDollar(): string {
  //@ verify
  //@ ensures \result === "$"
  return "a".replace("a", "$");
}
