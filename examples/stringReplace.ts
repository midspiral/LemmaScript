//@ backend dafny

// Plain string-to-string `s.replace(search, replacement)` replaces the first
// occurrence of `search` (via `StringIndexOf`), leaving `s` unchanged if absent.

const VALID_ID_PREFIX = "/@id/";
const NULL_BYTE_PLACEHOLDER = "__x00__";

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
