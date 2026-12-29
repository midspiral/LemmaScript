//@ backend dafny

// Bare optional chains in truthy position (`opt?.startsWith(p) ? ... : ...`,
// `if (opt?.includes(x)) { ... }`) guarantee the optional receiver is present
// in the truthy branch, because an absent receiver short-circuits to `undefined`.

export function resolveStaticPathname(
  aliased: string | undefined,
  root: string,
): string | undefined {
  //@ verify
  //@ ensures aliased === undefined ==> \result === undefined
  //@ ensures aliased !== undefined && aliased.startsWith(root + "/") ==> \result === aliased.slice(root.length)
  //@ ensures aliased !== undefined && !aliased.startsWith(root + "/") ==> \result === aliased
  return aliased?.startsWith(root + "/")
    ? aliased.slice(root.length)
    : aliased;
}

export function stripPrefixIfPresent(
  s: string | undefined,
  prefix: string,
): string {
  //@ verify
  //@ ensures s === undefined ==> \result === ""
  //@ ensures s !== undefined && s.startsWith(prefix) ==> \result === s.slice(prefix.length)
  //@ ensures s !== undefined && !s.startsWith(prefix) ==> \result === s
  if (s?.startsWith(prefix)) {
    return s.slice(prefix.length);
  }
  return s ?? "";
}
