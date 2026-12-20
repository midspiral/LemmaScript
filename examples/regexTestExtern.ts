//@ backend dafny

//@ skip
const rawRE = /[?&]raw(?:&|$)/;
//@ skip
const urlRE = /[?&]url(?:&|$)/;
//@ skip
const statefulRE = /foo/g;

/**
 * Stateless RegExp constants auto-extern `.test(s)` as deterministic
 * `function {:axiom}` predicates, usable in both `if` guards and specs.
 */
//@ ensures rawRE.test(id) || urlRE.test(id) ==> \result === true
//@ ensures !rawRE.test(id) && !urlRE.test(id) ==> \result === false
export function isAssetQuery(id: string): boolean {
  if (rawRE.test(id) || urlRE.test(id)) {
    return true;
  }
  return false;
}

/**
 * Stateless `.test(s)` is deterministic: calling it twice on the same string
 * always produces the same result.
 */
//@ ensures \result === true
export function statelessTestIsDeterministic(s: string): boolean {
  return rawRE.test(s) === rawRE.test(s);
}

/**
 * Inline regex literals also auto-extern `.test(s)` cleanly.
 */
//@ ensures !isSpecial ==> \result === false
export function isCssSpecial(id: string, isSpecial: boolean): boolean {
  if (!isSpecial) return false;
  return /\.css$/i.test(id);
}

/**
 * Stateful regexes (`/g` or `/y`) mutate `lastIndex`, so they auto-extern as
 * impure methods (two calls may yield different booleans).
 */
//@ ensures \result === true || \result === false
export function testStatefulTwice(s: string): boolean {
  const first = statefulRE.test(s);
  const second = statefulRE.test(s);
  return first && second;
}
