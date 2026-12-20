//@ backend dafny

// Expression-bodied / single-return functions that call a same-file helper
// emitted as a Dafny `method` (e.g. because it reassigns its parameters) must
// be demoted to `method` rather than emitted as a `function` invoking a method.

//@ extern
export function wrapId(id: string): string {
  return "/@id/" + id;
}

export function joinUrlSegments(a: string, b: string): string {
  //@ ensures a.length === 0 ==> \result === b
  //@ ensures b.length === 0 ==> \result === a
  if (!a || !b) {
    return a || b || "";
  }
  if (a.endsWith("/")) {
    a = a.substring(0, a.length - 1);
  }
  if (b[0] !== "/") {
    b = "/" + b;
  }
  return a + b;
}

export function moduleUrlToBrowserUrl(moduleUrl: string, base: string): string {
  //@ requires moduleUrl.length > 0
  //@ ensures base.length === 0 && (moduleUrl[0] === "." || moduleUrl[0] === "/") ==> \result === moduleUrl
  //@ ensures base.length === 0 && moduleUrl[0] !== "." && moduleUrl[0] !== "/" ==> \result === wrapId(moduleUrl)
  const browserUrl =
    moduleUrl[0] !== "." && moduleUrl[0] !== "/" ? wrapId(moduleUrl) : moduleUrl;
  return base ? joinUrlSegments(base, browserUrl) : browserUrl;
}

// Type-dependent pure-body fallback: immutable `let` initialized by `arr.pop()`.
//@ requires xs.length > 0
//@ ensures \result === xs[xs.length - 1]
function last(xs: number[]): number {
  const y = xs.pop();
  return y!;
}

//@ requires xs.length > 0
//@ ensures \result === xs[xs.length - 1] + 1
export function lastPlus(xs: number[]): number {
  return last(xs) + 1;
}

// Type-dependent pure-body fallback: `switch` on a non-variable expression.
//@ ensures s + "" === "a" ==> \result === 1
//@ ensures s + "" !== "a" ==> \result === 0
function code(s: string): number {
  switch (s + "") {
    case "a":
      return 1;
    default:
      return 0;
  }
}

//@ ensures s + "" === "a" ==> \result === 2
//@ ensures s + "" !== "a" ==> \result === 0
export function codeTwice(s: string): number {
  return code(s) + code(s);
}
