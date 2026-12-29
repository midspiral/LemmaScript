//@ backend dafny

// Expression-bodied / single-return functions that call a same-file helper
// containing non-pure statements (e.g. parameter reassignment or `//@ assert`)
// must be classified as methods upfront so Dafny never sees a `function`
// invoking a `method`.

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

//@ ensures \result >= 0
function absWithAssert(x: number): number {
  //@ assert x >= 0 || x < 0
  return x < 0 ? -x : x;
}

//@ ensures \result >= 0
export function absTwice(x: number): number {
  return absWithAssert(x) + absWithAssert(x);
}
