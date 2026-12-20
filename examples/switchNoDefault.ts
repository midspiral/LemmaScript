// Switch statements without a `default` branch must emit a wildcard fallthrough
// arm in Dafny/Lean `match` statements when the cases are not exhaustive (e.g.
// plain `string` switches or partial union switches).

type Mode = "inc" | "dec" | "noop";

export function findCloseParen(code: string, openPos: number): number {
  //@ verify
  //@ requires 0 <= openPos && openPos <= code.length
  //@ ensures \result === -1 || (openPos <= \result && \result < code.length && code[\result] === ")")
  let depth = 1;
  for (let pos = openPos; pos < code.length; pos++) {
    //@ invariant openPos <= pos && pos <= code.length
    //@ invariant depth >= 1
    //@ decreases code.length - pos
    //@ done_with true
    switch (code[pos]) {
      case "(": {
        depth++;
        break;
      }
      case ")": {
        depth--;
        if (depth === 0) {
          return pos;
        }
        break;
      }
    }
  }
  return -1;
}

export function applyNonExhaustiveMode(x: number, m: Mode): number {
  //@ verify
  //@ ensures m === "inc" ==> \result === x + 1
  //@ ensures m === "dec" ==> \result === x - 1
  //@ ensures m === "noop" ==> \result === x
  let out = x;
  switch (m) {
    case "inc":
      out = out + 1;
      break;
    case "dec":
      out = out - 1;
      break;
  }
  return out;
}

export function modeDelta(m: Mode): number {
  //@ verify
  //@ ensures m === "inc" ==> \result === 1
  //@ ensures m === "dec" ==> \result === -1
  //@ ensures m === "noop" ==> \result === 0
  switch (m) {
    case "inc":
      return 1;
    case "dec":
      return -1;
  }
  return 0;
}
