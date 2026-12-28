import type { Stmt } from "../src/ir.ts";

/** Count the guards around each lifted call. Lean's local do block
 *  returns the branch result without adding another guard. */
export function calls(stmts: Stmt[], depth = 0): [string, number][] {
  return stmts.flatMap(s => {
    if (s.kind === "let-bind" || s.kind === "bind") {
      if (s.value.kind === "app") return [[s.value.fn, depth] as [string, number]];
      if (s.value.kind === "doBlock") return calls(s.value.body, depth);
    }
    if (s.kind === "match") return s.arms.flatMap(a => calls(a.body, depth + 1));
    if (s.kind === "if") return [...calls(s.then, depth + 1), ...calls(s.else, depth + 1)];
    return [];
  });
}

export function callDepths(stmts: Stmt[], name: string): number[] {
  return calls(stmts).filter(([fn]) => fn === name).map(([, depth]) => depth);
}
