/**
 * Shared mutation-lowering helpers for `narrow.ts`, `alias-check-pass.ts`,
 * and `transform.ts`.
 */

import type { Stmt } from "./ir.js";
import type { TExpr, Ty } from "./typedir.js";

/** True for in-place mutating collection methods modeled by functional write-back. */
export function isMutatingCollectionMethod(recvTy: Ty, method: string): boolean {
  if ((recvTy.kind === "map" || recvTy.kind === "set") &&
      (method === "set" || method === "add" || method === "delete")) {
    return true;
  }
  if (recvTy.kind === "array" && (method === "push" || method === "unshift" || method === "sort")) {
    return true;
  }
  return false;
}

/** Collect every variable name assigned anywhere in lowered IR `Stmt[]`
 *  (both `assign` and Lean monadic `bind`). */
export function collectAssignedIrTargets(stmts: readonly Stmt[]): Set<string> {
  const assigned = new Set<string>();
  const walk = (ss: readonly Stmt[]) => {
    for (const s of ss) {
      if ((s.kind === "assign" || s.kind === "bind") && s.target !== "_" && !s.target.includes(".")) {
        assigned.add(s.target);
      } else if (s.kind === "if") {
        walk(s.then);
        walk(s.else);
      } else if (s.kind === "while" || s.kind === "forin") {
        walk(s.body);
      } else if (s.kind === "match") {
        for (const a of s.arms) walk(a.body);
      }
    }
  };
  walk(stmts);
  return assigned;
}

/** Describe a non-Place receiver for a clear fail-closed diagnostic. */
export function describeReceiver(recv: TExpr): string {
  switch (recv.kind) {
    case "var": return recv.name;
    case "field": return `${describeReceiver(recv.obj)}.${recv.field}`;
    case "call": return `${describeReceiver(recv.fn)}(...)`;
    case "index": return `${describeReceiver(recv.obj)}[...]`;
    default: return `<${recv.kind}>`;
  }
}
