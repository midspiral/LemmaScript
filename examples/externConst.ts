//@ backend dafny

import { isWindows, DEFAULT_SEP } from "./support/platformFlags.js";

//@ extern
const MAX_DEPTH: number = Math.floor(Math.random() * 100);

/**
 * Normalize a path prefix: on Windows reject paths containing a Windows
 * alternate data stream colon after the drive letter; on POSIX allow them.
 * Exercises auto-declared imported runtime const (`isWindows`) and imported
 * literal const (`DEFAULT_SEP`).
 */
//@ ensures !isWindows ==> \result === true
//@ ensures isWindows && path.includes(":") ==> \result === false
export function isPathAllowed(path: string): boolean {
  if (isWindows && path.includes(":")) {
    return false;
  }
  return true;
}

//@ ensures \result.startsWith("/")
export function ensureLeadingSep(path: string): string {
  return path.startsWith(DEFAULT_SEP) ? path : DEFAULT_SEP + path;
}

/**
 * Clamp recursion depth against a same-file `//@ extern` constant.
 */
//@ ensures \result <= MAX_DEPTH || \result === depth
//@ ensures depth <= MAX_DEPTH ==> \result === depth
//@ ensures depth > MAX_DEPTH ==> \result === MAX_DEPTH
export function clampDepth(depth: number): number {
  return depth > MAX_DEPTH ? MAX_DEPTH : depth;
}
