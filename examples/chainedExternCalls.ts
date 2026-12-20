//@ backend dafny

import type { RemoteEnv } from "./support/chainedConfig.js";

//@ skip
const path = {
  posix: {
    join(a: string, b: string): string {
      return a.endsWith("/") ? a + b : a + "/" + b;
    },
  },
};

//@ extern path.posix.join
//@ ensures \result.startsWith(a)
function pathPosixJoin(a: string, b: string): string {
  return path.posix.join(a, b);
}

/**
 * Multi-level explicit `//@ extern path.posix.join` dispatch.
 */
//@ ensures \result.startsWith(base)
export function joinPosix(base: string, rel: string): string {
  return path.posix.join(base, rel);
}

/**
 * Cross-file auto-externed chained member call (`env.config.fsDenyGlob(p)`),
 * referenced in both implementation and postcondition.
 */
//@ ensures !env.config.strict ==> \result === true
//@ ensures env.config.strict && env.config.fsDenyGlob(filePath) ==> \result === false
export function isRemoteAccessAllowed(env: RemoteEnv, filePath: string): boolean {
  if (!env.config.strict) return true;
  if (env.config.fsDenyGlob(filePath)) return false;
  return true;
}

interface LocalConfig {
  strict: boolean;
  deny: (path: string) => boolean;
}

interface LocalEnv {
  config: LocalConfig;
}

/**
 * Same-file function-typed record field call (`env.config.deny(p)`), invoked
 * directly through the nested record field.
 */
//@ ensures !env.config.strict ==> \result === true
//@ ensures env.config.strict && env.config.deny(filePath) ==> \result === false
export function isLocalAccessAllowed(env: LocalEnv, filePath: string): boolean {
  if (!env.config.strict) return true;
  if (env.config.deny(filePath)) return false;
  return true;
}
