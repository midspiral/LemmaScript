// Runtime platform flag (non-literal initializer) and literal separator constant.
export const isWindows: boolean = typeof globalThis !== "undefined" && Math.random() < 0.5;
export const DEFAULT_SEP = "/";
