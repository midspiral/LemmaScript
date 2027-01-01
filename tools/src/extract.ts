/**
 * Extract — ts-morph → Raw IR.
 *
 * Produces structured AST nodes, not strings.
 * The only strings are //@ annotation expressions (parsed later by specparser).
 */

import path from "path";
import { Project, Node, Block, CaseClause, DefaultClause, FunctionDeclaration, MethodDeclaration, PropertyDeclaration, EnumDeclaration, EnumMember, InterfaceDeclaration, SourceFile, Symbol as MorphSymbol, TypeAliasDeclaration, Type, TypeNode, SyntaxKind, Expression, ScriptTarget, VariableDeclaration, VariableDeclarationKind, ts, type CallExpression, type Signature } from "ts-morph";
import type { FieldInfo, TypeDeclInfo, VariantInfo } from "./types.js";
import type { Ty } from "./typedir.js";
import { forEachTyChild, tyEqual } from "./typedir.js";
import { parseSpecType } from "./spec-type.js";
import { parseExpr } from "./specparser.js";
import {
  admitsSetOrMap,
  eraseTypeText,
  extractBuiltinCollection,
  extractSetElemTy,
  extractTy,
  extractTyFromNode,
  hasIndexedAccessType,
  isAssertionSignature,
  isBuiltinArrayType,
  isDefaultLibCollectionSymbol,
  isDefaultLibSymbol,
  isTrackableTypeSymbol,
  isVariadicOrRestTuple,
  preferLocalScriptSymbol,
  registerSynthArrayUnion,
  isSynthArrayUnion,
  resolveSymbolName,
  resolveTypeRefSymbol,
  trySynthArrayUnionFromNodes,
  typeToTsString,
  unwrapAliasSymbol,
  wrapNullability,
  type ErasedTypeParam,
  type ExtractTypeCtx,
} from "./extract-types.js";
import type { RawExpr, RawObjectEntry, RawStmt, RawFunction, RawModule, RawClass, RawConst, RawGhostLet, RawGhostAssign } from "./rawir.js";
import { foldObjectLiteral, forEachRawExprChild, forEachRawStmtChild, normalizeBigIntLiteral } from "./rawir.js";
import { setUserNames, freshName, isUserName, reserveName } from "./names.js";
import { LexicalNames, rejectForwardLocalCaptures } from "./lexical-names.js";
import { DEFAULT_OPTIONS, fileCommentLines, isOptionDirective, type LscOptions } from "./config.js";

// ── Expression extraction ────────────────────────────────────

/** When set, calls whose function/method name matches this key are replaced with havoc. */
let _havocKey: string | null = null;

/** A leading `//@ havoc`, `//@ havoc : Type`, or `//@ havoc <key>` directive. */
function havocDirective(s: Node): { type: string | null; key: string | null } | null {
  const m = s.getLeadingCommentRanges()
    .map(r => r.getText().trim().match(/^\/\/@ havoc(?:\s*:\s*(.+)|(?:\s+(\S+)))?$/))
    .find(m => m !== null);
  return m ? { type: m[1]?.trim() ?? null, key: m[2] ?? null } : null;
}

/** Run `fn` with `key` as the subexpression havoc key, restoring the outer one. */
function withHavocKey<T>(key: string | null, fn: () => T): T {
  const saved = _havocKey;
  if (key) _havocKey = key;
  try { return fn(); } finally { _havocKey = saved; }
}

/** Auto-detected cross-file calls. Populated by `extractExpr` whenever it sees
 *  a call `Obj.method(...)` or `foo(...)` whose ts-morph symbol resolves to a
 *  different `.ts` source file. Emitted in Dafny as `function {:axiom} <flat>`
 *  when effectively pure, or as a body-less method when effectively impure
 *  after project defaults and source overrides.
 *  Cleared at the start of every `extractModule`. */
const _externs = new Map<string, import("./rawir.js").RawExtern>();
/** Tracks the defining AST declaration and canonical TS symbol of each
 *  registered extern so spec-referenced helpers can be lifted cleanly and
 *  cross-module name collisions fail closed. */
interface ExternOrigin {
  sourceDecl: Node;
  canonSym?: ts.Symbol;
  explicit: boolean;
}
const _externOrigins = new Map<string, ExternOrigin>();
/** One extern per selected overload and instantiated backend signature. */
const _overloadNames = new Map<string, string>();
const _overloadDiagnostics = new Map<SourceFile, import("ts-morph").Diagnostic[]>();
type ImportedCallSignature = { signature: Signature; declaration: FunctionDeclaration; call: CallExpression };
type DetectedExtern = { extern: import("./rawir.js").RawExtern; source: Node };
/** Signature types of *kept* externs, for the imported-type resolver: a type
 *  reachable ONLY through an imported function's signature (e.g. an extern
 *  returning PresentFact that no local signature mentions) must still be
 *  resolved into a full decl, or it synthesizes opaque. Filled only after the
 *  extern survives the `_externs` dedup — a cross-file signature superseded by a
 *  same-file `//@ extern` contributes nothing to the output, so resolving its
 *  types would emit decls that no emitted declaration mentions. */
const _externSigTypes: { type: Type; node: Node }[] = [];
/** Syntactic type nodes from *kept* extern function signatures, walked with
 *  `resolveTypeNodeRefs` after Phase 4 so primitive/annotated type aliases
 *  (erased on checker `Type`s) are declared in `typeDecls`. */
const _externTypeNodes: TypeNode[] = [];
/** Imported closed constant arrays, keyed by local import binding name and emitted once. */
const _importedArrays = new Map<string, RawConst>();
let _currentSourceFile: SourceFile | null = null;
/** True only while extracting a function body. Module-level constants that
 *  reference cross-file callees (e.g., `BusEvent.define(...)` inside a
 *  module-level record) would otherwise pollute the output with externs
 *  that no verified function actually calls — and whose TS return types
 *  often don't translate to valid Dafny. */
let _inFunctionExtraction = false;
/** Effective options for the current extraction. Reset at extractModule entry. */
let _extractOptions: LscOptions = DEFAULT_OPTIONS;
/** The CLI validates source options before copying a cross-file contract. */
let _validateDependency: (source: SourceFile) => void = () => {};
/** Counter for synthetic names used by let-statement array destructuring
 *  when the initializer isn't a bare variable (single-eval temp). */
let _destrCounter = 0;
let _switchBreakCounter = 0;
let _lexicalNames: LexicalNames | null = null;
const sourceName = (node: Node): string => _lexicalNames?.name(node) ?? node.getText();

/** Register the call's callee as a cross-file extern if applicable, then
 *  walk the source declaration's body for nested cross-file calls (so the
 *  lifted `requires`/`ensures` see all the symbols they reference). Idempotent
 *  via the `_externs` dedup. */
function registerExternIfCrossFile(
  call: CallExpression,
  callee: import("ts-morph").PropertyAccessExpression | import("ts-morph").Identifier,
  sourceFile: SourceFile,
): string | undefined {
  const sigTypes: { type: Type; node: Node }[] = [];
  const typeNodes: TypeNode[] = [];
  const detected = detectCrossFileExtern(call, callee, sourceFile, sigTypes, typeNodes);
  if (!detected) return;
  const { extern: ext, source: sourceDecl } = detected;
  const canonSym = unwrapAliasSymbol(sourceDecl.getSymbol())?.compilerSymbol;
  const renamed = ext.qualified === ext.flat && ext.qualified !== callee.getText() ? ext.qualified : undefined;
  if (_externs.has(ext.qualified)) return renamed;
  _externs.set(ext.qualified, ext);
  _externOrigins.set(ext.qualified, { sourceDecl, canonSym, explicit: false });
  // Only now that the extern is kept do its signature types become resolver
  // seeds — see `_externSigTypes` and `_externTypeNodes`.
  _externSigTypes.push(...sigTypes);
  _externTypeNodes.push(...typeNodes);
  // Recurse: scan the source decl's body for nested cross-file calls so any
  // symbol referenced by the copied spec is itself declared in the output.
  const sourceSF = sourceDecl.getSourceFile();
  const body = (sourceDecl as any).getBody?.();
  if (!body) return renamed;
  for (const inner of body.getDescendantsOfKind(SyntaxKind.CallExpression)) {
    const innerCallee = inner.getExpression();
    if (Node.isPropertyAccessExpression(innerCallee) || Node.isIdentifier(innerCallee)) {
      registerExternIfCrossFile(inner, innerCallee, sourceSF);
    }
  }
  return renamed;
}

function detectCrossFileExtern(
  call: CallExpression,
  callee: import("ts-morph").PropertyAccessExpression | import("ts-morph").Identifier,
  sourceFile: SourceFile,
  sigTypesOut: { type: Type; node: Node }[],
  typeNodesOut: TypeNode[],
): DetectedExtern | null {
  let symbol = callee.getSymbol();
  if (!symbol) return null;
  // For bare imports `import { foo } from "..."`, the call-site symbol is the
  // local ImportSpecifier — declared in the current file. Follow the alias to
  // the original `export function` declaration.
  const aliased = symbol.getAliasedSymbol();
  if (aliased) symbol = aliased;
  const decls = symbol.getDeclarations();
  if (decls.length === 0) return null;
  const currentPath = sourceFile.getFilePath();
  // A declaration in the current file is authoritative — don't resolve to a
  // same-named definition in another file.
  if (decls.some(d => d.getSourceFile().getFilePath() === currentPath)) return null;
  const externalDecls = decls.filter(d => d.getSourceFile().getFilePath() !== currentPath);
  const externalDecl = externalDecls[0];
  if (!externalDecl) return null;
  // Skip stdlib / typings — those have built-in dispatch elsewhere or are
  // genuinely out of LS's verification model.
  if (externalDecl.getSourceFile().getFilePath().endsWith(".d.ts")) return null;
  const signatures = callee.getType().getCallSignatures();
  const overloaded = signatures.length > 1
    || externalDecls.some(d => Node.isFunctionDeclaration(d) && d.isOverload());
  const sig = overloaded
    ? call.getProject().getTypeChecker().getResolvedSignature(call)
    : signatures[0];
  if (!sig) return null;
  if (isAssertionSignature(sig)) {
    throw new Error(`Imported assertion function '${callee.getText()}' is not supported`);
  }
  // Replacing a receiver by an extern name must preserve its evaluation.
  const isStaticCallee = (n: Node): boolean => Node.isIdentifier(n)
    || (Node.isPropertyAccessExpression(n) && !n.hasQuestionDotToken()
      && !n.getSymbol()?.getDeclarations().some(Node.isGetAccessorDeclaration)
      && isStaticCallee(n.getExpression()));
  if (!isStaticCallee(callee) || call.hasQuestionDotToken()) {
    if (overloaded) {
      throw new Error(`Imported overload '${callee.getText()}' requires a static, non-optional callee`);
    }
    return null;
  }
  // Skip interface/type-literal member signatures (they belong to record values,
  // not static cross-file functions) and any dotted call rooted at a parameter
  // or local variable (whose behavior depends on that value, not a global).
  if (Node.isPropertySignature(externalDecl) || Node.isMethodSignature(externalDecl)) {
    return null;
  }
  let qualified: string;
  if (Node.isPropertyAccessExpression(callee)) {
    const parts: string[] = [callee.getName()];
    let cur: Expression = callee.getExpression();
    while (Node.isPropertyAccessExpression(cur)) {
      parts.unshift(cur.getName());
      cur = cur.getExpression();
    }
    const rootDecls = cur.getSymbol()?.getDeclarations() ?? [];
    if (rootDecls.some(d => Node.isParameterDeclaration(d) || Node.isBindingElement(d) ||
        (Node.isVariableDeclaration(d) && !Node.isSourceFile(d.getVariableStatement()?.getParent())))) {
      return null;
    }
    parts.unshift(cur.getText());
    qualified = parts.join(".");
  } else {
    qualified = callee.getText();
  }
  // Includes global declarations selected by TypeScript without an import edge.
  _validateDependency(externalDecl.getSourceFile());
  // An explicit caller-side extern remains authoritative.
  const explicit = _externs.get(qualified);
  if (explicit) return { extern: explicit, source: externalDecl };
  let flat = qualified.replace(/\./g, "_");
  let signatureSource = externalDecl;
  let callSignature: ImportedCallSignature | undefined;
  if (overloaded) {
    // TypeScript returns a recovery signature even when overload resolution
    // fails. Do not turn that signature into a trusted extern.
    const callSource = call.getSourceFile();
    let diagnostics = _overloadDiagnostics.get(callSource);
    if (!diagnostics) {
      diagnostics = callSource.getPreEmitDiagnostics();
      _overloadDiagnostics.set(callSource, diagnostics);
    }
    const invalid = diagnostics.find(d => {
      const start = d.getStart();
      return d.getCategory() === ts.DiagnosticCategory.Error && start !== undefined
        && start >= call.getStart() && start < call.getEnd();
    });
    if (invalid) {
      throw new Error(`Cannot resolve imported overload '${callee.getText()}': ${call.getProject().formatDiagnosticsWithColorAndContext([invalid])}`);
    }
    const declaration = sig.getDeclaration();
    const implementation = Node.isFunctionDeclaration(declaration) ? declaration.getImplementation() : undefined;
    // Only the bound implementation owns a verified contract. A callable
    // property's signature can instead point to an unrelated function.
    if (!Node.isFunctionDeclaration(declaration) || !implementation || !externalDecls.includes(implementation)) {
      throw new Error(`Imported overload '${qualified}' requires a function implementation`);
    }
    const implParams = implementation.getParameters().filter(p => p.getName() !== "this");
    const declParams = declaration.getParameters().filter(p => p.getName() !== "this");
    // Copying a contract across a different calling convention can bind its
    // variables to the wrong arguments. Missing/default/rest arguments need
    // normalization before such an implementation contract can be lifted.
    if (implParams.length !== declParams.length || call.getArguments().length !== declParams.length
      || [...implParams, ...declParams].some(p => !Node.isIdentifier(p.getNameNode()) || p.isRestParameter())
      || call.getArguments().some(Node.isSpreadElement)) {
      throw new Error(`Imported overload '${qualified}' requires matching positional parameters and explicit arguments`);
    }
    // Explicit `undefined` invokes a default too; equal arity is insufficient.
    if (implParams.some(p => p.hasInitializer())) {
      throw new Error(`Imported overload '${qualified}' with default parameters requires argument normalization`);
    }
    signatureSource = implementation;
    callSignature = { signature: sig, declaration, call };
  }
  const impure = externIsImpure(signatureSource, qualified);

  // Reuse defining-function extraction for types and implementation contracts.
  // An overload supplies the call's types; its implementation supplies binders
  // and annotations, including `//@ type` overrides.
  if (
    (externalDecls.length === 1 || callSignature)
    && Node.isFunctionDeclaration(signatureSource)
    && !signatureSource.getParameters().some(p => Node.isObjectBindingPattern(p.getNameNode()))
  ) {
    const fnSig = extractFunctionSignature(signatureSource, { callSignature });
    if (callSignature) {
      const index = signatures.findIndex(s => s.getDeclaration() === callSignature.declaration) + 1;
      const base = `${flat}_overload${index}`;
      const key = JSON.stringify([
        qualified, callSignature.declaration.getSourceFile().getFilePath(), callSignature.declaration.getStart(),
        fnSig.typeParams, fnSig.params.map(p => p.type), fnSig.returnTy,
      ]);
      let name = _overloadNames.get(key);
      if (!name) {
        name = freshName(base);
        for (let i = 2; [..._externs.values()].some(e => e.flat === name); i++) name = freshName(`${base}_${i}`);
        _overloadNames.set(key, name);
      }
      qualified = flat = name;
    }
    const retOverride = fnSig.typeOverrideMap.has("\\result");
    const signatureDecl = callSignature?.declaration ?? signatureSource;
    for (const [i, p] of signatureDecl.getParameters().filter(p => p.getName() !== "this").entries()) {
      if (fnSig.typeOverrideMap.has(fnSig.params[i].name)) continue;
      sigTypesOut.push({ type: callSignature ? sig.getParameters()[i].getTypeAtLocation(call) : p.getType(), node: p });
      const tn = p.getTypeNode();
      if (tn) typeNodesOut.push(tn);
    }
    if (!retOverride) {
      sigTypesOut.push({ type: callSignature ? sig.getReturnType() : signatureSource.getReturnType(), node: signatureDecl });
      const rtn = signatureDecl.getReturnTypeNode();
      if (rtn) typeNodesOut.push(rtn);
    }
    return { source: signatureSource, extern: {
      qualified,
      flat,
      typeParams: fnSig.typeParams,
      params: fnSig.params,
      returnType: fnSig.returnType,
      returnTy: fnSig.returnTy,
      requires: fnSig.requires,
      ensures: fnSig.ensures,
      impure,
    } };
  }

  // Generic type parameters (e.g. `step<S, A>`). ts-morph reports param/return
  // types in the callee's own type-parameter namespace, so these names match
  // what `params`/`returnType` reference — declare them on the emitted axiom.
  const typeParams = sig.getTypeParameters().map(tp => tp.getText());
  // Print types relative to the call site (enclosingNode = callee, alias names
  // kept): a bare `TMsg`, not `import("/abs/path/transcript").TMsg` — the
  // importing module declares the datatype locally, so the axiom must use the
  // local name.
  // NoTruncation: a wide expansion (e.g. an alias for a large string-literal
  // union, not importable at the call site) must print whole — a truncated
  // union is unparseable and synthesizes an opaque decl named by its own text.
  const externTypeText = (t: Type) =>
    t.getText(callee, ts.TypeFormatFlags.UseAliasDefinedOutsideCurrentScope | ts.TypeFormatFlags.NoTruncation);
  const ctx = currentTypeCtx();
  const params = sig.getParameters().map(p => {
    const pt = p.getTypeAtLocation(callee);
    return {
      name: p.getName(),
      tsType: externTypeText(pt),
      type: extractTy(pt, undefined, ctx),
    };
  });
  const retT = sig.getReturnType();
  const returnType = externTypeText(retT);
  const returnTy = extractTy(retT, undefined, ctx);
  for (const p of sig.getParameters()) {
    sigTypesOut.push({ type: p.getTypeAtLocation(callee), node: callee });
  }
  sigTypesOut.push({ type: sig.getReturnType(), node: callee });
  // Also seed from the source declaration's syntactic type nodes: symbol-based
  // types can drop the alias symbol (the printed signature then names an alias
  // like `TypeDecls` that would otherwise synthesize opaque), while a type
  // node's type keeps it.
  const srcDecl = externalDecl as { getParameters?: () => { getTypeNode?: () => Node | undefined }[]; getReturnTypeNode?: () => Node | undefined };
  for (const sp of srcDecl.getParameters?.() ?? []) {
    const tn = sp.getTypeNode?.();
    if (tn) sigTypesOut.push({ type: tn.getType(), node: tn });
  }
  const rtn = srcDecl.getReturnTypeNode?.();
  if (rtn) sigTypesOut.push({ type: rtn.getType(), node: rtn });
  // Lift `//@ requires`/`//@ ensures` from the source declaration so callers
  // reason against the source's verified contract, not an unconstrained axiom.
  const annots = collectFunctionAnnotations(externalDecl);
  const requires = annots.filter(a => a.kind === "requires").map(a => a.expr);
  const ensures = annots.filter(a => a.kind === "ensures").map(a => a.expr);
  return { source: externalDecl, extern: { qualified, flat, typeParams, params, returnType, returnTy, requires, ensures, impure } };
}

interface SpecRefs {
  bareCalls: Set<string>;
  freeVars: Set<string>;
  typeNames: Set<string>;
}

const SPEC_BUILTIN_CALL_ARITIES = new Map<string, number>([
  ["perm", 2],
  ["MaxOfSeq", 1],
  ["MinOfSeq", 1],
]);
const SPEC_BUILTIN_GLOBALS = new Set([
  "Math", "Array", "String", "Number", "Object", "Boolean", "BigInt",
  "JSON", "Map", "Set", "Infinity", "NaN",
]);

function collectUserTypeNames(ty: Ty | undefined, out: Set<string>): void {
  if (!ty) return;
  if (ty.kind === "user") out.add(ty.name);
  else forEachTyChild(ty, c => collectUserTypeNames(c, out));
}

function collectSpecRefs(spec: string, initialBound: ReadonlySet<string>): SpecRefs | null {
  let ast: RawExpr;
  try {
    ast = parseExpr(spec);
  } catch {
    return null;
  }
  const refs: SpecRefs = { bareCalls: new Set(), freeVars: new Set(), typeNames: new Set() };
  const walk = (e: RawExpr, bound: ReadonlySet<string>): void => {
    if (e.kind === "var") {
      if (!bound.has(e.name) && e.name !== "undefined" && e.name !== "null") {
        refs.freeVars.add(e.name);
      }
      return;
    }
    if (e.kind === "call" && e.fn.kind === "var") {
      if (!bound.has(e.fn.name) && SPEC_BUILTIN_CALL_ARITIES.get(e.fn.name) !== e.args.length) {
        refs.bareCalls.add(e.fn.name);
      }
      e.args.forEach(a => walk(a, bound));
      return;
    }
    if (e.kind === "emptyCollection") {
      collectUserTypeNames(e.type, refs.typeNames);
    } else if (e.kind === "forall" || e.kind === "exists") {
      if (e.varType) {
        try { collectUserTypeNames(parseSpecType(e.varType), refs.typeNames); } catch { /* resolved later */ }
      }
      const next = new Set(bound);
      next.add(e.var);
      walk(e.body, next);
      return;
    } else if (e.kind === "lambda") {
      const next = new Set(bound);
      for (const p of e.params) {
        if (p.defaultValue) walk(p.defaultValue, bound);
        next.add(p.name);
      }
      if (!Array.isArray(e.body)) walk(e.body, next);
      return;
    }
    forEachRawExprChild(e, c => walk(c, bound));
  };
  walk(ast, initialBound);
  return refs;
}

function resolveFunctionDeclFromSymbol(sym: MorphSymbol | undefined): FunctionDeclaration | null {
  if (!sym) return null;
  const target = unwrapAliasSymbol(sym);
  if (!target) return null;
  const fnDecls = target.getDeclarations().filter(Node.isFunctionDeclaration);
  const impls = fnDecls.filter(d => !d.isOverload());
  if (impls.length !== 1 || fnDecls.length > 1) return null;
  const impl = impls[0];
  if (impl.getSourceFile().getFilePath().endsWith(".d.ts")) return null;
  if (impl.getParameters().some(p => !Node.isIdentifier(p.getNameNode()) || p.isRestParameter() || p.hasInitializer())) return null;
  return impl;
}

function registerSpecHelperExtern(name: string, decl: FunctionDeclaration, canonSym: ts.Symbol): void {
  _validateDependency(decl.getSourceFile());
  const fnSig = extractFunctionSignature(decl);
  for (const [i, p] of decl.getParameters().filter(p => p.getName() !== "this").entries()) {
    if (fnSig.typeOverrideMap.has(fnSig.params[i].name)) continue;
    _externSigTypes.push({ type: p.getType(), node: p });
    const tn = p.getTypeNode();
    if (tn) _externTypeNodes.push(tn);
  }
  if (!fnSig.typeOverrideMap.has("\\result")) {
    _externSigTypes.push({ type: decl.getReturnType(), node: decl });
    const rtn = decl.getReturnTypeNode();
    if (rtn) _externTypeNodes.push(rtn);
  }
  const impure = externIsImpure(decl, name);
  _externs.set(name, {
    qualified: name,
    flat: name,
    typeParams: fnSig.typeParams,
    params: fnSig.params,
    returnType: fnSig.returnType,
    returnTy: fnSig.returnTy,
    requires: fnSig.requires,
    ensures: fnSig.ensures,
    impure,
  });
  _externOrigins.set(name, { sourceDecl: decl, canonSym, explicit: false });
}

/** Build a concat-tree from a mixed list of literal and SpreadElement nodes.
 *  Literals collapse into arrayLiteral segments; spreads become bare expressions;
 *  segments are joined with `arrayConcat`. Used by array-literal and Math.max/min
 *  call-arg spread.
 *  Precondition: at least one element. */
function buildSpreadConcat(elems: readonly Node[], extractElement: (e: Expression) => RawExpr = extractExpr): RawExpr {
  const segments: RawExpr[] = [];
  let currentLiterals: RawExpr[] = [];
  for (const e of elems) {
    if (Node.isSpreadElement(e)) {
      if (currentLiterals.length > 0) {
        segments.push({ kind: "arrayLiteral", elems: currentLiterals });
        currentLiterals = [];
      }
      const spread = extractElement(e.getExpression());
      segments.push(spread.kind === "arrayLiteral" ? spread : { kind: "spread", expr: spread });
    } else {
      currentLiterals.push(extractElement(e as Expression));
    }
  }
  if (currentLiterals.length > 0) {
    segments.push({ kind: "arrayLiteral", elems: currentLiterals });
  }
  let result = segments[0];
  for (let i = 1; i < segments.length; i++) {
    result = { kind: "binop", op: "arrayConcat", left: result, right: segments[i] };
  }
  return result;
}

/** Extract a closed static-data initializer in its defining file's scope.
 *  Resolves dependencies by declaration so caller bindings cannot capture them;
 *  mutable bindings, calls, non-array spreads, and cycles fail closed.
 *
 *  Soundness assumption: imported constant arrays are modeled by their static
 *  initializer. If the array is mutated at runtime (through aliases, top-level
 *  code, or other modules), verification can prove a property that is false at
 *  runtime. */
function extractConstantData(node: Expression, active = new Set<VariableDeclaration>()): RawExpr {
  if (Node.isParenthesizedExpression(node) || Node.isAsExpression(node)
      || Node.isTypeAssertion(node) || Node.isSatisfiesExpression(node)) {
    return extractConstantData(node.getExpression(), active);
  }
  if (Node.isIdentifier(node)) {
    const text = node.getText();
    if (text === "undefined") return { kind: "var", name: "undefined" };
    const symbol = node.getSymbol();
    const target = unwrapAliasSymbol(symbol) ?? symbol;
    const decl = target?.getDeclarations().find(Node.isVariableDeclaration);
    const stmt = decl?.getVariableStatement();
    const init = decl?.getInitializer();
    if (!decl || !stmt || !Node.isSourceFile(stmt.getParent())
        || stmt.getDeclarationKind() !== VariableDeclarationKind.Const || !init) {
      throw new Error(`Imported constant array depends on non-constant '${text}'`);
    }
    if (active.has(decl)) throw new Error(`Cyclic imported constant array: '${decl.getName()}'`);
    _validateDependency(decl.getSourceFile());
    active.add(decl);
    try { return extractConstantData(init, active); }
    finally { active.delete(decl); }
  }
  if (Node.isArrayLiteralExpression(node)) {
    const elems = node.getElements();
    for (const elem of elems) {
      if (!Node.isSpreadElement(elem)) continue;
      const type = elem.getExpression().getType();
      if (!type.isArray() && !type.isReadonlyArray() && !type.isTuple()) {
        throw new Error(`Imported constant arrays only support array spreads: ${elem.getText()}`);
      }
    }
    const read = (expr: Expression) => extractConstantData(expr, active);
    return elems.some(Node.isSpreadElement)
      ? buildSpreadConcat(elems, read)
      : { kind: "arrayLiteral", elems: elems.map(e => read(e as Expression)) };
  }
  if (node.getKind() === SyntaxKind.NullKeyword) return { kind: "var", name: "null" };
  if (Node.isStringLiteral(node) || Node.isNoSubstitutionTemplateLiteral(node)
      || Node.isNumericLiteral(node) || Node.isBigIntLiteral(node)
      || Node.isTrueLiteral(node) || Node.isFalseLiteral(node)) return extractExpr(node);
  if (Node.isPrefixUnaryExpression(node) && node.getOperatorToken() === SyntaxKind.MinusToken) {
    return { kind: "unop", op: "-", expr: extractConstantData(node.getOperand(), active) };
  }
  throw new Error(`Unsupported imported constant array initializer: ${node.getText().slice(0, 80)}`);
}

/**
 * Maps property-name fingerprints to type alias names for collapsed single-variant unions.
 * TypeScript collapses `type X = | { kind: 'A'; ... }` to the underlying object type,
 * causing getAliasSymbol() to return null. This map lets typeToString recover the alias.
 * Populated in extractModule before type extraction; used by typeToString.
 */
let _collapsedUnionMap: Map<string, string> = new Map();

/**
 * Maps imported target `ts.Symbol`s to the local identifier bound in the module
 * (for renamed named imports like `import { type Entity as Renamed }` and
 * default imports like `import Renamed from "./dep"`). Keeps checker-resolved
 * extern signatures and cross-file type resolution aligned with local names
 * and `//@ declare-type` shadows.
 */
let _importAliasMap: Map<ts.Symbol, string> = new Map();

/**
 * Tracks which canonical target TS symbol owns each emitted type name in the
 * current module's verified surface. Populated only while `_trackCollisions` is
 * true so unused top-level declarations in selective `//@ verify` modules do
 * not collide with reachable types.
 */
let _symbolOwners: Map<string, MorphSymbol> = new Map();
let _localTypeSymbols: Map<string, MorphSymbol> = new Map();
let _trackCollisions = false;
let _checkSynthCollisions = false;

function formatSymbolOrigin(sym: MorphSymbol): string {
  const decl = sym.getDeclarations()[0];
  if (!decl) return sym.getName();
  const sf = decl.getSourceFile();
  return `${sym.getName()} (${sf.getBaseName()}:${decl.getStartLineNumber()})`;
}

function claimSymbolName(emittedName: string, sym: MorphSymbol): void {
  if (!_trackCollisions) return;
  const target = unwrapAliasSymbol(sym) ?? sym;
  if (!isTrackableTypeSymbol(target)) return;
  if (_checkSynthCollisions && _synthArrayUnions?.some(d => d.name === emittedName && isSynthArrayUnion(d))) {
    throw new Error(`Type name collision: ${formatSymbolOrigin(target)} resolves to synthesized type '${emittedName}'; import it explicitly or under a different name`);
  }
  const existing = _symbolOwners.get(emittedName);
  if (!existing) {
    _symbolOwners.set(emittedName, target);
    return;
  }
  if (existing.compilerSymbol !== target.compilerSymbol) {
    throw new Error(
      `Type name collision: distinct declarations ${formatSymbolOrigin(existing)} and ${formatSymbolOrigin(target)} both resolve to emitted name '${emittedName}'`,
    );
  }
}

function resolveImportAliasName(sym: MorphSymbol): string {
  return resolveSymbolName(sym, currentTypeCtx());
}

/**
 * Accumulator for synthesized `T[] | U` array-union datatypes.
 *
 * Plain TS unions like `string | Part[]` have no backend image (LemmaScript
 * models tagged unions only). When typeToString encounters a binary union
 * where one member is an array and the other is not array/undefined/null,
 * it synthesizes a discriminated-union TypeDeclInfo with variants
 * ArrayBranch(arr: T[]) and NonArrayBranch(val: U) and returns the synthetic
 * name in place of "T[] | U". The runtime discriminator is `Array.isArray`,
 * lowered to a tag predicate by narrow/transform.
 *
 * Set in extractModule to the module's typeDecls; cleared at end. When null,
 * typeToString falls through to the existing union path.
 */
let _synthArrayUnions: TypeDeclInfo[] | null = null;

/**
 * String-level fallback for synth detection on a `T[] | U` shape, used by
 * declare-type field parsing (where no ts-morph TypeNode is available). The
 * format inside declare-type is user-controlled and structurally simple, so
 * a split-on-` | ` is acceptable in that bounded context. Returns the synth
 * name if matched, registers a TypeDeclInfo into the accumulator, else null.
 */
function _synthFromTsTypeString(ts: string): string | null {
  if (_synthArrayUnions === null) return null;
  if (!ts.includes(" | ")) return null;
  const arms = ts.split(" | ").map(s => s.trim());
  if (arms.length !== 2) return null;
  if (arms.some(a => a === "undefined" || a === "null")) return null;
  const arrIdx = arms.findIndex(a => a.endsWith("[]"));
  if (arrIdx === -1) return null;
  const otherIdx = 1 - arrIdx;
  if (arms[otherIdx].endsWith("[]")) return null;
  const elem = arms[arrIdx].slice(0, -2);
  const other = arms[otherIdx];
  return registerSynthArrayUnion(
    _synthArrayUnions,
    elem,
    parseSpecType(elem),
    other,
    parseSpecType(other),
    isSynthNameReserved,
  );
}

/**
 * Compute a tsType string from a syntactic union TypeNode (`T | U`), preserving
 * the member nodes' source text (so `type ListId = number` stays `ListId`,
 * which ts-morph erases when you read the resolved Type). When the union matches
 * the `T[] | U` synth shape (U not array/undefined/null), registers a synth-
 * array-union TypeDeclInfo and returns its synthetic name.
 */
function _tsTypeFromUnionNode(tn: Node, ctx: ExtractTypeCtx = currentTypeCtx({ eraseGenerics: true })): string {
  if (!Node.isUnionTypeNode(tn)) return tn.getText();
  const members = tn.getTypeNodes();
  const synthName = trySynthArrayUnionFromNodes(members, ctx);
  if (synthName) return synthName;
  return members.map(m => m.getText()).join(" | ");
}

/** Generic bounds erasure map — set during extractFunction, applied in extractStmts. */
let _typeParamTyMap: Map<string, ErasedTypeParam> = new Map();

/** Effective `//@ type <name> <Type>` overrides for the function currently being
 *  extracted, so local `let`/`const` declarations bypass eager TS type
 *  extraction when explicitly overridden. */
let _fnTypeOverrides: Map<string, string> = new Map();

type PrimTag = "string" | "number" | "bigint" | "boolean";

let _deferredOverrideChecks: { tag: PrimTag; override: string; overrideTy: Ty; context: string }[] = [];

/** Return the runtime JS primitive tag when every non-nullish value of `t`
 *  unconditionally has that `typeof` result, or `null` otherwise. */
function tsPrimitiveTag(t: Type, seen: ReadonlySet<Type> = new Set()): PrimTag | null {
  if (t.isAny() || t.isUnknown() || t.isNever() || seen.has(t)) return null;
  if (t.isTypeParameter()) {
    const c = t.getConstraint();
    return c ? tsPrimitiveTag(c, new Set([...seen, t])) : null;
  }
  if (t.isUnion()) {
    const parts = t.getUnionTypes().filter(m => !m.isUndefined() && !m.isNull());
    if (parts.length === 0) return null;
    const first = tsPrimitiveTag(parts[0]!, seen);
    return first && parts.slice(1).every(m => tsPrimitiveTag(m, seen) === first) ? first : null;
  }
  if (t.isString() || t.isStringLiteral() || t.isTemplateLiteral()) return "string";
  if (t.isNumber() || t.isNumberLiteral() || constEnumInfo(t) !== undefined) return "number";
  if (t.isBigInt() || t.isBigIntLiteral()) return "bigint";
  if (t.isBoolean() || t.isBooleanLiteral()) return "boolean";
  return null;
}

function matchesPrimitiveTag(tag: PrimTag, ty: Ty): boolean {
  switch (tag) {
    case "string": return ty.kind === "string";
    case "number": return ((ty.kind === "int" || ty.kind === "nat") && !ty.big) || ty.kind === "real";
    case "bigint": return (ty.kind === "int" || ty.kind === "nat") && !!ty.big;
    case "boolean": return ty.kind === "bool";
  }
}

/** Reject `//@ type` overrides that change a definite TS primitive into an
 *  incompatible runtime type. User-named overrides are deferred until
 *  `typeDecls` is complete so aliases, unions, and records resolve accurately. */
function checkPrimitiveOverride(getTsType: () => Type, override: string, overrideTy: Ty, context: string): Ty {
  const inner = (overrideTy.kind === "optional" || overrideTy.kind === "nullish") ? overrideTy.inner : overrideTy;
  if (inner.kind === "unknown") return overrideTy;
  const tag = tsPrimitiveTag(getTsType());
  if (!tag) return overrideTy;
  if (inner.kind === "user") {
    _deferredOverrideChecks.push({ tag, override, overrideTy: inner, context });
    return overrideTy;
  }
  if (!matchesPrimitiveTag(tag, inner)) {
    throw new Error(`${context}: //@ type override '${override}' is incompatible with TypeScript type '${tag}'`);
  }
  return overrideTy;
}

function isSynthNameReserved(name: string): boolean {
  return isUserName(name) || _symbolOwners.has(name);
}

function currentTypeCtx(opts?: { eraseGenerics?: boolean }): ExtractTypeCtx {
  return {
    synthArrayUnions: _synthArrayUnions ?? undefined,
    isSynthNameReserved,
    collapsedUnionMap: _collapsedUnionMap,
    importAliasMap: _importAliasMap,
    localSourceFile: _currentSourceFile ?? undefined,
    localTypeSymbols: _localTypeSymbols,
    onSymbolName: claimSymbolName,
    typeParamMap: opts?.eraseGenerics ? _typeParamTyMap : undefined,
    isConstEnum: t => constEnumInfo(t) !== undefined,
  };
}

function _eraseGenerics(tsType: string): string {
  return eraseTypeText(tsType, _typeParamTyMap);
}

function unwrapParens(expr: Expression): Expression {
  while (Node.isParenthesizedExpression(expr)) expr = expr.getExpression();
  return expr;
}

function unsupportedAssignmentExpr(node: Expression): never {
  const source = node.getSourceFile();
  const { line, column } = source.getLineAndColumnAtPos(node.getStart());
  const kind = Node.isBinaryExpression(node) ? "assignment" : "update";
  throw new Error(`Unsupported ${kind} expression at ${source.getFilePath()}:${line}:${column}: ${node.getText().slice(0, 80)}. Use a separate assignment statement.`);
}

function extractExpr(node: Expression): RawExpr {
  // Havoc key matching: replace matching calls or new expressions with havoc expression
  if (_havocKey && (Node.isCallExpression(node) || Node.isNewExpression(node))) {
    const fnExpr = node.getExpression();
    const name = Node.isPropertyAccessExpression(fnExpr) ? fnExpr.getName()
      : Node.isIdentifier(fnExpr) ? fnExpr.getText()
      : null;
    if (name === _havocKey) {
      // Prefer the contextual type: the abstracted value stands in where the
      // surrounding code expects it, and a subclass (`new SdkError` into an
      // `Error` field) has no subtyping relation once both are opaque.
      const ty = node.getContextualType() ?? node.getType();
      return {
        kind: "havoc",
        tsType: typeToString(ty),
        type: extractTy(ty, undefined, currentTypeCtx({ eraseGenerics: true })),
      };
    }
  }

  // Numeric literal
  if (Node.isNumericLiteral(node)) {
    // ts-morph's getLiteralValue truncates exponent forms with an integer mantissa.
    return { kind: "num", value: Number(node.getText().replace(/_/g, "")) };
  }

  // BigInt literal (e.g. 32n, 0xffffn) — exact integer, with bigint division
  // semantics. Kept as a decimal string: `getLiteralValue()`/`Number()` would
  // round anything past 2^53 (`9007199254740993n` → `9007199254740992`).
  if (Node.isBigIntLiteral(node)) {
    return { kind: "bigint", value: normalizeBigIntLiteral(node.getText()) };
  }

  // Template literal: `foo${x}bar` → "foo" + x + "bar"
  if (Node.isTemplateExpression(node)) {
    const parts: RawExpr[] = [];
    // Always push the head, even when empty: a leading string literal anchors the
    // whole chain as string-typed so each interpolated value is stringified (not
    // added numerically — `${a}${b}` is concatenation, not `a + b`).
    parts.push(stringLiteral(node.getHead().getLiteralText(), node));
    for (const span of node.getTemplateSpans()) {
      parts.push(extractExpr(span.getExpression()));
      const text = span.getLiteral().getLiteralText();
      if (text) parts.push(stringLiteral(text, span));
    }
    return parts.reduce((left, right) => ({ kind: "binop", op: "+", left, right }));
  }

  // No-substitution template literal: `hello` → "hello"
  if (Node.isNoSubstitutionTemplateLiteral(node)) {
    return stringLiteral(node.getLiteralText(), node);
  }

  // String literal
  if (Node.isStringLiteral(node)) {
    return stringLiteral(node.getLiteralValue(), node);
  }

  // Boolean literals: true, false
  if (Node.isTrueLiteral(node)) return { kind: "bool", value: true };
  if (Node.isFalseLiteral(node)) return { kind: "bool", value: false };

  // Identifier
  if (Node.isIdentifier(node)) {
    const symbol = node.getSymbol();
    const target = unwrapAliasSymbol(symbol) ?? symbol;
    const decl = target?.getDeclarations().find(Node.isVariableDeclaration);
    if (decl && _currentSourceFile && decl.getSourceFile() !== _currentSourceFile &&
        !decl.getSourceFile().isDeclarationFile()) {
      const type = decl.getType();
      if (type.isArray() || type.isReadonlyArray() || type.isTuple()) {
        const localName = node.getText();
        let constant = _importedArrays.get(localName);
        if (!constant) {
          const value = extractConstantData(node);
          const elem = type.getNumberIndexType();
          if (elem?.isNever() || (type.isTuple() && type.getTupleElements().length === 0)) {
            throw new Error(`Imported constant array '${localName}' needs an explicit element type (for example, readonly string[])`);
          }
          const constTy = extractTy(type, undefined, currentTypeCtx());
          if (constTy.kind !== "array" || constTy.elem.kind === "unknown") {
            throw new Error(`Imported constant '${localName}' must be a homogeneous typed array (got ${typeToString(type)})`);
          }
          constant = {
            name: localName,
            tsType: constTy.elem.kind === "string" ? "string[]" : `${elem ? typeToString(elem) : "unknown"}[]`,
            type: constTy,
            value,
          };
          _importedArrays.set(localName, constant);
        }
        return { kind: "var", name: constant.name };
      }
    }
    return { kind: "var", name: sourceName(node) };
  }

  // this
  if (node.getKind() === SyntaxKind.ThisKeyword) {
    return { kind: "var", name: "this" };
  }

  // Resolve actual enum members through symbols, so a local value shadowing
  // an enum name remains a normal property access. Element accesses have no
  // symbol of their own; look up the literal key on the receiver instead.
  if (Node.isPropertyAccessExpression(node) || Node.isElementAccessExpression(node)) {
    const arg = Node.isElementAccessExpression(node) ? node.getArgumentExpression() : undefined;
    const symbol = Node.isPropertyAccessExpression(node) ? node.getSymbol()
      : arg && Node.isStringLiteral(arg) ? node.getExpression().getType().getProperty(arg.getLiteralValue()) : undefined;
    const member = symbol?.getDeclarations().find(Node.isEnumMember);
    if (member) {
      const info = tryExtractConstEnum(member.getParent());
      if (info) return { kind: "num", value: info.constEnumMembers!.find(m => m.name === enumMemberName(member))!.value };
    }
  }

  // Property access: x.foo or x?.foo
  // Each `?.` is its own short-circuit point — wrap the inner in a new optChain.
  // Non-`?` continuation of an existing optChain extends the chain (no new
  // short-circuit, just keep evaluating after the prior `?` succeeded).
  if (Node.isPropertyAccessExpression(node)) {
    const obj = extractExpr(node.getExpression());
    const field = node.getName();
    // Intrinsic field evidence for uninstantiated generic or optional-chain
    // receivers (`id(xs).length`, `first(rows).tags.length`, `get?.().length`):
    // only stamped when TS proves the receiver is unambiguously a built-in
    // array/homogeneous-tuple/string/map/set.
    let intrinsicField: "size" | "length" | "collectionSize" | undefined;
    if (field === "length" || field === "size") {
      const objT = node.getExpression().getType();
      const checkT = node.hasQuestionDotToken() || obj.kind === "optChain"
        ? objT.getNonNullableType() : objT;
      if (field === "length") {
        if (checkT.isTuple()) {
          if (!checkT.getAliasSymbol() && !isVariadicOrRestTuple(checkT)) {
            const pureCtx: ExtractTypeCtx = { ...currentTypeCtx(), synthArrayUnions: null, onSymbolName: undefined };
            try {
              const elems = checkT.getTupleElements().map(t => extractTy(t, undefined, pureCtx));
              if (elems.length === 0 || elems.every(t => tyEqual(t, elems[0]))) intrinsicField = "size";
            } catch { /* unsupported element type */ }
          }
        } else if (isBuiltinArrayType(checkT)) {
          intrinsicField = "size";
        } else if (checkT.isString() || checkT.isStringLiteral() ||
            (checkT.isUnion() && !checkT.getAliasSymbol() && checkT.getUnionTypes().length > 0 &&
              checkT.getUnionTypes().every(t => t.isString() || t.isStringLiteral()))) {
          intrinsicField = "length";
        }
      } else {
        const sym = unwrapAliasSymbol(checkT.getSymbol());
        if (sym && isDefaultLibSymbol(sym) &&
            (sym.getName() === "Map" || sym.getName() === "Set" || sym.getName() === "ReadonlyMap" || sym.getName() === "ReadonlySet")) {
          intrinsicField = "collectionSize";
        }
      }
    }
    const step: { kind: "field"; name: string; intrinsicField?: "size" | "length" | "collectionSize" } =
      { kind: "field", name: field, ...(intrinsicField ? { intrinsicField } : {}) };
    if (node.hasQuestionDotToken()) {
      return { kind: "optChain", obj, chain: [step] };
    }
    if (obj.kind === "optChain") {
      return { ...obj, chain: [...obj.chain, step] };
    }
    return { kind: "field", obj, field, ...(intrinsicField ? { intrinsicField } : {}) };
  }

  // Element access: arr[i] or arr?.[i]
  if (Node.isElementAccessExpression(node)) {
    const arg = node.getArgumentExpression();
    if (!arg) throw new Error(`Missing index in element access: ${node.getText()}`);
    const obj = extractExpr(node.getExpression());
    const idx = extractExpr(arg);
    if (node.hasQuestionDotToken()) {
      return { kind: "optChain", obj, chain: [{ kind: "index", idx }] };
    }
    if (obj.kind === "optChain") {
      return { ...obj, chain: [...obj.chain, { kind: "index", idx }] };
    }
    return { kind: "index", obj, idx };
  }

  // Call expression: f(a, b), x?.foo() (`?.` on the property), or x?.() (`?.` on call)
  if (Node.isCallExpression(node)) {
    // Object.fromEntries(map) → identity (Map IS Record in Dafny)
    const callee = node.getExpression();
    if (Node.isPropertyAccessExpression(callee) &&
        callee.getExpression().getText() === "Object" &&
        callee.getName() === "fromEntries" &&
        node.getArguments().length === 1) {
      return extractExpr(node.getArguments()[0] as Expression);
    }
    // Math.max(...) / Math.min(...) with spread args → MaxOfSeq(seq) / MinOfSeq(seq)
    // The spread is desugared at extract time; resolve and downstream passes
    // see an ordinary function call.
    if (Node.isPropertyAccessExpression(callee) &&
        callee.getExpression().getText() === "Math" &&
        (callee.getName() === "max" || callee.getName() === "min")) {
      const argNodes = node.getArguments();
      if (argNodes.some(a => Node.isSpreadElement(a))) {
        const combined = buildSpreadConcat(argNodes);
        const fnName = callee.getName() === "max" ? "MaxOfSeq" : "MinOfSeq";
        return { kind: "call", fn: { kind: "var", name: fnName }, args: [combined] };
      }
    }
    // Auto-extern: if the callee resolves (via ts-morph) to a symbol declared
    // in a different `.ts` file, register it as an opaque extern. Covers both
    // `Obj.method(...)` and bare `foo(...)` imports. Skipped for stdlib/.d.ts
    // declarations — those are either built-in methods (handled in dafny-emit)
    // or genuinely out of scope.
    let externName: string | undefined;
    if (_currentSourceFile && _inFunctionExtraction &&
        (Node.isPropertyAccessExpression(callee) || Node.isIdentifier(callee))) {
      externName = registerExternIfCrossFile(node, callee, _currentSourceFile);
    }
    const fn: RawExpr = externName ? { kind: "var", name: externName } : extractExpr(callee);
    const args = node.getArguments().map(a => extractExpr(a as Expression));
    if (node.hasQuestionDotToken()) {
      return { kind: "optChain", obj: fn, chain: [{ kind: "call", args }] };
    }
    if (fn.kind === "optChain") {
      return { ...fn, chain: [...fn.chain, { kind: "call", args }] };
    }
    return { kind: "call", fn, args };
  }

  // Binary expression: a + b, a === b, etc.
  if (Node.isBinaryExpression(node)) {
    const token = node.getOperatorToken().getKind();
    if (token >= SyntaxKind.FirstAssignment && token <= SyntaxKind.LastAssignment) {
      unsupportedAssignmentExpr(node);
    }
    const op = node.getOperatorToken().getText();
    // Nullish coalescing: a ?? b — single-eval, narrow rewrites to someMatch
    if (op === "??") {
      return { kind: "nullish", left: extractExpr(node.getLeft()), right: extractExpr(node.getRight()) };
    }
    return { kind: "binop", op, left: extractExpr(node.getLeft()), right: extractExpr(node.getRight()) };
  }

  // Updates are supported only where desugarStmtExpr can preserve the write.
  if ((Node.isPrefixUnaryExpression(node) || Node.isPostfixUnaryExpression(node)) &&
      (node.getOperatorToken() === SyntaxKind.PlusPlusToken || node.getOperatorToken() === SyntaxKind.MinusMinusToken)) {
    unsupportedAssignmentExpr(node);
  }

  // Prefix unary: !x, -x
  if (Node.isPrefixUnaryExpression(node)) {
    const opToken = node.getOperatorToken();
    let op: string;
    switch (opToken) {
      case SyntaxKind.ExclamationToken: op = "!"; break;
      case SyntaxKind.MinusToken: op = "-"; break;
      case SyntaxKind.PlusToken: op = "+"; break;
      default: op = String(opToken);
    }
    return { kind: "unop", op, expr: extractExpr(node.getOperand()) };
  }

  // Parenthesized: (x)
  if (Node.isParenthesizedExpression(node)) {
    return extractExpr(node.getExpression());
  }

  // Arrow function: (x) => expr or (x) => { stmts }
  if (Node.isArrowFunction(node)) {
    rejectForwardLocalCaptures(node);
    // A binding pattern is not an identifier in either backend. Keep the
    // callback arity unchanged by replacing a flat object pattern with one
    // synthetic parameter and binding its fields at the start of the body:
    //   ({ x, y: z }) => e
    // becomes, in Raw IR, the equivalent of
    //   (_lambdaParam0) => { const x = _lambdaParam0.x;
    //                        const z = _lambdaParam0.y; return e; }
    // transform's lambda flattener later turns these immutable lets back into
    // the expression form required by Dafny lambdas. More involved binding
    // semantics stay explicit errors rather than leaking pattern text into a
    // generated backend identifier.
    const destructureBindings: RawStmt[] = [];
    const lambdaCtx = currentTypeCtx({ eraseGenerics: true });
    const params = node.getParameters().map((p, paramIndex) => {
      const typeNode = p.getTypeNode();
      const pType = p.getType();
      const tsType = typeNode ? annotationTypeText(typeNode, pType) ?? typeNode.getText() : undefined;
      const type = typeNode ? extractTy(pType, typeNode, lambdaCtx) : undefined;
      const nameNode = p.getNameNode();
      if (Node.isIdentifier(nameNode)) return {
        name: sourceName(nameNode), tsType,
        ...(type ? { type } : {}),
        ...(p.isRestParameter() ? { rest: true as const } : {}),
        ...(p.getInitializer() ? {
          defaultValue: extractExpr(p.getInitializer()!),
          inferredTsType: pType.getCallSignatures().length
            ? pType.getText(p) : typeToString(pType),
          inferredType: extractTy(pType, undefined, lambdaCtx),
        } : {}),
      };
      if (Node.isArrayBindingPattern(nameNode)) {
        // ([a, , c]) => e binds each named position by index, like the
        // `const [a, , c] = arr` lowering; an elided position binds nothing.
        if (p.getInitializer()) {
          throw new Error(`defaulted array binding pattern in arrow parameter not yet supported: ${p.getText()}`);
        }
        const paramName = freshName(`_lambdaParam${paramIndex}`);
        nameNode.getElements().forEach((el, i) => {
          if (Node.isOmittedExpression(el)) return;
          if (el.getDotDotDotToken()) {
            throw new Error(`rest element in arrow parameter destructuring not yet supported: ${el.getText()}`);
          }
          if (el.getInitializer()) {
            throw new Error(`default value in arrow parameter destructuring not yet supported: ${el.getText()}`);
          }
          const localNode = el.getNameNode();
          if (!Node.isIdentifier(localNode)) {
            throw new Error(`nested binding pattern in arrow parameter destructuring not yet supported: ${el.getText()}`);
          }
          destructureBindings.push({
            kind: "let",
            name: sourceName(localNode),
            mutable: false,
            tsType: null,
            init: { kind: "index", obj: { kind: "var", name: paramName }, idx: { kind: "num", value: i } },
            line: p.getStartLineNumber(),
          });
        });
        return { name: paramName, tsType, ...(type ? { type } : {}) };
      }
      if (!Node.isObjectBindingPattern(nameNode)) {
        throw new Error(`unsupported arrow parameter binding: ${p.getName()}`);
      }
      if (p.getInitializer()) {
        throw new Error(`defaulted object binding pattern in arrow parameter not yet supported: ${p.getText()}`);
      }

      const paramName = freshName(`_lambdaParam${paramIndex}`);
      for (const el of nameNode.getElements()) {
        if (el.getDotDotDotToken()) {
          throw new Error(`rest property in arrow parameter destructuring not yet supported: ${el.getText()}`);
        }
        if (el.getInitializer()) {
          throw new Error(`default value in arrow parameter destructuring not yet supported: ${el.getText()}`);
        }
        const localNode = el.getNameNode();
        if (!Node.isIdentifier(localNode)) {
          throw new Error(`nested binding pattern in arrow parameter destructuring not yet supported: ${el.getText()}`);
        }
        const localName = localNode.getText();
        const propNode = el.getPropertyNameNode();
        if (propNode && !Node.isIdentifier(propNode)) {
          throw new Error(`computed or literal property in arrow parameter destructuring not yet supported: ${el.getText()}`);
        }
        destructureBindings.push({
          kind: "let",
          name: sourceName(localNode),
          mutable: false,
          tsType: null,
          init: {
            kind: "field",
            obj: { kind: "var", name: paramName },
            field: propNode ? propNode.getText() : localName,
          },
          line: p.getStartLineNumber(),
        });
      }
      return { name: paramName, tsType, ...(type ? { type } : {}) };
    });
    // Return type from the checker — inferred when unannotated — so resolve can
    // type return-position record literals and give the lambda a real fn type.
    const retType = node.getReturnType();
    const returnTsType = typeToString(retType);
    const returnTy = extractTy(retType, undefined, lambdaCtx);
    const body = node.getBody();
    if (Node.isExpression(body)) {
      const expr = extractExpr(body);
      const loweredBody = destructureBindings.length === 0
        ? expr
        : [...destructureBindings, { kind: "return" as const, value: expr, line: body.getStartLineNumber() }];
      return { kind: "lambda", params, body: loweredBody, returnTsType, returnTy };
    }
    if (Node.isBlock(body)) {
      return { kind: "lambda", params, body: [...destructureBindings, ...extractBody(body)], returnTsType, returnTy };
    }
    throw new Error(`Unsupported arrow function body: ${node.getText().slice(0, 80)}`);
  }

  // Array literal: [a, b, c] → arrayLiteral, with spreads → concatenation
  if (Node.isArrayLiteralExpression(node)) {
    const elems = node.getElements();
    const hasSpread = elems.some(e => Node.isSpreadElement(e));
    if (!hasSpread) {
      return { kind: "arrayLiteral", elems: elems.map(e => extractExpr(e as Expression)) };
    }
    // [a, ...b, c] → [a] + b + [c] via shared helper; mark freshClone so
    // `[...arr]` is not misread by alias analysis as a reference alias of `arr`.
    const result = buildSpreadConcat(elems);
    return markFreshClone(result);
  }

  // Object literal: { res: true, done: false } or { ...obj, res: true }
  if (Node.isObjectLiteralExpression(node)) {
    const entries: RawObjectEntry[] = [];
    for (const prop of node.getProperties()) {
      if (Node.isSpreadAssignment(prop)) {
        entries.push({ kind: "spread", expr: extractExpr(prop.getExpression()) });
      } else if (Node.isShorthandPropertyAssignment(prop)) {
        const name = prop.getName();
        entries.push({ kind: "field", name, value: { kind: "var", name: sourceName(prop.getNameNode()) } });
      } else if (Node.isPropertyAssignment(prop)) {
        const nameNode = prop.getNameNode();
        const init = prop.getInitializer();
        if (!init) continue;
        if (Node.isComputedPropertyName(nameNode)) {
          entries.push({ kind: "computed", key: extractExpr(nameNode.getExpression()), value: extractExpr(init) });
        } else {
          // String-literal keys (e.g. `"bun run": 3`) — use the unquoted literal
          // value; otherwise `prop.getName()` may include surrounding quotes.
          const name = Node.isStringLiteral(nameNode) ? nameNode.getLiteralValue() : prop.getName();
          entries.push({ kind: "field", name, value: extractExpr(init) });
        }
      }
    }
    return foldObjectLiteral(entries);
  }

  // Ternary: cond ? then : else
  if (Node.isConditionalExpression(node)) {
    return { kind: "conditional", cond: extractExpr(node.getCondition()), then: extractExpr(node.getWhenTrue()), else: extractExpr(node.getWhenFalse()) };
  }

  // Non-null assertion: expr!
  if (Node.isNonNullExpression(node)) {
    return { kind: "nonNull", expr: extractExpr(node.getExpression()) };
  }

  // new Map<K,V>() / new Set<T>() — with or without initializer
  if (Node.isNewExpression(node)) {
    const name = node.getExpression().getText();
    if (name === "Map" || name === "Set") {
      const typeArgs = node.getTypeArguments();
      const colCtx = currentTypeCtx({ eraseGenerics: true });
      // Use explicit type args if present, otherwise infer from TS type system.
      // For `Set`, extract the checker's instantiated element type so aliases
      // (`type M = string | N | U`, `type Maybe<T> = T | undefined`) resolve to
      // their actual `Option<T>` / `Nullish<T>` storage type.
      const tsType = typeArgs && typeArgs.length > 0
        ? `${name}<${typeArgs.map(t => t.getText()).join(", ")}>`
        : _eraseGenerics(typeToString(node.getType()));
      const checkerSetElem = name === "Set"
        ? (typeArgs && typeArgs.length === 1
            ? typeArgs[0].getType()
            : node.getType().getTypeArguments()[0])
        : undefined;
      const colTy: Ty = name === "Set" && checkerSetElem
        ? { kind: "set", elem: extractSetElemTy(checkerSetElem, typeArgs && typeArgs.length === 1 ? typeArgs[0] : undefined, colCtx) }
        : typeArgs && typeArgs.length > 0
          ? (name === "Map" && typeArgs.length === 2
              ? { kind: "map", key: extractTyFromNode(typeArgs[0], undefined, colCtx), value: extractTyFromNode(typeArgs[1], undefined, colCtx) }
              : name === "Set" && typeArgs.length === 1
                ? { kind: "set", elem: extractTyFromNode(typeArgs[0], undefined, colCtx) }
                : extractTy(node.getType(), undefined, colCtx))
          : extractTy(node.getType(), undefined, colCtx);
      const args = node.getArguments();
      // new Map(source) — clone existing map or build from entries
      if (name === "Map" && args && args.length === 1) {
        const argType = (args[0] as Expression).getType();
        if (extractTy(argType, undefined, colCtx).kind === "map"
            || extractBuiltinCollection(argType, colCtx)?.kind === "map") {
          // new Map(existingMap) or new Map(record) — identity (Dafny maps are value types),
          // marked freshClone so alias analysis knows JS allocates a fresh Map.
          return markFreshClone(extractExpr(args[0] as Expression));
        }
        // new Map(entries) — map-from-array constructor
        return { kind: "call", fn: { kind: "var", name: "__mapFromArray" }, args: [extractExpr(args[0] as Expression)] };
      }
      // new Set([a, b, c]) — set with initial elements
      if (name === "Set" && args && args.length === 1) {
        const arg = args[0] as Expression;
        const setElemTy = colTy.kind === "set" ? colTy.elem : undefined;
        if (Node.isArrayLiteralExpression(arg) && !arg.getElements().some(e => Node.isSpreadElement(e))) {
          return { kind: "emptyCollection", collectionType: "Set", tsType, type: colTy, initElems: arg.getElements().map(e => extractExpr(e as Expression)) };
        }
        // new Set(existingSet) — identity (sets are value types), marked freshClone,
        // carrying the constructor's element type so resolve checks widening/equality.
        if (extractTy(arg.getType(), undefined, colCtx).kind === "set"
            || extractBuiltinCollection(arg.getType(), colCtx)?.kind === "set") {
          return { kind: "setClone", expr: extractExpr(arg), elemType: setElemTy, freshClone: true };
        }
        // new Set(arr) — build a deduplicated set from the array's elements
        return { kind: "setFromArray", expr: extractExpr(arg), elemType: setElemTy };
      }
      return { kind: "emptyCollection", collectionType: name as "Map" | "Set", tsType, type: colTy };
    }
  }

  if (Node.isAsExpression(node)) {
    const expr = extractExpr(node.getExpression());
    if (expr.kind === "record" && !expr.spread) {
      const t = node.getType();
      return {
        ...expr,
        assertedTsType: typeToString(t),
        assertedType: extractTy(t, undefined, currentTypeCtx({ eraseGenerics: true })),
      };
    }
    return expr;
  }

  // delete obj[key] → map delete expression
  if (Node.isDeleteExpression(node)) {
    const expr = node.getExpression();
    if (Node.isElementAccessExpression(expr)) {
      return {
        kind: "call",
        fn: { kind: "field", obj: extractExpr(expr.getExpression()), field: "delete" },
        args: [extractExpr(expr.getArgumentExpression()!)],
      };
    }
  }

  // Preserve `null` distinctly from `undefined` so `T | null | undefined`
  // (`Nullish<T>`) and single-sentinel `T | null` / `T | undefined` stay sound (#304).
  if (Node.isNullLiteral(node)) {
    return { kind: "var", name: "null" };
  }

  // `typeof X` — only meaningful in a `typeof X === "string"` discriminator over
  // a synth `U | T[]` union (see narrow's parseTypeofStringCheck); any other use
  // survives to emit and errors there.
  if (Node.isTypeOfExpression(node)) {
    return { kind: "unop", op: "typeof", expr: extractExpr(node.getExpression()) };
  }

  throw new Error(`Unsupported expression: ${node.getText()}`);
}

// ── Annotation parsing ───────────────────────────────────────

const PREFIX = "//@ ";
const KEYWORDS = ["requires", "ensures", "contract", "invariant", "decreases", "done_with", "type"] as const;
/** The other directives (SPEC §2.1) besides options, read by keyword elsewhere.
 *  `guarded` is consumed by lemmascript-guard's manifest sweep. */
const DIRECTIVES = ["verify", "pure", "impure", "inline-ensures", "lemma-ensures", "skip", "extern", "havoc", "autohavoc", "assert", "assume",
  "ghost", "declare-type", "backend", "lean-module", "guarded"];
export type AnnotKind = (typeof KEYWORDS)[number];
/** `line` is set only for annotations in the file being extracted. */
interface Annotation { kind: AnnotKind; expr: string; line?: number }

function parseAnnotation(text: string): Annotation | null {
  if (!text.startsWith(PREFIX)) return null;
  const content = text.slice(PREFIX.length);
  const sp = content.indexOf(" ");
  if (sp === -1) return null;
  const kw = content.slice(0, sp);
  if (!(KEYWORDS as readonly string[]).includes(kw)) return null;
  return { kind: kw as AnnotKind, expr: content.slice(sp + 1).trim() };
}

function parseAnnotations(node: Node): Annotation[] {
  const result: Annotation[] = [];
  for (const range of node.getLeadingCommentRanges()) {
    const a = parseAnnotation(range.getText().trim());
    if (!a) continue;
    a.line = currentFileLine(node, range.getPos());
    result.push(a);
  }
  return result;
}

/** The line of `pos` in `node`'s file, when that is the file being extracted. */
function currentFileLine(node: Node, pos: number): number | undefined {
  const sourceFile = node.getSourceFile();
  return sourceFile === _currentSourceFile ? sourceFile.getLineAndColumnAtPos(pos).line : undefined;
}

/** Lines of the annotations whose value reached the Raw IR. */
const _readLines = new Set<number>();
/** Line spans the extractor leaves out on purpose: `//@ skip`, unselected and extern functions. */
const _skippedSpans: [number, number][] = [];

/** The annotation's expression, recording that it was read. */
function readExpr(a: Annotation): string {
  if (a.line !== undefined) _readLines.add(a.line);
  return a.expr;
}
function annotExprs(annots: Annotation[], kind: AnnotKind): string[] {
  return annots.filter(a => a.kind === kind).map(readExpr);
}
/** Only the first is read; a repeated one is reported as unread. */
function firstAnnotExpr(annots: Annotation[], kind: AnnotKind): string | null {
  const a = annots.find(a => a.kind === kind);
  return a ? readExpr(a) : null;
}
function skipSpan(node: Node): void {
  const first = node.getLeadingCommentRanges()[0];
  const from = first ? node.getSourceFile().getLineAndColumnAtPos(first.getPos()).line : node.getStartLineNumber();
  _skippedSpans.push([from, node.getEndLineNumber()]);
}

/** Report `//@` comments lsc ignores, as the `unread-annotations` option
 *  says: a malformed or unknown one, or a contract annotation where no reader
 *  looks. Other directives are checked by keyword only. TypeScript's
 *  `//@ts-…` comments are not ours. */
function checkAnnotationsRead(sourceFile: SourceFile): void {
  const mode = _extractOptions["unread-annotations"];
  if (mode === "off") return;
  const fileName = path.relative(process.cwd(), sourceFile.getFilePath());
  const errors: string[] = [];
  for (const { text: lineText, comment, index, afterCode } of fileCommentLines(sourceFile.getFullText())) {
    const text = comment.trim();
    if (!text.startsWith("//@") || text.startsWith("//@ts-")) continue;
    const line = index + 1;
    const keyword = text.match(/^\/\/@ (\S+)(?: |$)/)?.[1];
    const skipped = _skippedSpans.some(([from, to]) => from <= line && line <= to);
    const trackedDirective = keyword === "assert" || keyword === "assume" || keyword === "ghost";
    const isValidSpecDirective =
      text.startsWith("//@ assert ") || text.startsWith("//@ assume ")
      || /^\/\/@ ghost \s*(?:let\s+\w+(?:\s*:\s*[^=]+?)?|\w+)\s*=\s*.+$/.test(text);
    const isKnownDirective = DIRECTIVES.includes(keyword ?? "") || isOptionDirective(lineText);
    const read = parseAnnotation(text)
      ? _readLines.has(line) || skipped
      : trackedDirective
        ? _readLines.has(line) || (skipped && isValidSpecDirective)
        : isKnownDirective && !afterCode;
    if (!read) errors.push(`${fileName}:${line}: lsc does not read this annotation: ${text}`);
  }
  if (mode === "warn") for (const error of errors) console.error(`warning: ${error}`);
  else if (errors.length > 0) throw new Error(errors.join("\n"));
}

type StmtContainer = Block | CaseClause | DefaultClause;

/** First statement of a body, or its closing `}` when empty (carrying comments inside). */
function bodyAnchor(bodyNode: Node): Node | undefined {
  if (!Node.isBlock(bodyNode)) return bodyNode;
  return bodyNode.getStatements()[0] ?? bodyNode.getFirstChildByKind(SyntaxKind.CloseBraceToken);
}

function collectAnnotations(node: Node, body?: Node): Annotation[] {
  const own = parseAnnotations(node);
  const anchor = body && bodyAnchor(body);
  return anchor ? [...own, ...parseAnnotations(anchor)] : own;
}

// A loop's `//@ invariant`/`decreases`/`done_with` annotations live inside its
// body — never on the loop node itself. (The loop node's own leading comments
// belong to whatever precedes it; when the loop is the first statement of an
// *enclosing* loop, those comments are the enclosing loop's invariants, which
// must not leak in.) So collect from the body alone, unlike
// `collectAnnotations`, which also reads the node (needed for functions, whose
// specs may precede the declaration).
function collectLoopAnnotations(bodyNode: Node): Annotation[] {
  const anchor = bodyAnchor(bodyNode);
  return anchor ? parseAnnotations(anchor).map(a =>
    ["invariant", "decreases", "done_with"].includes(a.kind)
      ? { ...a, expr: _lexicalNames?.spec(a.expr, anchor) ?? a.expr } : a) : [];
}

/** All `//@ ` annotations for a function-like node, regardless of whether its
 *  body is a block (annotations inside the body) or an expression-body
 *  arrow (annotations only on the declaration). Used both for in-file function
 *  extraction and for pulling specs off cross-file externs. */
function collectFunctionAnnotations(fn: Node): Annotation[] {
  const body = (fn as any).getBody?.();
  return collectAnnotations(fn, body && Node.isBlock(body) ? body : undefined);
}

/** Check for a bare function annotation such as `//@ pure` or `//@ impure`.
 *  Function annotations may precede the declaration or sit at the top of its body. */
function hasBareFunctionAnnotation(node: Node, keyword: string, body?: Node): boolean {
  if (!body) {
    const fnBody = (node as any).getBody?.();
    if (fnBody && Node.isBlock(fnBody)) body = fnBody;
  }
  const anchor = body && bodyAnchor(body);
  const nodes = anchor ? [node, anchor] : [node];
  // A function's or method's directives apply to its overload group as well as its body.
  if (Node.isFunctionDeclaration(node) || Node.isMethodDeclaration(node)) nodes.push(...node.getOverloads());
  for (const n of nodes) {
    for (const range of n.getLeadingCommentRanges()) {
      if (range.getText().trim() === `//@ ${keyword}`) return true;
    }
  }
  return false;
}

/** Check for bare `//@ pure` annotation (no expression). */
function hasPureAnnotation(node: Node, body?: Node): boolean {
  return hasBareFunctionAnnotation(node, "pure", body);
}

function enclosingVariableStatement(node: Node): Node | undefined {
  let current = node.getParent();
  while (current && !Node.isSourceFile(current)) {
    if (Node.isVariableStatement(current)) return current;
    current = current.getParent();
  }
  return undefined;
}

/** A bare directive may be attached to a function, its first statement,
 *  an overload declaration, or the variable statement that owns a const arrow. */
function hasFunctionDirective(node: Node, keyword: string, parentStmt?: Node): boolean {
  if (hasBareFunctionAnnotation(node, keyword)) return true;
  if (Node.isVariableDeclaration(node)) {
    const init = node.getInitializer();
    if (init && Node.isArrowFunction(init) && hasBareFunctionAnnotation(init, keyword)) return true;
  }
  const statement = parentStmt ?? enclosingVariableStatement(node);
  return !!statement && statement.getLeadingCommentRanges()
    .some(r => r.getText().trim() === `//@ ${keyword}`);
}

function extractPureEnsuresOverride(node: Node, name: string, parentStmt?: Node): "inline" | "lemma" | undefined {
  const inline = hasFunctionDirective(node, "inline-ensures", parentStmt);
  const lemma = hasFunctionDirective(node, "lemma-ensures", parentStmt);
  if (inline && lemma) throw new Error(`${name}: cannot be both //@ inline-ensures and //@ lemma-ensures`);
  if (inline) return "inline";
  if (lemma) return "lemma";
  return undefined;
}

/** `pure`/`impure` may be attached to a function, its first statement, or the
 *  variable statement that owns a const arrow. */
function hasExternModeAnnotation(node: Node, keyword: "pure" | "impure", parentStmt?: Node): boolean {
  return hasFunctionDirective(node, keyword, parentStmt);
}

/** The first lone surrogate code unit in `value`, or -1. */
function findLoneSurrogate(value: string): number {
  for (let i = 0; i < value.length; i++) {
    const unit = value.charCodeAt(i);
    if (unit >= 0xD800 && unit <= 0xDBFF) {
      const next = value.charCodeAt(i + 1);
      if (next >= 0xDC00 && next <= 0xDFFF) { i++; continue; }
      return unit;
    }
    if (unit >= 0xDC00 && unit <= 0xDFFF) return unit;
  }
  return -1;
}

/** A source string literal, admitted only if the selected string profile can
 *  represent it (DESIGN_STRINGS.md §3). Under `unicode-scalar` a lone surrogate
 *  has no Dafny value — and Node's UTF-8 writer would silently replace it on
 *  the way out — so it is refused here with the source line instead. */
function stringLiteral(value: string, node: Node): RawExpr {
  if (_extractOptions["string-semantics"] === "unicode-scalar") {
    const lone = findLoneSurrogate(value);
    if (lone >= 0) {
      const file = node.getSourceFile();
      const { line } = file.getLineAndColumnAtPos(node.getStart());
      throw new Error(
        `${file.getFilePath()}:${line}: string literal contains an unpaired surrogate ` +
        `U+${lone.toString(16).toUpperCase()}, which "string-semantics": "unicode-scalar" cannot ` +
        `represent; select string-semantics=javascript-utf16 and dafny-library=local in lemmascript.json or //@ option directives`,
      );
    }
  }
  return { kind: "str", value };
}

function externIsImpure(node: Node, name: string, parentStmt?: Node): boolean {
  const pure = hasExternModeAnnotation(node, "pure", parentStmt);
  const impure = hasExternModeAnnotation(node, "impure", parentStmt);
  if (pure && impure) throw new Error(`${name}: extern cannot be both //@ pure and //@ impure`);
  if (impure) return true;
  if (pure) return false;
  return _extractOptions["extern-default"] === "impure";
}

// ── Type declaration extraction ──────────────────────────────

function constEnumInfo(type: Type): TypeDeclInfo | undefined {
  for (const decl of type.getSymbol()?.getDeclarations() ?? []) {
    const parent = Node.isEnumMember(decl) ? decl.getParent() : decl;
    if (Node.isEnumDeclaration(parent)) return tryExtractConstEnum(parent);
  }
  return undefined;
}

function enumMemberName(member: EnumMember): string {
  const name = member.getNameNode();
  return Node.isStringLiteral(name) ? name.getLiteralValue() : member.getName();
}

// All merged declarations must have safe-integer numeric const enum members.
// Otherwise the entire enum keeps ordinary expression and type extraction.
function tryExtractConstEnum(decl: EnumDeclaration, name = decl.getName()): TypeDeclInfo | undefined {
  const declarations = decl.getSymbol()?.getDeclarations().filter(Node.isEnumDeclaration) ?? [decl];
  const members: { name: string; value: number }[] = [];
  for (const declaration of declarations) {
    if (!declaration.isConstEnum()) return undefined;
    for (const member of declaration.getMembers()) {
      const value = member.getValue();
      if (typeof value !== "number" || !Number.isSafeInteger(value)) return undefined;
      members.push({ name: enumMemberName(member), value });
    }
  }
  return { name, kind: "alias", aliasOf: "number", aliasOfTy: { kind: "int" }, constEnumMembers: members };
}

function isNumberType(type: Type): boolean {
  const members = type.isUnion() ? type.getUnionTypes() : [type];
  return members.every(m => (m.isNumber() || m.isNumberLiteral()) && !m.isEnumLiteral());
}

/** Collect string-literal union members in syntactic source order (following
 *  direct alias references) so constructor ordering does not depend on the TS
 *  checker's cross-file literal interning order in shared-Project batch runs. */
function collectSyntacticStringLiterals(
  tn: TypeNode,
  out: string[],
  seen: Set<string>,
  visiting: Set<TypeNode> = new Set(),
): boolean {
  let cur = tn;
  while (Node.isParenthesizedTypeNode(cur)) cur = cur.getTypeNode();
  if (visiting.has(cur)) return false;
  visiting.add(cur);
  try {
    if (Node.isUnionTypeNode(cur)) {
      return cur.getTypeNodes().every(arm => collectSyntacticStringLiterals(arm, out, seen, visiting));
    }
    if (Node.isLiteralTypeNode(cur)) {
      const lit = cur.getLiteral();
      if (Node.isStringLiteral(lit) || Node.isNoSubstitutionTemplateLiteral(lit)) {
        const val = lit.getLiteralValue();
        if (!seen.has(val)) {
          seen.add(val);
          out.push(val);
        }
        return true;
      }
    }
    if (Node.isTypeReference(cur) && cur.getTypeArguments().length === 0) {
      const sym = unwrapAliasSymbol(cur.getTypeName().getSymbol());
      const targetDecl = sym?.getDeclarations().find(Node.isTypeAliasDeclaration);
      const targetNode = targetDecl?.getTypeNode();
      if (targetNode) {
        return collectSyntacticStringLiterals(targetNode, out, seen, visiting);
      }
    }
    return false;
  } finally {
    visiting.delete(cur);
  }
}

function extractTypeDecl(decl: TypeAliasDeclaration, extraDecls?: TypeDeclInfo[]): TypeDeclInfo | null {
  const name = decl.getName();
  const type = decl.getType();
  const typeParams = decl.getTypeParameters().map(tp => tp.getName());
  const tpField = typeParams.length > 0 ? typeParams : undefined;
  const ctx = currentTypeCtx();

  // Leading `//@ type <ty>` overrides extraction — the declared TS type is
  // replaced by the annotated backend type. Used to coerce literal unions
  // (`5 | 15 | 30` → `nat`) and other types LS can't model precisely.
  const override = firstAnnotExpr(parseAnnotations(decl), "type");
  if (override) {
    return { name, typeParams: tpField, kind: "alias", aliasOf: override, aliasOfTy: checkPrimitiveOverride(() => type, override, parseSpecType(override), `type ${name}`) };
  }

  const enumInfo = constEnumInfo(type);
  if (enumInfo) {
    // A type alias preserves numeric behavior but creates no value binding.
    return { ...enumInfo, name, constEnumMembers: [] };
  }

  // Numeric literal unions are numbers at runtime. Keeping the alias without
  // its numeric target would make conditions treat its values as objects.
  if (isNumberType(type)) {
    const rhs = decl.getTypeNode();
    if (rhs && Node.isTypeReference(rhs) && rhs.getTypeArguments().length === 0) {
      const rhsTy = extractTy(type, rhs, ctx);
      if (rhsTy.kind === "user") {
        return { name, typeParams: tpField, kind: "alias", aliasOf: rhsTy.name, aliasOfTy: rhsTy };
      }
    }
    return { name, typeParams: tpField, kind: "alias", aliasOf: "number", aliasOfTy: { kind: "int" } };
  }

  if (type.isUnion()) {
    const members = type.getUnionTypes();
    if (members.every(m => m.isStringLiteral())) {
      const declNode = decl.getTypeNode();
      const syntacticValues: string[] = [];
      const useSyntactic = declNode
        && collectSyntacticStringLiterals(declNode, syntacticValues, new Set())
        && syntacticValues.length === members.length;
      return {
        name,
        typeParams: tpField,
        kind: "string-union",
        values: useSyntactic ? syntacticValues : members.map(m => m.getLiteralValue() as string),
      };
    }
    if (members.every(m => m.isObject())) {
      const discriminant = findDiscriminant(members);
      if (discriminant) {
        const variants: VariantInfo[] = members.map(m => {
          const tagProp = m.getProperty(discriminant);
          const tagType = tagProp?.getTypeAtLocation(decl);
          const tag = tagType?.isStringLiteral() ? String(tagType.getLiteralValue())
            : tagType?.getText() ?? "unknown";
          const fields: FieldInfo[] = [];
          for (const prop of m.getProperties()) {
            if (prop.getName() === discriminant) continue;
            const propType = prop.getTypeAtLocation(decl);
            let tsType = typeToString(propType);
            const propDecl = prop.getDeclarations()[0];
            const recoveredNode = declaredTypeNodeIfBetter(propDecl, tsType);
            if (recoveredNode) tsType = recoveredNode.getText();
            let fieldTy = extractTy(propType, recoveredNode, ctx);
            if (propDecl && (propDecl as any).hasQuestionToken?.()) {
              // Normalize checker output that puts `undefined` first, then
              // ensure exactly one trailing `| undefined`.
              if (tsType.startsWith("undefined | ")) tsType = `${tsType.slice("undefined | ".length)} | undefined`;
              else if (!tsType.includes(" | undefined")) tsType = `${tsType} | undefined`;
              fieldTy = wrapNullability(fieldTy, false, true);
            }
            const isMethod = propDecl && (Node.isMethodDeclaration(propDecl) || Node.isMethodSignature(propDecl))
              ? { isMethod: true as const } : {};
            fields.push({ name: prop.getName(), tsType, type: fieldTy, ...isMethod });
          }
          return { name: tag, fields };
        });
        return { name, typeParams: tpField, kind: "discriminated-union", discriminant, variants };
      }
    }
  }

  // Single-variant discriminated union: type X = | { kind: 'Foo', ... }
  // TypeScript collapses single-member unions to their member type,
  // so type.isUnion() returns false. Detect by checking the source text
  // for union syntax '|' AND a string-literal discriminant field.
  if (type.isObject() && !type.isIntersection()) {
    const srcText = decl.getTypeNode()?.getText() ?? "";
    if (srcText.includes("|")) {
      const disc = findDiscriminant([type]);
      if (disc) {
        const tagProp = type.getProperty(disc);
        const tagType = tagProp?.getTypeAtLocation(decl);
        const tag = tagType?.isStringLiteral() ? String(tagType.getLiteralValue()) : null;
        if (tag) {
          const fields: FieldInfo[] = [];
          for (const prop of type.getProperties()) {
            if (prop.getName() === disc) continue;
            const propDecl = prop.getDeclarations()[0];
            const isMethod = propDecl && (Node.isMethodDeclaration(propDecl) || Node.isMethodSignature(propDecl))
              ? { isMethod: true as const } : {};
            const propType = prop.getTypeAtLocation(decl);
            fields.push({ name: prop.getName(), tsType: typeToString(propType), type: extractTy(propType, undefined, ctx), ...isMethod });
          }
          return { name, typeParams: tpField, kind: "discriminated-union", discriminant: disc, variants: [{ name: tag, fields }] };
        }
      }
    }
  }

  // Function-type alias: `type Comparator = (a: T, b: T) => boolean` —
  // ts-morph reports these as object-typed with a call signature and no
  // user-visible properties. Emit as a Dafny `type X = (...) -> R` alias.
  if (type.isObject()) {
    const callSigs = type.getCallSignatures();
    if (callSigs.some(isAssertionSignature)) {
      throw new Error(`Assertion function type alias '${name}' is not supported`);
    }
    const sig = callSigs.length === 1 ? callSigs[0] : undefined;
    const hasProps = type.getProperties().length > 0;
    if (sig && !hasProps) {
      const paramTypes = sig.getParameters().map(p => p.getTypeAtLocation(decl));
      const retType = sig.getReturnType();
      const params = paramTypes.map((pt, i) => `_p${i}: ${typeToString(pt)}`);
      const ret = typeToString(retType);
      return {
        name,
        kind: "alias",
        aliasOf: `(${params.join(", ")}) => ${ret}`,
        aliasOfTy: {
          kind: "fn",
          params: paramTypes.map(pt => extractTy(pt, undefined, ctx)),
          result: extractTy(retType, undefined, ctx),
        },
      };
    }
  }
  if (type.isTuple() && isVariadicOrRestTuple(type)) {
    throw new Error(`Variadic/rest tuple type '${name}' is not supported`);
  }
  // Array-type alias: `type Board = number[]` → alias to the seq type, not a
  // record. Arrays report as object types, so this must precede the record
  // branch, which would otherwise enumerate the Array prototype as fields.
  // Build the element type directly: typeToString(type) would return the
  // alias's own name (via getAliasSymbol), yielding a self-referential alias.
  if (isBuiltinArrayType(type)) {
    const elem = type.getArrayElementTypeOrThrow();
    return {
      name,
      typeParams: tpField,
      kind: "alias",
      aliasOf: `${typeToString(elem)}[]`,
      aliasOfTy: { kind: "array", elem: extractTy(elem, undefined, ctx) },
    };
  }
  // Map/Set/Record type aliases (`type Multiset = Map<string, number>`,
  // `type Tags = Set<string>`, `type Counts = Record<string, number>`) also
  // report as object types and must precede `extractRecord`, which would
  // otherwise enumerate `Map.prototype` / `Set.prototype` methods as fields.
  const builtinCol = extractBuiltinCollection(type, ctx, decl.getTypeNode());
  if (builtinCol && (builtinCol.kind === "map" || builtinCol.kind === "set")) {
    return {
      name,
      typeParams: tpField,
      kind: "alias",
      aliasOfTy: builtinCol,
    };
  }
  if (isDefaultLibCollectionSymbol(type.getSymbol())) {
    throw new Error(`Collection type alias '${name}' cannot preserve declared type arguments`);
  }
  if (type.isObject() || type.isIntersection()) return extractRecord(name, type, decl, undefined, extraDecls);
  // Primitive type alias: type TaskId = number → alias.
  // Skip self-referential fallback when a cross-file unmodelable alias (e.g.
  // `type Thing<T> = T | number`) is imported under a different local alias:
  // `typeToString(type)` returns the local alias name (`Array`), which differs
  // from `decl.getName()` (`Thing`) even though both refer to the same alias.
  const declSym = unwrapAliasSymbol(decl.getSymbol());
  const typeAliasSym = unwrapAliasSymbol(type.getAliasSymbol());
  if (declSym && typeAliasSym && declSym.compilerSymbol === typeAliasSym.compilerSymbol) {
    return null;
  }
  const tsType = typeToString(type);
  if (tsType !== name) {
    return { name, kind: "alias", aliasOf: tsType, aliasOfTy: extractTy(type, undefined, ctx) };
  }
  return null;
}

function fieldTypeOverride(node: Node | undefined): string | undefined {
  if (!node || !(Node.isPropertyDeclaration(node) ||
      (Node.isPropertySignature(node) && Node.isInterfaceDeclaration(node.getParent())))) return undefined;
  const text = node.getTrailingCommentRanges().map(r => r.getText()).join(" ");
  const type = text.match(/\/\/@ type (\w+)/)?.[1];
  return type === undefined ? undefined : readExpr({ kind: "type", expr: type, line: currentFileLine(node, node.getEnd()) });
}

function extractInterface(decl: InterfaceDeclaration, extraDecls?: TypeDeclInfo[]): TypeDeclInfo | null {
  if (decl.getType().getCallSignatures().some(isAssertionSignature)) {
    throw new Error(`Assertion callable interface '${decl.getName()}' is not supported`);
  }
  // Collect field type overrides from trailing //@ type annotations
  const overrides = new Map<string, string>();
  for (const member of decl.getMembers()) {
    if (Node.isPropertySignature(member)) {
      const override = fieldTypeOverride(member);
      if (override) overrides.set(member.getName(), override);
    }
  }
  return extractRecord(decl.getName(), decl.getType(), decl, overrides, extraDecls);
}

function extractRecord(name: string, type: Type, locationNode: Node, overrides?: Map<string, string>, extraDecls?: TypeDeclInfo[]): TypeDeclInfo | null {
  const props = type.getProperties();
  if (props.length === 0) return null;
  const ctx = currentTypeCtx();
  const fields: FieldInfo[] = [];
  for (const prop of props) {
    const propDecl = prop.getDeclarations()[0];
    const optionalKey = propDecl && (propDecl as any).hasQuestionToken?.() ? { optionalKey: true } : {};
    const isMethod = propDecl && (Node.isMethodDeclaration(propDecl) || Node.isMethodSignature(propDecl))
      ? { isMethod: true as const } : {};
    const override = overrides?.get(prop.getName());
    if (override) {
      const overrideTy = checkPrimitiveOverride(() => prop.getTypeAtLocation(locationNode), override, parseSpecType(override), `${name}.${prop.getName()}`);
      fields.push({ name: prop.getName(), tsType: override, type: overrideTy, ...optionalKey, ...isMethod });
      continue;
    }

    const propType = prop.getTypeAtLocation(locationNode);
    let tsType = typeToString(propType);
    const recoveredNode = declaredTypeNodeIfBetter(propDecl, tsType);
    if (recoveredNode) tsType = recoveredNode.getText();
    let fieldTy = extractTy(propType, recoveredNode, ctx);
    // Optional property: `foo?: T` reports as `T` (ts-morph strips the
    // `| undefined` from a question-token type). Add it back so the field
    // resolves to `Optional<T>`.
    if (optionalKey.optionalKey) {
      // Normalize checker output that puts `undefined` first, then ensure
      // exactly one trailing `| undefined`.
      if (tsType.startsWith("undefined | ")) tsType = `${tsType.slice("undefined | ".length)} | undefined`;
      else if (!tsType.includes(" | undefined")) tsType = `${tsType} | undefined`;
      fieldTy = wrapNullability(fieldTy, false, true);
    }

    // Inline anonymous object types: ts-morph names them __type.
    // Generate a synthetic named record and reference it by name instead.
    if (extraDecls && tsType.includes("__type")) {
      let innerType = propType;
      let isOptional = false;
      if (propType.isUnion()) {
        const uTypes = propType.getUnionTypes();
        const nonUndef = uTypes.filter(t => !t.isUndefined());
        if (uTypes.some(t => t.isUndefined()) && nonUndef.length === 1) {
          innerType = nonUndef[0];
          isOptional = true;
        }
      }
      if (innerType.isObject() && !isBuiltinArrayType(innerType)) {
        const fName = prop.getName();
        const synName = name + fName.charAt(0).toUpperCase() + fName.slice(1);
        const extracted = extractRecord(synName, innerType, locationNode, undefined, extraDecls);
        if (extracted) {
          extraDecls.push(extracted);
          tsType = isOptional ? `${synName} | undefined` : synName;
          fieldTy = wrapNullability({ kind: "user", name: synName }, false, isOptional || !!optionalKey.optionalKey);
        }
      }
    }

    fields.push({ name: prop.getName(), tsType, type: fieldTy, ...optionalKey, ...isMethod });
  }
  return { name, kind: "record", fields };
}

function findDiscriminant(members: Type[]): string | null {
  if (members.length === 0) return null;
  const firstProps = members[0].getProperties();
  for (const prop of firstProps) {
    const name = prop.getName();
    const allHave = members.every(m => {
      const p = m.getProperty(name);
      if (!p) return false;
      const t = p.getDeclarations()[0] ? p.getTypeAtLocation(p.getDeclarations()[0]) : null;
      return (t?.isStringLiteral() || t?.isBooleanLiteral()) ?? false;
    });
    if (allHave) return name;
  }
  return null;
}

/** Recover a field's *declared* type text when the semantic printer degraded
 *  to ts-morph's anonymous `__type` — a self-referential alias reached
 *  through a `| null` union expands structurally and loses its name. The
 *  syntactic node text preserves the alias spelling (`TExpr | null`). Only
 *  plain reference text is used: inline object literals (containing `{`)
 *  keep the `__type` marker so record synthesis can handle them. */
function declaredTypeNodeIfBetter(propDecl: Node | undefined, tsType: string): TypeNode | undefined {
  if (!tsType.includes("__type") || !propDecl) return undefined;
  const tn = (propDecl as { getTypeNode?: () => TypeNode | undefined }).getTypeNode?.();
  if (!tn) return undefined;
  const text = tn.getText();
  if (text.includes("__type") || text.includes("{")) return undefined;
  return tn;
}

/** When an annotation uses an indexed access type (`T["k"]`, `T["k"][number]`),
 *  render the checker's resolved type instead of raw bracket syntax. */
function annotationTypeText(tn: TypeNode, type: Type): string | undefined {
  return hasIndexedAccessType(tn) ? typeToString(type) : undefined;
}

function typeToString(type: Type): string {
  return typeToTsString(type, currentTypeCtx());
}

function markFreshClone(e: RawExpr): RawExpr {
  if (e.kind === "nonNull") {
    return { ...e, expr: markFreshClone(e.expr) };
  }
  if (e.kind === "var" || e.kind === "field" || e.kind === "index" || e.kind === "call" ||
      e.kind === "spread" || e.kind === "setFromArray" || e.kind === "setClone") {
    return { ...e, freshClone: true };
  }
  return e;
}

const COMPOUND_OPS: Record<string, string> = {
  "+=": "+", "-=": "-", "*=": "*", "/=": "/", "%=": "%",
  "<<=": "<<", ">>=": ">>", "|=": "|", "&=": "&", "^=": "^", "**=": "**",
};

/** Desugar a statement-position side-effecting expression — `x = e`, `x += e`,
 *  `i++`, `arr[i] = v`, etc. — into a `RawAssign`. Returns null when no shape
 *  match (caller emits a plain `{kind: "expr"}` or errors). Called by both
 *  `ExpressionStatement` extraction (wrapped) and the C-style for-loop
 *  incrementor (bare Expression — same shape, no `;` wrapper). */
function desugarStmtExpr(expr: Expression, line: number): RawStmt | null {
  expr = unwrapParens(expr);
  if (Node.isBinaryExpression(expr)) {
    const opText = expr.getOperatorToken().getText();
    const left = unwrapParens(expr.getLeft());
    if (opText === "=" && Node.isElementAccessExpression(left)) {
      const receiver = unwrapParens(left.getExpression());
      const obj = extractExpr(receiver);
      const idx = extractExpr(left.getArgumentExpression()!);
      const val = extractExpr(expr.getRight());
      const target = sourceName(receiver);
      const withCall: RawExpr = { kind: "call", fn: { kind: "field", obj, field: "with" }, args: [idx, val] };
      return { kind: "assign", target, value: withCall, line };
    }
    if (opText === "=") {
      return { kind: "assign", target: sourceName(left), value: extractExpr(expr.getRight()), line };
    }
    const compound = COMPOUND_OPS[opText];
    if (compound) {
      const target = sourceName(left);
      return {
        kind: "assign", target,
        value: { kind: "binop", op: compound, left: extractExpr(left), right: extractExpr(expr.getRight()) },
        line,
      };
    }
  }
  if ((Node.isPostfixUnaryExpression(expr) || Node.isPrefixUnaryExpression(expr)) &&
      (expr.getOperatorToken() === SyntaxKind.PlusPlusToken || expr.getOperatorToken() === SyntaxKind.MinusMinusToken)) {
    const operand = unwrapParens(expr.getOperand());
    const target = sourceName(operand);
    const op = expr.getOperatorToken() === SyntaxKind.PlusPlusToken ? "+" : "-";
    return {
      kind: "assign", target,
      value: { kind: "binop", op, left: extractExpr(operand), right: { kind: "num", value: 1 } },
      line,
    };
  }
  return null;
}

// ── Statement extraction ─────────────────────────────────────

/** Parse ghost and assert annotations in their original lexical scope. */
function parseSpecComments(ranges: ReturnType<Node["getLeadingCommentRanges"]>, line: number, location: Node): (RawGhostLet | RawGhostAssign | import("./rawir.js").RawAssert)[] {
  return ranges.flatMap(range => parseSpecComment(range.getText().trim(), line, location, range.getPos()));
}

function markSpecLineRead(location: Node, pos: number): void {
  const line = currentFileLine(location, pos);
  if (line !== undefined) _readLines.add(line);
}

function parseSpecComment(text: string, line: number, location: Node, pos: number): (RawGhostLet | RawGhostAssign | import("./rawir.js").RawAssert)[] {
  if (!text.startsWith(PREFIX)) return [];
  const content = text.slice(PREFIX.length);
  const spec = (expr: string) => _lexicalNames?.spec(expr, location, pos) ?? expr;
  if (content.startsWith("assert ")) {
    markSpecLineRead(location, pos);
    return [{ kind: "assert", expr: spec(content.slice(7).trim()), line }];
  }
  if (content.startsWith("assume ")) {
    markSpecLineRead(location, pos);
    return [{ kind: "assert", expr: spec(content.slice(7).trim()), line, assumed: true }];
  }
  if (!content.startsWith("ghost ")) return [];
  const ghostBody = content.slice(6).trim();
  const letMatch = ghostBody.match(/^let\s+(\w+)(?:\s*:\s*([^=]+?))?\s*=\s*(.+)$/);
  if (letMatch) {
    const init = spec(letMatch[3].trim());
    const name = _lexicalNames?.ghost(letMatch[1], location, pos) ?? letMatch[1];
    markSpecLineRead(location, pos);
    return [{ kind: "ghostLet", name, tsType: letMatch[2]?.trim() ?? null, init, line }];
  }
  const assignMatch = ghostBody.match(/^(\w+)\s*=\s*(.+)$/);
  if (!assignMatch) return [];
  const rawTarget = assignMatch[1];
  const target = _lexicalNames ? _lexicalNames.ghostTarget(rawTarget, location, pos) : rawTarget;
  if (!target) {
    throw new Error(`//@ ghost assignment target '${rawTarget}' at line ${line} is not a visible ghost variable`);
  }
  markSpecLineRead(location, pos);
  return [{ kind: "ghostAssign", target, value: spec(assignMatch[2].trim()), line }];
}

function containerOpenToken(container: StmtContainer): Node | undefined {
  return Node.isBlock(container)
    ? container.getFirstChildByKind(SyntaxKind.OpenBraceToken)
    : container.getFirstChildByKind(SyntaxKind.ColonToken);
}

function containerEndPos(container: StmtContainer): number {
  if (Node.isBlock(container)) {
    return container.getFirstChildByKindOrThrow(SyntaxKind.CloseBraceToken).getStart();
  }
  const next = container.getNextSibling();
  return next ? next.getStart() : container.getParentOrThrow().getFirstChildByKindOrThrow(SyntaxKind.CloseBraceToken).getStart();
}

/** Parse TypeScript native comment ranges bounded to `endPos` so empty `/**\/`
 *  comments cannot make ts-morph's synthetic trivia scanner leak past a block
 *  or switch-clause boundary. */
function parseBoundedComments(
  ranges: readonly ts.CommentRange[] | undefined,
  location: Node,
  endPos: number,
): (RawGhostLet | RawGhostAssign | import("./rawir.js").RawAssert)[] {
  if (!ranges) return [];
  const sf = location.getSourceFile();
  const text = sf.getFullText();
  const out: (RawGhostLet | RawGhostAssign | import("./rawir.js").RawAssert)[] = [];
  for (const r of ranges) {
    if (r.end > endPos) continue;
    const line = sf.getLineAndColumnAtPos(r.pos).line;
    out.push(...parseSpecComment(text.slice(r.pos, r.end).trim(), line, location, r.pos));
  }
  return out;
}

/** True when `s` closes with a `}` block (including `switch` and `else if`
 *  chains ending in a block). A trailing comment after that `}` belongs to
 *  the outermost statement closing there, not inside an inner branch. */
function endsWithBlock(s: Node): boolean {
  if (Node.isBlock(s) || Node.isSwitchStatement(s)) return true;
  if (Node.isWhileStatement(s) || Node.isForStatement(s)
      || Node.isForOfStatement(s) || Node.isForInStatement(s)) {
    return endsWithBlock(s.getStatement());
  }
  if (Node.isIfStatement(s)) {
    const tail = s.getElseStatement() ?? s.getThenStatement();
    return endsWithBlock(tail);
  }
  return false;
}

/** Splice `update` before each `continue` in the same loop scope. Recurses
 *  into `if`/`switch` (same scope) but not nested `while`/`forof` (they own
 *  their own continue). Used by the C-style `for` desugar so a `continue`
 *  doesn't skip the loop update. The `update` node is shared by reference —
 *  the IR is transformed functionally downstream (no in-place mutation), so
 *  aliasing it across the body is safe. */
function insertUpdateBeforeContinue(stmts: RawStmt[], update: RawStmt): RawStmt[] {
  const out: RawStmt[] = [];
  for (const s of stmts) {
    if (s.kind === "continue") {
      out.push(update, s);
    } else if (s.kind === "if") {
      out.push({ ...s, then: insertUpdateBeforeContinue(s.then, update), else: insertUpdateBeforeContinue(s.else, update) });
    } else if (s.kind === "switch") {
      out.push({
        ...s,
        cases: s.cases.map(c => ({ ...c, body: insertUpdateBeforeContinue(c.body, update) })),
        defaultBody: insertUpdateBeforeContinue(s.defaultBody, update),
      });
    } else {
      out.push(s);
    }
  }
  return out;
}

function extractBody(node: Node): RawStmt[] {
  if (Node.isBlock(node) || Node.isCaseClause(node) || Node.isDefaultClause(node)) {
    return extractStmts(node.getStatements(), node);
  }
  // A braceless body/branch that ends with `}` (e.g. `else if (...) { ... }`)
  // shares its closing `}` with the enclosing statement, which owns any
  // trailing directive on that line.
  return extractStmts([node], undefined, !endsWithBlock(node));
}

function extractStmts(stmts: Node[], container?: StmtContainer, allowEndTrailing = true): RawStmt[] {
  return _lexicalNames
    ? _lexicalNames.withScope(() => extractScopedStmts(stmts, container, allowEndTrailing))
    : extractScopedStmts(stmts, container, allowEndTrailing);
}

function extractScopedStmts(stmts: Node[], container?: StmtContainer, allowEndTrailing = true): RawStmt[] {
  const result: RawStmt[] = [];
  const openToken = container ? containerOpenToken(container) : undefined;
  const endPos = container ? containerEndPos(container) : Infinity;
  const text = container?.getSourceFile().getFullText();
  if (openToken && text !== undefined) {
    result.push(...parseBoundedComments(ts.getTrailingCommentRanges(text, openToken.getEnd()), openToken, endPos));
  }
  for (let i = 0; i < stmts.length; i++) {
    const s = stmts[i]!;
    const line = s.getStartLineNumber();

    // Ghost annotations from leading comments → inject before this statement
    const leadingComments = s.getLeadingCommentRanges();
    result.push(...parseSpecComments(leadingComments, line, s));

    // //@ skip — omit this statement from the verification model
    if (leadingComments.some(r => r.getText().trim() === "//@ skip")) {
      skipSpan(s);
      continue;
    }

    extractStmt(s, line, result);

    // Same-line trailing directives after a non-terminating statement (e.g.
    // `t = 1; //@ assert t === 1`). Terminators (`return`/`break`/`continue`/
    // `throw`) leave trailing directives unread so `unread-annotations` flags
    // them instead of emitting unreachable dead code; braceless compound
    // statements defer to their innermost leaf child so directives run once.
    const isTerminator = Node.isReturnStatement(s) || Node.isBreakStatement(s)
      || Node.isContinueStatement(s) || Node.isThrowStatement(s);
    const isBracelessCompound = (Node.isIfStatement(s) || Node.isWhileStatement(s)
      || Node.isForStatement(s) || Node.isForOfStatement(s) || Node.isForInStatement(s))
      && !endsWithBlock(s);
    if (!isTerminator && !isBracelessCompound && (allowEndTrailing || i < stmts.length - 1)) {
      const stmtText = text ?? s.getSourceFile().getFullText();
      result.push(...parseBoundedComments(ts.getTrailingCommentRanges(stmtText, s.getEnd()), s, endPos));
    }
  }
  // Ghost/assert/assume comments after the last statement, or in an empty block/clause.
  if (container && text !== undefined) {
    if (stmts.length > 0) {
      const last = stmts[stmts.length - 1];
      result.push(...parseBoundedComments(
        ts.getLeadingCommentRanges(text, last.getEnd()), openToken ?? last, endPos));
    } else if (openToken) {
      result.push(...parseBoundedComments(
        ts.getLeadingCommentRanges(text, openToken.getEnd()), openToken, endPos));
    }
  }
  return result;
}

function extractStmt(s: Node, line: number, result: RawStmt[]): void {
    if (Node.isVariableStatement(s)) {
      const havoc = havocDirective(s);
      const havocType = havoc?.type ?? null;   // //@ havoc : Type
      const havocKey = havoc?.key ?? null;     // //@ havoc key
      const isHavoc = !!havoc;
      for (const d of s.getDeclarations()) {
        // Havoc on destructuring: emit each named binding as a separate havoced variable
        const nameNode = d.getNameNode();
        if (isHavoc && !havocKey && Node.isObjectBindingPattern(nameNode)) {
          const rhsType = d.getType();
          const havocTypes = havocType?.split(",").map(t => t.trim()) ?? [];
          const elements = nameNode.getElements();
          for (let ei = 0; ei < elements.length; ei++) {
            const el = elements[ei];
            const name = sourceName(el.getNameNode());
            const propType = rhsType.getProperty(el.getPropertyNameNode()?.getText() ?? el.getName())?.getTypeAtLocation(d);
            const havocElemType = havocTypes[ei];
            const parsedHavoc = havocElemType ? parseSpecType(havocElemType) : undefined;
            const stmtCtx = currentTypeCtx({ eraseGenerics: true });
            const tsType = havocElemType ?? (propType ? _eraseGenerics(typeToString(propType)) : "unknown");
            const elemTy: Ty = parsedHavoc ?? (propType ? extractTy(propType, undefined, stmtCtx) : { kind: "unknown" });
            result.push({
              kind: "let", name, mutable: s.getDeclarationKind() === "let",
              tsType, type: elemTy,
              init: { kind: "havoc", tsType, type: elemTy }, line,
            });
          }
          continue;
        }
        // Array destructuring: const [a, , c, ...rest] = arr → individual lets,
        // each picking from `arr` by position. Rest (if present) must be last
        // and emits as `arr.slice(N)`. Omitted slots (`,,`) are skipped. Nested
        // binding patterns throw — extend the helper here when a case study
        // hits them.
        if (!isHavoc && Node.isArrayBindingPattern(nameNode)) {
          const elements = nameNode.getElements();
          const initializer = d.getInitializer();
          if (initializer) {
            const stmtCtx = currentTypeCtx({ eraseGenerics: true });
            let initExpr: RawExpr = extractExpr(initializer);
            let initVar: RawExpr = initExpr;
            if (initExpr.kind !== "var") {
              const tempName = freshName(`_destr${_destrCounter++}`);
              const initT = initializer.getType();
              const initTs = _eraseGenerics(typeToString(initT));
              result.push({
                kind: "let", name: tempName, mutable: false,
                tsType: initTs, type: extractTy(initT, undefined, stmtCtx), init: initExpr, line,
              });
              initVar = { kind: "var", name: tempName };
            }
            for (let i = 0; i < elements.length; i++) {
              const el = elements[i];
              if (Node.isOmittedExpression(el)) continue;
              if (!Node.isBindingElement(el)) continue;
              const inner = el.getNameNode();
              if (!Node.isIdentifier(inner)) {
                throw new Error(`nested binding pattern in array destructuring not yet supported: ${el.getText()}`);
              }
              const name = sourceName(inner);
              const isRest = !!el.getDotDotDotToken();
              const elT = el.getType();
              const elTs = _eraseGenerics(typeToString(elT));
              const init: RawExpr = isRest
                ? { kind: "call",
                    fn: { kind: "field", obj: initVar, field: "slice" },
                    args: [{ kind: "num", value: i }] }
                : { kind: "index", obj: initVar, idx: { kind: "num", value: i } };
              result.push({
                kind: "let", name, mutable: s.getDeclarationKind() === "let",
                tsType: elTs, type: extractTy(elT, undefined, stmtCtx), init, line,
              });
            }
            continue;
          }
        }
        // Object destructuring: bind properties in order, then remove the
        // selected keys when constructing a map's rest binding.
        if (!isHavoc && Node.isObjectBindingPattern(nameNode)) {
          const elements = nameNode.getElements();
          const hasRest = elements.some(el => el.getDotDotDotToken());
          const hasComputed = elements.some(el => {
            const pn = el.getPropertyNameNode();
            return pn && Node.isComputedPropertyName(pn);
          });
          if (!hasRest || hasComputed) {
            const initializer = d.getInitializer();
            if (initializer) {
              const stmtCtx = currentTypeCtx({ eraseGenerics: true });
              const sourceType = initializer.getType();
              const sourceTy = extractTy(sourceType, undefined, stmtCtx);
              const isMap = sourceTy.kind === "map" || !!sourceType.getStringIndexType() || !!sourceType.getNumberIndexType();
              let initExpr: RawExpr = extractExpr(initializer);
              let initVar: RawExpr = initExpr;
              // Preserve the existing delete-only output when no selected value
              // is observed and evaluation cannot run a default or a key call.
              const stablePath = (e: RawExpr): boolean => e.kind === "var"
                || (e.kind === "field" && stablePath(e.obj));
              const annotations = hasRest ? initializer.getSourceFile().getFullText().match(/\/\/@[^\r\n]*/g) ?? [] : [];
              const deleteOnly = isMap && hasRest && stablePath(initExpr) && elements.every(el => {
                if (el.getDotDotDotToken()) return true;
                const inner = el.getNameNode(), prop = el.getPropertyNameNode();
                return !el.getInitializer() && Node.isIdentifier(inner)
                  && prop && Node.isComputedPropertyName(prop) && Node.isIdentifier(prop.getExpression())
                  && inner.findReferencesAsNodes().length === 0
                  && !annotations.some(a => a.includes(inner.getText()));
              });
              if (!deleteOnly && (initExpr.kind !== "var" || hasComputed)) {
                const tempName = freshName(`_destr${_destrCounter++}`);
                const initTs = _eraseGenerics(typeToString(sourceType));
                result.push({
                  kind: "let", name: tempName, mutable: false,
                  tsType: initTs, type: sourceTy, init: initExpr, line,
                });
                initVar = { kind: "var", name: tempName };
              }
              const selectedKeys: RawExpr[] = [];
              for (const el of elements) {
                const inner = el.getNameNode();
                if (!Node.isIdentifier(inner)) {
                  throw new Error(`nested binding pattern in object destructuring not yet supported: ${el.getText()}`);
                }
                const localName = inner.getText();
                const propNode = el.getPropertyNameNode();
                if (deleteOnly && propNode && Node.isComputedPropertyName(propNode)) {
                  selectedKeys.push(extractExpr(propNode.getExpression()));
                  continue;
                }
                const elT = el.getType();
                const elTs = _eraseGenerics(typeToString(elT));
                let value: RawExpr;
                if (el.getDotDotDotToken()) {
                  value = initVar;
                  for (const key of selectedKeys) {
                    if (value.kind === "call") {
                      const restName = freshName(`_destr${_destrCounter++}`);
                      result.push({ kind: "let", name: restName, mutable: false,
                        tsType: null, init: value, line });
                      value = { kind: "var", name: restName };
                    }
                    value = { kind: "call",
                      fn: { kind: "field", obj: value, field: "delete" }, args: [key], nonMutating: true };
                  }
                } else {
                  let key: RawExpr;
                  if (propNode && Node.isComputedPropertyName(propNode)) {
                    const keyExpr = propNode.getExpression();
                    if (!isMap && Node.isStringLiteral(keyExpr)) {
                      const fieldName = keyExpr.getLiteralValue();
                      key = { kind: "str", value: fieldName };
                      value = { kind: "field", obj: initVar, field: fieldName };
                    } else {
                      // Reuse the evaluated key for both the read and rest exclusion.
                      const keyName = freshName(`_destr${_destrCounter++}`);
                      result.push({ kind: "let", name: keyName, mutable: false,
                        tsType: null, init: extractExpr(keyExpr), line });
                      key = { kind: "var", name: keyName };
                      value = { kind: "index", obj: initVar, idx: key };
                    }
                  } else {
                    const fieldName = propNode && Node.isStringLiteral(propNode)
                      ? propNode.getLiteralValue() : propNode?.getText() ?? localName;
                    key = propNode && Node.isNumericLiteral(propNode) && !sourceType.getStringIndexType()
                      ? { kind: "num", value: propNode.getLiteralValue() }
                      : { kind: "str", value: fieldName };
                    value = isMap
                      ? { kind: "index", obj: initVar, idx: key }
                      : { kind: "field", obj: initVar, field: fieldName };
                  }
                  selectedKeys.push(key);
                }
                const fallback = el.getInitializer();
                if (fallback) {
                  // Read once, then use the ordinary strict-undefined conditional:
                  // unlike ??, a destructuring default must preserve null.
                  const tempName = freshName(`_destr${_destrCounter++}`);
                  result.push({ kind: "let", name: tempName, mutable: false,
                    tsType: null, init: value, line });
                  const captured: RawExpr = { kind: "var", name: tempName };
                  value = { kind: "conditional",
                    cond: { kind: "binop", op: "===", left: captured,
                      right: { kind: "var", name: "undefined" } },
                    then: extractExpr(fallback), else: captured };
                }
                result.push({
                  kind: "let",
                  name: sourceName(inner),
                  mutable: s.getDeclarationKind() === "let",
                  tsType: elTs,
                  type: extractTy(elT, undefined, stmtCtx),
                  init: value,
                  line,
                });
              }
              continue;
            }
          }
        }
        const varName = sourceName(d.getNameNode());
        const initializer = d.getInitializer();
        const isPlainHavoc = isHavoc && !havocKey;
        // Apply local `//@ type` overrides early only when the binding has an
        // initializer or explicit havoc — never synthesize a default value for
        // an uninitialized declaration (which is `undefined` until assigned).
        const localOverride = (initializer || isPlainHavoc) ? (_fnTypeOverrides.get(varName) ?? null) : null;
        const explicitOverride = havocType ?? localOverride;
        const parsedOverride = explicitOverride ? parseSpecType(explicitOverride) : undefined;
        const declType = d.getType();
        const fnOverride = !havocType ? _fnTypeOverrides.get(varName) : undefined;
        if (fnOverride) checkPrimitiveOverride(() => declType, fnOverride, parsedOverride ?? parseSpecType(fnOverride), `local '${varName}'`);
        const stmtCtx = currentTypeCtx({ eraseGenerics: true });
        const annotationNode = d.getTypeNode();
        let init: RawExpr;
        if (isPlainHavoc) {
          // Use explicit type from //@ havoc : Type, or //@ type override, or initializer/declared type
          const initType = initializer?.getType();
          const havocTy = parsedOverride ?? extractTy(initType ?? declType, undefined, stmtCtx);
          init = { kind: "havoc", tsType: explicitOverride ?? typeToString(initType ?? declType), type: havocTy };
        } else {
          _havocKey = havocKey;
          if (initializer) {
            init = extractExpr(initializer);
          } else {
            // No initializer — emit a type-appropriate default so the emitted
            // Dafny binding `var x: T := <default>;` typechecks. The empty-
            // collection cases are picked up by dafny-emit's let case, which
            // adds an explicit `: T` annotation for inference.
            const tsType = _eraseGenerics((annotationNode && annotationTypeText(annotationNode, declType))
              ?? annotationNode?.getText() ?? typeToString(declType));
            const varTy = extractTy(declType, annotationNode, stmtCtx);
            const effectiveVarTy = varTy.kind === "user"
              ? (extractBuiltinCollection(declType, stmtCtx, annotationNode) ?? varTy)
              : varTy;
            if (effectiveVarTy.kind === "optional" || effectiveVarTy.kind === "nullish") init = { kind: "var" as const, name: "undefined" };
            else if (effectiveVarTy.kind === "array") init = { kind: "arrayLiteral" as const, elems: [] };
            else if (effectiveVarTy.kind === "map") init = { kind: "emptyCollection" as const, collectionType: "Map", tsType, type: effectiveVarTy };
            else if (effectiveVarTy.kind === "set") init = { kind: "emptyCollection" as const, collectionType: "Set", tsType, type: effectiveVarTy };
            else if (effectiveVarTy.kind === "int" && !effectiveVarTy.big) init = { kind: "num" as const, value: 0 };
            else if (effectiveVarTy.kind === "bool") init = { kind: "bool" as const, value: false };
            else if (effectiveVarTy.kind === "string") init = { kind: "str" as const, value: "" };
            else init = { kind: "var" as const, name: "default" };
          }
          _havocKey = null;
        }
        // Use the source-level type annotation if present — ts-morph's
        // `d.getType()` strips `| undefined` from optional annotations.
        // Route syntactic UnionTypeNode through _tsTypeFromUnionNode so `T[] | U`
        // synthesis fires and brownfield pruning preserves the synthesized type.
        // When no annotation, fall back to ts-morph's inferred type — except
        // when the inference collapses to `any` (e.g. brownfield imports
        // where the imported declaration's shape is opaque to LS): in that
        // case leave null so resolve infers from the initializer's IR type
        // (which sees the declare-type stubs).
        // Skip TS type extraction when overridden by `//@ havoc : Type` or
        // `//@ type <local> <Override>`.
        let tsType: string | null;
        let letType: Ty | undefined;
        if (explicitOverride && parsedOverride) {
          tsType = explicitOverride;
          letType = parsedOverride;
        } else {
          const annotatedText = annotationNode
            ? annotationTypeText(annotationNode, declType)
              ?? (Node.isUnionTypeNode(annotationNode)
                ? _tsTypeFromUnionNode(annotationNode)
                : annotationNode.getText())
            : undefined;
          const inferred = annotatedText ? null : _eraseGenerics(typeToString(declType));
          tsType = annotatedText ? _eraseGenerics(annotatedText) : (inferred === "any" ? null : inferred);
          letType = annotationNode
            ? extractTy(declType, annotationNode, stmtCtx)
            : (inferred === "any" ? undefined : extractTy(declType, undefined, stmtCtx));
        }
        result.push({
          kind: "let",
          name: varName,
          mutable: s.getDeclarationKind() === "let",
          tsType,
          ...(letType ? { type: letType } : {}),
          init,
          line,
        });
      }
      return;
    }

    if (Node.isWhileStatement(s)) {
      const bodyNode = s.getStatement();
      const annots = collectLoopAnnotations(bodyNode);
      result.push({
        kind: "while",
        cond: extractExpr(s.getExpression()),
        invariants: annotExprs(annots, "invariant"),
        decreases: firstAnnotExpr(annots, "decreases"),
        doneWith: firstAnnotExpr(annots, "done_with"),
        body: extractBody(bodyNode),
        line,
      });
      return;
    }

    if (Node.isForOfStatement(s)) {
      const init = s.getInitializer();
      const names: string[] = [];
      const rawNames: string[] = [];
      if (Node.isVariableDeclarationList(init)) {
        const decl = init.getDeclarations()[0];
        const nameNode = decl?.getNameNode();
        if (nameNode && Node.isArrayBindingPattern(nameNode)) {
          for (const elem of nameNode.getElements()) {
            if (Node.isOmittedExpression(elem)) {
              names.push("_");
              rawNames.push("_");
            } else if (Node.isBindingElement(elem)) {
              names.push(sourceName(elem.getNameNode()));
              rawNames.push(elem.getNameNode().getText());
            }
          }
        } else {
          names.push(decl ? sourceName(decl.getNameNode()) : "_");
          rawNames.push(decl ? decl.getNameNode().getText() : "_");
        }
      } else {
        names.push("_");
        rawNames.push("_");
      }
      // Unwrap Object.entries(expr) / Object.values(expr) to bare map iteration
      let iterableExpr = s.getExpression();
      if (Node.isCallExpression(iterableExpr)) {
        const callee = iterableExpr.getExpression();
        if (Node.isPropertyAccessExpression(callee) &&
            callee.getExpression().getText() === "Object") {
          const method = callee.getName();
          if ((method === "entries" || method === "values") && iterableExpr.getArguments().length === 1) {
            iterableExpr = iterableExpr.getArguments()[0] as Expression;
            // Object.values with single name → prepend "_" so it looks like [_, v] destructuring
            if (method === "values" && names.length === 1) {
              names.unshift("_");
              rawNames.unshift("_");
            }
          }
        }
      }

      const iterable = extractExpr(iterableExpr);
      const idx = _lexicalNames?.forOfCounter(s, names[0], rawNames[0]);
      const bodyNode = s.getStatement();
      const annots = collectLoopAnnotations(bodyNode);
      result.push({
        kind: "forof",
        names,
        ...(idx ? { idx } : {}),
        iterable,
        invariants: annotExprs(annots, "invariant"),
        doneWith: firstAnnotExpr(annots, "done_with"),
        body: extractBody(bodyNode),
        line,
      });
      return;
    }

    // C-style for(init; cond; update) — desugar to:
    //   init;
    //   while (cond) { body; update }
    // The init's binding is forced mutable (update mutates it). The update is
    // a bare Expression in ts-morph (not wrapped in an ExpressionStatement),
    // so we route it through the same `desugarStmtExpr` helper that the
    // ExpressionStatement branch above uses — `i++` etc. end up as RawAssign
    // exactly as they would if written as their own statement.
    if (Node.isForStatement(s)) {
      const init = s.getInitializer();
      const cond = s.getCondition();
      const incrementor = s.getIncrementor();
      const bodyNode = s.getStatement();
      const annots = collectLoopAnnotations(bodyNode);

      if (!init || !Node.isVariableDeclarationList(init))
        throw new Error(`for(...) at line ${line}: only variable-declaration init supported`);
      // Binding names already account for the scope lost by hoisting.
      const hoisted: RawStmt[] = [];
      for (const decl of init.getDeclarations()) {
        const name = sourceName(decl.getNameNode());
        const typeNode = decl.getTypeNode();
        const declT = decl.getType();
        const forOverride = _fnTypeOverrides.get(name);
        if (forOverride) checkPrimitiveOverride(() => declT, forOverride, parseSpecType(forOverride), `local '${name}'`);
        const tsType = (typeNode && annotationTypeText(typeNode, declT))
          ?? typeNode?.getText() ?? typeToString(declT);
        const forTy = extractTy(declT, typeNode, currentTypeCtx({ eraseGenerics: true }));
        const initExpr = decl.getInitializer();
        if (!initExpr) throw new Error(`for(...) at line ${line}: missing initializer for ${name}`);
        hoisted.push({
          kind: "let", name, mutable: true, tsType, type: forTy,
          init: extractExpr(initExpr as Expression),
          line: decl.getStartLineNumber(),
        });
      }

      let extractedBody = extractBody(bodyNode);
      if (incrementor) {
        const incLine = incrementor.getStartLineNumber();
        const asStmt = desugarStmtExpr(incrementor, incLine);
        if (!asStmt) throw new Error(`for(...) at line ${line}: incrementor must be an assignment, compound assignment, or ++/--`);
        // The loop variable update runs at the bottom of every iteration. A
        // `continue` in the body would skip it, so emit a copy of the update
        // immediately before each same-scope `continue` (transform's
        // eliminateTopLevelContinue then turns `if (X) { update; continue }`
        // into `if (X) { update } else { rest }`). Nested `while`/`for-of`
        // loops own their continue scope and are left untouched.
        extractedBody = insertUpdateBeforeContinue(extractedBody, asStmt);
        extractedBody.push(asStmt);
      }

      let condExpr: RawExpr = cond ? extractExpr(cond) : { kind: "bool", value: true };
      let invariants = annotExprs(annots, "invariant");
      let decreases = firstAnnotExpr(annots, "decreases");
      let doneWith = firstAnnotExpr(annots, "done_with");

      result.push(...hoisted);
      result.push({
        kind: "while",
        cond: condExpr,
        invariants,
        decreases,
        doneWith,
        body: extractedBody,
        line,
      });
      return;
    }

    // for...in: for (const k in obj) → treat as forof with single key name;
    // resolve binds the index string instead when the iterable is an array.
    if (Node.isForInStatement(s)) {
      if (admitsSetOrMap(s.getExpression().getType())) {
        throw new Error(`Unsupported for...in over a Set or Map at line ${line}: '${s.getExpression().getText().slice(0, 80)}'; use for...of`);
      }
      const init = s.getInitializer();
      let name = "_";
      let rawName = "_";
      if (Node.isVariableDeclarationList(init)) {
        const decl = init.getDeclarations()[0];
        if (decl) {
          name = sourceName(decl.getNameNode());
          rawName = decl.getNameNode().getText();
          const forInOverride = _fnTypeOverrides.get(name);
          if (forInOverride) checkPrimitiveOverride(() => decl.getType(), forInOverride, parseSpecType(forInOverride), `for...in binding '${name}'`);
        }
      }
      const iterable = extractExpr(s.getExpression());
      const idx = _lexicalNames?.forOfCounter(s, name, rawName);
      const bodyNode = s.getStatement();
      const annots = collectLoopAnnotations(bodyNode);
      result.push({
        kind: "forof",
        names: [name],
        forIn: !Node.isVariableDeclarationList(init) ? "existing" : init.getDeclarationKind() === "const" ? "const" : "let",
        ...(idx ? { idx } : {}),
        iterable,
        invariants: annotExprs(annots, "invariant"),
        doneWith: firstAnnotExpr(annots, "done_with"),
        body: extractBody(bodyNode),
        line,
      });
      return;
    }

    if (Node.isIfStatement(s)) {
      const thenNode = s.getThenStatement();
      const elseNode = s.getElseStatement();
      result.push({
        kind: "if",
        cond: extractExpr(s.getExpression()),
        then: extractBody(thenNode),
        else: elseNode ? extractBody(elseNode) : [],
        line,
      });
      return;
    }

    if (Node.isSwitchStatement(s)) {
      const exprNode = s.getExpression();
      const exprAst = extractExpr(exprNode);
      const discriminant = exprAst.kind === "field" ? exprAst.field : "";
      const switchExpr = exprAst.kind === "field" ? exprAst.obj : exprAst;

      const cases: { label: string; body: RawStmt[] }[] = [];
      let defaultBody: RawStmt[] = [];
      // Two JS-`switch` faithfulness concerns Dafny `match` / Lean `if`-chains don't share:
      //  (1) Fall-through: stacked `case A: case B: body` or non-exiting clauses
      //      continue into the following clause's statements.
      //  (2) `break` is the switch exit, not a loop break. A top-level `break`
      //      terminates the clause, and a guarded `if (c) break;` inside a clause
      //      must exit only the switch, never surviving into `match` where it
      //      would escape to an enclosing `while`/`for` loop. Nested loops and
      //      nested switches own their own `break`s and are not descended into.
      const hasSwitchBreak = (stmts: RawStmt[]): boolean =>
        stmts.some(st =>
          st.kind === "break" ||
          (st.kind === "if" && (hasSwitchBreak(st.then) || hasSwitchBreak(st.else))));
      const canFallThrough = (stmts: RawStmt[]): boolean => {
        for (const st of stmts) {
          if (st.kind === "break" || st.kind === "return" || st.kind === "throw" || st.kind === "continue") {
            return false;
          }
          if (st.kind === "if" && !canFallThrough(st.then) && !canFallThrough(st.else)) {
            return false;
          }
        }
        return true;
      };
      // Single-pass switch-break lowering organized around which branches of each
      // `if` can reach the following statements (`rest`):
      //  - Neither branch reaches `rest`: omit `rest`.
      //  - Neither branch contains a switch break: keep the ordinary `if` and continue.
      //  - Exactly one branch reaches `rest`: place `rest` directly in that branch
      //    (emitted once, preserving TypeScript narrowing from `head.cond`).
      //  - Both branches can reach `rest` and an inner path can also break: guard
      //    `rest` once after the `if` with a lazily allocated switch-exit flag.
      const eliminateSwitchBreaks = (
        stmts: RawStmt[],
        cont: RawStmt[],
        exitFlag: string | null,
        ensureFlag: () => string,
      ): RawStmt[] => {
        if (stmts.length === 0) return cont;
        const [head, ...tail] = stmts;
        if (head.kind === "break") {
          return exitFlag === null
            ? []
            : [{ kind: "assign", target: exitFlag, value: { kind: "bool", value: true }, line: head.line }];
        }
        if (head.kind === "return" || head.kind === "throw" || head.kind === "continue") {
          return [head];
        }
        if (head.kind === "if") {
          const thenFalls = canFallThrough(head.then);
          const elseFalls = canFallThrough(head.else);
          if (!thenFalls && !elseFalls) {
            return [{
              ...head,
              then: eliminateSwitchBreaks(head.then, [], exitFlag, ensureFlag),
              else: eliminateSwitchBreaks(head.else, [], exitFlag, ensureFlag),
            }];
          }
          if (!hasSwitchBreak(head.then) && !hasSwitchBreak(head.else)) {
            return [head, ...eliminateSwitchBreaks(tail, cont, exitFlag, ensureFlag)];
          }
          const rest = eliminateSwitchBreaks(tail, cont, exitFlag, ensureFlag);
          if (!thenFalls || !elseFalls) {
            return [{
              ...head,
              then: eliminateSwitchBreaks(head.then, thenFalls ? rest : [], exitFlag, ensureFlag),
              else: eliminateSwitchBreaks(head.else, elseFalls ? rest : [], exitFlag, ensureFlag),
            }];
          }
          const flag = rest.length > 0 ? (exitFlag ?? ensureFlag()) : exitFlag;
          const ifStmt: RawStmt = {
            ...head,
            then: eliminateSwitchBreaks(head.then, [], flag, ensureFlag),
            else: eliminateSwitchBreaks(head.else, [], flag, ensureFlag),
          };
          if (rest.length === 0) return [ifStmt];
          return [
            ifStmt,
            {
              kind: "if",
              cond: { kind: "unop", op: "!", expr: { kind: "var", name: flag! } },
              then: rest,
              else: [],
              line: head.line,
            },
          ];
        }
        return [head, ...eliminateSwitchBreaks(tail, cont, exitFlag, ensureFlag)];
      };
      const clauseInfos = s.getClauses().map(clause => {
        const stmts = extractBody(clause);
        let label: string | null = null;
        if (Node.isCaseClause(clause)) {
          const labelExpr = extractExpr(clause.getExpression());
          if (labelExpr.kind !== "str") {
            throw new Error(`Unsupported switch case at line ${clause.getStartLineNumber()}: expected a string literal`);
          }
          label = labelExpr.value;
        }
        return { label, stmts };
      });
      const fallThroughBody = (start: number): RawStmt[] => {
        const stmts: RawStmt[] = [];
        for (let j = start; j < clauseInfos.length; j++) {
          const clauseStmts = clauseInfos[j]!.stmts;
          stmts.push(...clauseStmts);
          if (!canFallThrough(clauseStmts)) break;
        }
        let flag: string | null = null;
        const ensureFlag = (): string => {
          if (flag === null) {
            const suffix = _switchBreakCounter === 0 ? "" : String(_switchBreakCounter);
            _switchBreakCounter += 1;
            flag = freshName(`_switchBroken${suffix}`);
          }
          return flag;
        };
        const body = eliminateSwitchBreaks(stmts, [], null, ensureFlag);
        if (flag === null) return body;
        const decl: RawStmt = {
          kind: "let",
          name: flag,
          mutable: true,
          tsType: "boolean",
          init: { kind: "bool", value: false },
          line,
        };
        return [decl, ...body];
      };
      for (let i = 0; i < clauseInfos.length; i++) {
        const c = clauseInfos[i]!;
        if (c.label === null) defaultBody = fallThroughBody(i);
        else cases.push({ label: c.label, body: fallThroughBody(i) });
      }
      result.push({ kind: "switch", expr: switchExpr, discriminant, cases, defaultBody, line });
      return;
    }

    if (Node.isReturnStatement(s)) {
      const expr = s.getExpression();
      // Bare `return;` in a `T | undefined` function → emit `return None;`
      // ("undefined" is mapped to None by dafny-emit). For void-returning
      // functions this would emit the wrong shape, but lsc has no current
      // examples of explicit bare return in void functions; revisit if one
      // appears.
      // `//@ havoc <key>` on a return abstracts the matching calls or new
      // expressions inside the returned expression — there is no variable to
      // hang a whole-value havoc on, so only the key form applies here.
      const value = withHavocKey(havocDirective(s)?.key ?? null, () =>
        expr ? extractExpr(expr) : { kind: "var" as const, name: "undefined" });
      result.push({ kind: "return", value, line });
      return;
    }

    if (Node.isBreakStatement(s)) {
      result.push({ kind: "break", line });
      return;
    }

    if (Node.isContinueStatement(s)) {
      result.push({ kind: "continue", line });
      return;
    }

    if (Node.isExpressionStatement(s)) {
      const expr = unwrapParens(s.getExpression());
      // //@ havoc before `x = e` — discard the RHS, assign a nondeterministic
      // value of x's type. Only applies to plain `=` with an identifier LHS;
      // compound assigns, `arr[i] = v`, and `x++` fall through to desugaring.
      const havoc = havocDirective(s);
      const left = Node.isBinaryExpression(expr) ? unwrapParens(expr.getLeft()) : null;
      if (havoc && !havoc.key && Node.isBinaryExpression(expr)
          && expr.getOperatorToken().getText() === "="
          && left && Node.isIdentifier(left)) {
        const target = sourceName(left);
        const parsedHavoc = havoc.type ? parseSpecType(havoc.type) : undefined;
        const leftT = left.getType();
        const tsType = havoc.type ?? _eraseGenerics(typeToString(leftT));
        const havocTy = parsedHavoc ?? extractTy(leftT, undefined, currentTypeCtx({ eraseGenerics: true }));
        result.push({ kind: "assign", target, value: { kind: "havoc", tsType, type: havocTy }, line });
        return;
      }
      const asAssign = desugarStmtExpr(expr, line);
      result.push(asAssign ?? { kind: "expr", expr: extractExpr(expr), line });
      return;
    }

    if (Node.isThrowStatement(s)) {
      result.push({ kind: "throw", line });
      return;
    }

    // Block statement: { ... } — flatten into parent
    if (Node.isBlock(s)) {
      result.push(...extractBody(s));
      return;
    }

    throw new Error(`Unsupported statement at line ${line}: ${s.getText().slice(0, 80)}`);
}

// ── Function extraction ──────────────────────────────────────

function extractFunction(fn: FunctionDeclaration | MethodDeclaration, parentAnnotations?: Annotation[]): RawFunction {
  const prevInFn = _inFunctionExtraction;
  const prevNames = _lexicalNames;
  const prevTypeOverrides = _fnTypeOverrides;
  _lexicalNames = new LexicalNames(fn);
  _fnTypeOverrides = new Map();
  _inFunctionExtraction = true;
  try {
    return extractFunctionInner(fn, parentAnnotations);
  } finally {
    _inFunctionExtraction = prevInFn;
    _lexicalNames = prevNames;
    _fnTypeOverrides = prevTypeOverrides;
  }
}
/** Shared signature extraction for defining functions, same-file `//@ extern`
 *  functions, and imported ordinary functions so verification and call-site
 *  extern axioms compute identical parameter/return types and contracts. */
function extractFunctionSignature(
  fn: FunctionDeclaration | MethodDeclaration,
  opts?: {
    parentAnnotations?: Annotation[];
    expandTypeNames?: (name: string) => string[];
    callSignature?: ImportedCallSignature;
  },
) {
  const selected = opts?.callSignature;
  // Keep annotated aliases such as Count = nat even on generic overloads.
  // Only syntax containing type variables must give way to instantiated types.
  const signatureTypeNode = (node: TypeNode | undefined) =>
    selected && node && [node, ...node.getDescendants()].some(n => Node.isTypeReference(n) && n.getType().isTypeParameter())
      ? undefined : node;
  // A `<T extends B>` bound is handled one of two ways. When B is a modelable
  // type (a record/nominal), substitute T with B — a body that reads T's fields
  // (e.g. `x.id`) then typechecks against B. When B is a union/intersection we
  // can't model as one Dafny type (e.g. `string & {}` tricks), keep T as a Dafny
  // type param instead; such a T must be phantom (any field read won't typecheck).
  const baseCtx = currentTypeCtx();
  const typeParamMap = new Map<string, ErasedTypeParam>(
    selected?.call.getSourceFile() === _currentSourceFile ? _typeParamTyMap : [],
  );
  const typeParams: string[] = [];
  if (selected) {
    // A generic caller can leave type variables in an instantiated signature.
    // Bind those variables on the extern instead of emitting free type names.
    const seen = new Set<Type>();
    const collect = (type: Type, bound: ReadonlySet<Type> = new Set()): void => {
      if (bound.has(type) || seen.has(type)) return;
      seen.add(type);
      if (type.isTypeParameter()) {
        const name = type.getText();
        if (!typeParamMap.has(name) && !typeParams.includes(name)) typeParams.push(name);
      } else {
        const parts = [...type.getAliasTypeArguments(), ...type.getTypeArguments(), ...type.getUnionTypes(), ...type.getIntersectionTypes()];
        for (const t of parts) collect(t, bound);
        if (type.isObject() && parts.length === 0) {
          for (const s of type.getCallSignatures()) {
            const local = new Set([...bound, ...s.getTypeParameters()]);
            for (const p of s.getParameters()) collect(p.getTypeAtLocation(selected.call), local);
            collect(s.getReturnType(), local);
          }
          for (const p of type.getProperties()) collect(p.getTypeAtLocation(selected.call), bound);
          for (const t of [type.getStringIndexType(), type.getNumberIndexType()]) if (t) collect(t, bound);
        }
      }
    };
    for (const p of selected.signature.getParameters()) collect(p.getTypeAtLocation(selected.call));
    collect(selected.signature.getReturnType());
  }
  for (const tp of selected ? [] : fn.getTypeParameters?.() ?? []) {
    const constraint = tp.getConstraint();
    const ct = constraint?.getType();
    if (constraint && ct && !ct.isUnion() && !ct.isIntersection()) {
      const text = constraint.getText();
      typeParamMap.set(tp.getName(), { text, ty: extractTy(ct, constraint, baseCtx) });
    } else {
      typeParams.push(tp.getName());
    }
  }
  const ctx: ExtractTypeCtx = typeParamMap.size > 0 ? { ...baseCtx, typeParamMap } : baseCtx;
  const erase = (s: string) => eraseTypeText(s, typeParamMap);

  const body = fn.getBody?.();
  const annots: Annotation[] = body && !Node.isBlock(body)
    ? (opts?.parentAnnotations ?? collectFunctionAnnotations(fn))
    : collectFunctionAnnotations(fn);

  const isLocal = fn.getSourceFile() === _currentSourceFile;
  const exprOf = (a: Annotation) => isLocal ? readExpr(a) : a.expr;
  const listExprs = (kind: AnnotKind) => annots.filter(a => a.kind === kind).map(exprOf);
  const firstExpr = (kind: AnnotKind) => {
    const a = annots.find(x => x.kind === kind);
    return a ? exprOf(a) : null;
  };

  const typeAnnotations: { name: string; type: string }[] = [];
  for (const a of annots) {
    if (a.kind === "type") {
      const parts = a.expr.split(/\s+/);
      if (parts.length !== 2) continue;
      exprOf(a);
      for (const name of opts?.expandTypeNames?.(parts[0]) ?? [parts[0]]) {
        typeAnnotations.push({ name, type: parts[1] });
      }
    }
  }
  const typeOverrideMap = new Map<string, string>();
  for (const a of typeAnnotations) {
    if (!a.type.startsWith("(")) typeOverrideMap.set(a.name, a.type);
  }

  const retInfo = (() => {
    const retOverride = typeOverrideMap.get("\\result");
    if (retOverride) {
      const ty = checkPrimitiveOverride(() => {
        let orig = selected?.signature.getReturnType() ?? fn.getReturnType();
        const isAsync = (fn as { isAsync?: () => boolean }).isAsync?.() ?? false;
        if (isAsync && fn.getDescendantsOfKind(SyntaxKind.AwaitExpression).length === 0) {
          const args = orig.getTypeArguments();
          if (args.length === 1) orig = args[0]!;
        }
        return orig;
      }, retOverride, parseSpecType(retOverride), `${(fn as { getName?: () => string | undefined }).getName?.() ?? "<anonymous>"} (\\result)`);
      return { tsType: retOverride, ty };
    }
    // `async` with no `await`: the `Promise<T>` wrapper is just the calling
    // convention (the body returns T-typed values), so unwrap to T. Gated on
    // no `await` — that's the suspension point we can't model, and it only
    // type-checks inside `async`, so the gate is self-justifying. With `await`
    // present we leave `Promise<...>` (unmodellable) rather than atomize it.
    const isAsync = (fn as { isAsync?: () => boolean }).isAsync?.() ?? false;
    const noAwait = fn.getDescendantsOfKind(SyntaxKind.AwaitExpression).length === 0;
    if (isAsync && noAwait) {
      const args = (selected?.signature.getReturnType() ?? fn.getReturnType()).getTypeArguments();
      if (args.length === 1) {
        if (args[0].isAny()) return { tsType: "unknown", ty: { kind: "unknown" } as Ty };
        return {
          tsType: erase(typeToString(args[0])),
          ty: extractTy(args[0], undefined, ctx),
        };
      }
      return { tsType: "void", ty: { kind: "void" } as Ty };  // Promise<void>
    }
    const signatureDecl = selected?.declaration ?? fn;
    const node = signatureTypeNode(signatureDecl.getReturnTypeNode());
    // A boolean type predicate (`x is T`) returns `boolean` at runtime; the
    // narrowing it performs is a TS-only refinement. Assertion predicates
    // (`asserts x` / `asserts x is T`) return `void` or throw and are rejected.
    if (node && Node.isTypePredicate(node)) {
      if (node.hasAssertsModifier()) {
        throw new Error(`Assertion function '${fn.getName() ?? "<anonymous>"}' with return type '${node.getText()}' is not supported`);
      }
      return { tsType: "boolean", ty: { kind: "bool" } as Ty };
    }
    const inferred = selected?.signature.getReturnType() ?? fn.getReturnType();
    const resolved = node && annotationTypeText(node, inferred);
    let tsType: string;
    if (resolved) tsType = erase(resolved);
    else if (node && Node.isUnionTypeNode(node)) tsType = erase(_tsTypeFromUnionNode(node, ctx));
    else if (node) tsType = erase(node.getText());
    else if (inferred.isAny()) tsType = "unknown";
    else tsType = erase(typeToString(inferred));
    const ty: Ty = node
      ? extractTy(inferred, node, ctx)
      : (inferred.isAny() ? { kind: "unknown" } : extractTy(inferred, undefined, ctx));
    return { tsType, ty };
  })();

  const params = fn.getParameters().filter(p => p.getName() !== "this").flatMap((p, i) => {
    const signatureParam = selected?.declaration.getParameters().filter(p => p.getName() !== "this")[i] ?? p;
    const pType = selected?.signature.getParameters()[i].getTypeAtLocation(selected.call) ?? p.getType();
    const tn = signatureTypeNode(signatureParam.getTypeNode());
    // Flatten destructured object params into individual params
    const nameNode = p.getNameNode();
    if (Node.isObjectBindingPattern(nameNode)) {
      const type = p.getType();
      // `//@ declare-type` types are invisible to the TS checker, so
      // `type.getProperty` finds nothing for them and the bindings would
      // collapse to `unknown`. Fall back to the declared record's field types.
      const declTypeName = p.getTypeNode()?.getText();
      const declFields = declTypeName
        ? _synthArrayUnions?.find(d => d.name === declTypeName && d.kind === "record")?.fields
        : undefined;
      return nameNode.getElements().map(el => {
        const name = el.getName();
        const propName = el.getPropertyNameNode()?.getText() ?? name;
        const propType = type.getProperty(propName)?.getTypeAtLocation(p);
        const paramOverride = typeOverrideMap.get(name);
        if (paramOverride) {
          const parsed = checkPrimitiveOverride(
            () => propType ?? el.getType(),
            paramOverride,
            parseSpecType(paramOverride),
            `${(fn as { getName?: () => string | undefined }).getName?.() ?? "<anonymous>"}(${name})`,
          );
          const origTsType = propType ? typeToString(propType) : (declFields?.find(f => f.name === propName)?.tsType ?? "unknown");
          return { name, tsType: origTsType, type: parsed };
        }
        if (propType) return { name, tsType: typeToString(propType), type: extractTy(propType, undefined, ctx) };
        const declField = declFields?.find(f => f.name === propName);
        return {
          name,
          tsType: declField?.tsType ?? "unknown",
          type: declField?.type ?? { kind: "unknown" as const },
        };
      });
    }
    // Skip TS type extraction when overridden by `//@ type <param> <Override>`,
    // while preserving the original TypeScript type text in `tsType` for
    // `lsc info --typed` consumers (e.g. Map vs Record runtime distinction).
    const paramName = p.getName();
    const paramOverride = typeOverrideMap.get(paramName);
    if (paramOverride) {
      const parsedParam = checkPrimitiveOverride(() => pType, paramOverride, parseSpecType(paramOverride), `${(fn as { getName?: () => string | undefined }).getName?.() ?? "<anonymous>"}(${paramName})`);
      let origTsType = tn
        ? erase(tn.getText())
        : erase(typeToString(pType));
      if (signatureParam.hasQuestionToken()) {
        origTsType = `${origTsType} | undefined`;
      }
      return [{ name: paramName, tsType: origTsType, type: parsedParam }];
    }
    // Syntactic union nodes go through _tsTypeFromUnionNode so synth fires
    // and aliases are preserved. Non-union nodes use the syntactic text;
    // when no annotation is present, fall back to the computed type
    // (e.g., `eof = false` infers `boolean` from the default value).
    const resolved = tn && annotationTypeText(tn, pType);
    let tsType: string;
    if (resolved) {
      tsType = erase(resolved);
    } else if (tn && Node.isUnionTypeNode(tn)) {
      tsType = erase(_tsTypeFromUnionNode(tn, ctx));
    } else if (tn) {
      tsType = erase(tn.getText());
    } else {
      tsType = erase(typeToString(pType));
    }
    let paramTy = extractTy(pType, tn, ctx);
    if (signatureParam.hasQuestionToken()) {
      tsType = `${tsType} | undefined`;
      paramTy = wrapNullability(paramTy, false, true);
    }
    return [{ name: p.getName(), tsType, type: paramTy }];
  });

  return {
    typeParams,
    typeParamMap,
    typeAnnotations,
    typeOverrideMap,
    params,
    returnType: retInfo.tsType,
    returnTy: retInfo.ty,
    requires: listExprs("requires"),
    ensures: listExprs("ensures"),
    contract: listExprs("contract"),
    decreases: firstExpr("decreases"),
  };
}

function extractFunctionInner(fn: FunctionDeclaration | MethodDeclaration, parentAnnotations?: Annotation[]): RawFunction {
  const body = fn.getBody();
  if (!body) {
    throw new Error(`${(fn as any).getName?.() ?? "arrow"}: function has no body`);
  }

  const sig = extractFunctionSignature(fn, {
    parentAnnotations,
    expandTypeNames: _lexicalNames ? name => _lexicalNames!.typeNames(name) : undefined,
  });
  _typeParamTyMap = sig.typeParamMap;
  _fnTypeOverrides = sig.typeOverrideMap;

  // Expression-body arrow: wrap in implicit return
  const extractedBody: RawStmt[] = !Node.isBlock(body)
    ? [{ kind: "return", value: extractExpr(body as Expression), line: body.getStartLineNumber() }]
    : extractBody(body);

  return {
    name: (fn as any).getName?.() ?? "<anonymous>",
    exported: false,  // set in extractModule against the source file's export surface
    typeParams: sig.typeParams,
    // Original TS parameter grouping, before the flatten below loses it. `defaults` carries
    // each bound name's default initializer text (omitted when none) for TS-targeting consumers.
    tsParams: fn.getParameters().map(p => {
      const nameNode = p.getNameNode();
      if (Node.isObjectBindingPattern(nameNode)) {
        const els = nameNode.getElements();
        const defaults: Record<string, string> = {};
        for (const el of els) { const init = el.getInitializer(); if (init) defaults[el.getName()] = init.getText(); }
        const binds = els.map(el => el.getName());
        return Object.keys(defaults).length ? { kind: "object" as const, binds, defaults } : { kind: "object" as const, binds };
      }
      if (p.isRestParameter()) return { kind: "rest" as const, binds: [p.getName()] };
      const init = p.getInitializer();
      return init
        ? { kind: "simple" as const, binds: [p.getName()], defaults: { [p.getName()]: init.getText() } }
        : { kind: "simple" as const, binds: [p.getName()] };
    }),
    params: sig.params,
    returnType: sig.returnType,
    returnTy: sig.returnTy,
    requires: sig.requires,
    ensures: sig.ensures,
    contract: sig.contract,
    decreases: sig.decreases,
    pure: hasPureAnnotation(fn, body && Node.isBlock(body) ? body : undefined),
    autohavoc: false,  // set in extractModule (file-level directive or per-function)
    typeAnnotations: sig.typeAnnotations,
    body: extractedBody,
    line: fn.getStartLineNumber(),
  };
}

// ── Module extraction ────────────────────────────────────────

export function extractModule(sourceFile: SourceFile, options: LscOptions = DEFAULT_OPTIONS,
  validateDependency: (source: SourceFile) => void = () => {}): RawModule {
  try {
    return extractModuleImpl(sourceFile, options, validateDependency);
  } finally {
    _synthArrayUnions = null;
    _trackCollisions = false;
    _checkSynthCollisions = false;
    _inFunctionExtraction = false;
    _fnTypeOverrides = new Map();
    _deferredOverrideChecks = [];
    _collapsedUnionMap = new Map();
    _symbolOwners = new Map();
    _localTypeSymbols = new Map();
    _importAliasMap = new Map();
    _currentSourceFile = null;
  }
}

function extractModuleImpl(sourceFile: SourceFile, options: LscOptions,
  validateDependency: (source: SourceFile) => void): RawModule {
  _extractOptions = options;
  _validateDependency = validateDependency;
  // Per-module state: a previous module in the same process (batch mode,
  // tests) must not leak a havoc key, temp-name counter, or function-local maps.
  _havocKey = null;
  _destrCounter = 0;
  _switchBreakCounter = 0;
  _lexicalNames = null;
  _typeParamTyMap = new Map();
  _deferredOverrideChecks = [];
  // Seed the fresh-name check (names.ts) before anything mints: every
  // Identifier token in the module, a deliberate over-approximation.
  setUserNames(new Set(sourceFile.getDescendantsOfKind(SyntaxKind.Identifier).map(i => i.getText())));
  const typeDecls: TypeDeclInfo[] = [];
  // Cross-file calls are auto-externed: ts-morph resolves the call's symbol;
  // if it's defined in a different source file we treat the symbol as opaque
  // and emit a body-less `function {:axiom}` in Dafny. Populated by
  // `extractExpr` during call extraction (only symbols *actually used* end up
  // here), deduped by qualified name.
  _externs.clear();
  _externOrigins.clear();
  _overloadNames.clear();
  _overloadDiagnostics.clear();
  _externSigTypes.length = 0;
  _externTypeNodes.length = 0;
  _importedArrays.clear();
  _readLines.clear();
  _skippedSpans.length = 0;

  // Match a `//@ <kw>` directive only as the first non-whitespace on a line,
  // so prose mentioning an annotation does not activate it.
  function hasLineDirective(text: string, kw: string): boolean {
    return new RegExp(String.raw`^[ \t]*//@ ${kw}\b`, "m").test(text);
  }

  // Declaration-level directives must be attached as leading comments. Do
  // not scan a function's whole body: a statement-level `//@ skip` inside it
  // must not omit the enclosing function.
  function hasLeadingDirective(node: Node, kw: string): boolean {
    return node.getLeadingCommentRanges().some(r => hasLineDirective(r.getText(), kw));
  }

  // Activate the synthesized-array-union accumulator. typeToString registers
  // a discriminated-union TypeDeclInfo for any `T[] | U` shape it encounters,
  // pushing into `typeDecls` so resolve sees the synth as a regular user type.
  // Set before declare-type parsing so declare-type field types can also synth.
  _synthArrayUnions = typeDecls;

  // `//@ declare-type Name { f1: T1, ... }` — record form.
  // `//@ declare-type Name = TsType`         — alias form (e.g. `Ruleset = Rule[]`).
  function parseDeclareType(body: string) {
    const recordMatch = body.match(/^(\w+)\s*(?:<([^>]+)>)?\s*\{(.+)\}$/);
    if (recordMatch) {
      const name = recordMatch[1];
      // `<T extends B>` → bare `T`: a Dafny type param, like the def path.
      const typeParams = recordMatch[2]?.split(",").map(s => s.trim().split(/\s+extends\s+/)[0].trim()).filter(Boolean);
      // Split on `,` OR `;` — TS object types allow both.
      const fields = recordMatch[3].split(/[,;]/).map(f => f.trim()).filter(Boolean).map(f => {
        const colonIdx = f.indexOf(":");
        const fname = (colonIdx === -1 ? f : f.slice(0, colonIdx)).trim();
        const ftype = (colonIdx === -1 ? "" : f.slice(colonIdx + 1)).trim();
        const synth = _synthFromTsTypeString(ftype);
        return { name: fname, tsType: synth ?? ftype, type: synth ? ({ kind: "user", name: synth } as const) : parseSpecType(ftype) };
      });
      typeDecls.push({ name, kind: "record", fields, ...(typeParams?.length ? { typeParams } : {}) });
      return;
    }
    const aliasMatch = body.match(/^(\w+)\s*=\s*(.+)$/);
    if (aliasMatch) {
      const rhs = aliasMatch[2].trim();
      // A string-literal union (`= "a" | "b" | …`) becomes an enum datatype —
      // the same shape a real string-union alias resolves to. Dafny has no
      // string-literal type, so a plain alias (`type X = "a" | "b"`) would be
      // invalid. Other RHS forms (`Rule[]`, `number`, `A | B`) fall through.
      const parts = rhs.split("|").map(s => s.trim());
      const lits = parts.map(p => p.match(/^["'](.+)["']$/));
      if (parts.length >= 2 && lits.every(m => m !== null)) {
        typeDecls.push({ name: aliasMatch[1], kind: "string-union", values: lits.map(m => m![1]) });
      } else {
        typeDecls.push({ name: aliasMatch[1], kind: "alias", aliasOf: rhs, aliasOfTy: parseSpecType(rhs) });
      }
    }
  }

  const declaredTypeBodies: string[] = [];
  for (const range of sourceFile.getLeadingCommentRanges()) {
    const text = range.getText().trim();
    if (text.startsWith("//@ declare-type ")) declaredTypeBodies.push(text.slice("//@ declare-type ".length));
  }
  for (const stmt of sourceFile.getStatements()) {
    for (const range of stmt.getLeadingCommentRanges()) {
      const text = range.getText().trim();
      if (text.startsWith("//@ declare-type ")) declaredTypeBodies.push(text.slice("//@ declare-type ".length));
    }
  }
  // Reserve all declared names before parsing fields, which can synthesize unions.
  for (const body of declaredTypeBodies) {
    const name = body.match(/^\w+/)?.[0];
    if (name) reserveName(name);
  }
  for (const body of declaredTypeBodies) parseDeclareType(body);
  _currentSourceFile = sourceFile;

  // Pre-scan for collapsed single-variant unions so typeToString can recover alias names.
  // TypeScript collapses `type X = | { kind: 'A'; ... }` to a plain object type, losing
  // the alias. We record a fingerprint (sorted property names) → alias name mapping.
  _collapsedUnionMap = new Map();
  for (const stmt of sourceFile.getStatements()) {
    if (Node.isTypeAliasDeclaration(stmt)) {
      const type = stmt.getType();
      if (!type.isUnion() && type.isObject() && !type.isIntersection()) {
        const srcText = stmt.getTypeNode()?.getText() ?? "";
        if (srcText.includes("|") && findDiscriminant([type])) {
          const props = type.getProperties().map(p => p.getName()).sort().join(",");
          _collapsedUnionMap.set(props, stmt.getName());
        }
      }
    }
  }

  // Extract type declarations in source order to respect dependencies
  // Skip types already declared via //@ declare-type
  const declaredNames = new Set(typeDecls.map(d => d.name));

  // Map imported type symbols to their local import alias so checker-resolved
  // signatures (extern calls, cross-file records/aliases) preserve local names
  // like `import { type Entity as Renamed }` and default imports.
  _importAliasMap = new Map();
  _symbolOwners = new Map();
  _localTypeSymbols = new Map();
  _trackCollisions = false;
  const localBindingByName = new Map<string, MorphSymbol>();
  const importCandidates = new Map<ts.Symbol, Set<string>>();
  function recordImportBinding(localName: string, localSym: MorphSymbol | undefined) {
    if (!localSym) return;
    const canonical = unwrapAliasSymbol(localSym);
    if (canonical && !isDefaultLibSymbol(canonical)) {
      localBindingByName.set(localName, canonical);
    }
    const seen = new Set<ts.Symbol>([localSym.compilerSymbol]);
    let cur = localSym.getAliasedSymbol();
    while (cur && !seen.has(cur.compilerSymbol)) {
      seen.add(cur.compilerSymbol);
      if (!isDefaultLibSymbol(cur)) {
        let names = importCandidates.get(cur.compilerSymbol);
        if (!names) {
          names = new Set<string>();
          importCandidates.set(cur.compilerSymbol, names);
        }
        names.add(localName);
      }
      cur = cur.getAliasedSymbol();
    }
  }
  for (const imp of sourceFile.getImportDeclarations()) {
    const def = imp.getDefaultImport();
    if (def) recordImportBinding(def.getText(), def.getSymbol());
    for (const binding of imp.getNamedImports()) {
      const local = binding.getAliasNode() ?? binding.getNameNode();
      recordImportBinding(local.getText(), local.getSymbol());
    }
  }
  for (const [sym, names] of importCandidates) {
    const declared = [...names].filter(n => declaredNames.has(n));
    if (declared.length === 1) {
      _importAliasMap.set(sym, declared[0]);
    } else if (names.size === 1) {
      _importAliasMap.set(sym, [...names][0]);
    }
  }
  for (const stmt of sourceFile.getStatements()) {
    if (Node.isTypeAliasDeclaration(stmt) || Node.isInterfaceDeclaration(stmt)
        || Node.isEnumDeclaration(stmt) || Node.isClassDeclaration(stmt)) {
      const name = stmt.getName();
      const rawSym = name ? stmt.getSymbol() : undefined;
      if (name && rawSym) _localTypeSymbols.set(name, rawSym);
      const sym = rawSym ? unwrapAliasSymbol(rawSym) : undefined;
      if (name && sym) localBindingByName.set(name, sym);
    }
  }
  // Pre-bind `//@ declare-type Name` when `Name` shadows a local or imported
  // TS binding so an unrelated external type sharing `Name` is rejected as a
  // collision instead of silently inheriting the declare-type surface.
  for (const declName of declaredNames) {
    const boundSym = localBindingByName.get(declName);
    if (boundSym && isTrackableTypeSymbol(boundSym)) {
      _symbolOwners.set(declName, boundSym);
    }
  }

  // Defer extraction failures for top-level type/interface/const declarations
  // until selective `//@ verify` reachability is known, so unreachable
  // unsupported declarations do not block unrelated verified functions.
  const localTypeDeclSymbols = new Map<TypeDeclInfo, MorphSymbol>();
  const deferredTypeErrorsByName = new Map<string, { error: unknown; symbol?: MorphSymbol }>();
  const deferredTypeErrorsBySymbol = new Map<ts.Symbol, unknown>();
  for (const stmt of sourceFile.getStatements()) {
    if (Node.isTypeAliasDeclaration(stmt) && !declaredNames.has(stmt.getName())) {
      const stmtSym = unwrapAliasSymbol(stmt.getSymbol());
      const extra: TypeDeclInfo[] = [];
      try {
        const info = extractTypeDecl(stmt, extra);
        typeDecls.push(...extra);
        if (info) {
          if (stmtSym) localTypeDeclSymbols.set(info, stmtSym);
          typeDecls.push(info);
        }
      } catch (error) {
        deferredTypeErrorsByName.set(stmt.getName(), { error, symbol: stmtSym });
        if (stmtSym) deferredTypeErrorsBySymbol.set(stmtSym.compilerSymbol, error);
      }
    } else if (Node.isInterfaceDeclaration(stmt) && !declaredNames.has(stmt.getName())) {
      const stmtSym = unwrapAliasSymbol(stmt.getSymbol());
      const extra: TypeDeclInfo[] = [];
      try {
        const info = extractInterface(stmt, extra);
        // Synthetic types from inline objects must precede the parent type
        typeDecls.push(...extra);
        if (info) {
          if (stmtSym) localTypeDeclSymbols.set(info, stmtSym);
          typeDecls.push(info);
        }
      } catch (error) {
        deferredTypeErrorsByName.set(stmt.getName(), { error, symbol: stmtSym });
        if (stmtSym) deferredTypeErrorsBySymbol.set(stmtSym.compilerSymbol, error);
      }
    } else if (Node.isEnumDeclaration(stmt)
        && !declaredNames.has(stmt.getName()) && !hasLeadingDirective(stmt, "skip")) {
      const stmtSym = unwrapAliasSymbol(stmt.getSymbol());
      const info = tryExtractConstEnum(stmt);
      if (info && !typeDecls.some(d => d.name === info.name)) {
        if (stmtSym) localTypeDeclSymbols.set(info, stmtSym);
        typeDecls.push(info);
      }
    }
  }

  // Specifications lack TS expression nodes. Retain enum values under each
  // local import binding, including renamed exports and barrel re-exports.
  for (const imp of sourceFile.getImportDeclarations()) {
    for (const binding of imp.getNamedImports()) {
      const local = binding.getAliasNode() ?? binding.getNameNode();
      if (declaredNames.has(local.getText())) continue;
      const symbol = local.getSymbol();
      const target = unwrapAliasSymbol(symbol) ?? symbol;
      for (const decl of target?.getDeclarations() ?? []) {
        if (Node.isEnumDeclaration(decl)) {
          const info = tryExtractConstEnum(decl, local.getText());
          if (info && !typeDecls.some(d => d.name === info.name)) {
            if (target) localTypeDeclSymbols.set(info, target);
            typeDecls.push(info);
          }
        } else if (Node.isTypeAliasDeclaration(decl)
            && (constEnumInfo(decl.getType()) || isNumberType(decl.getType()))) {
          const info = extractTypeDecl(decl);
          if (info) {
            const renamed = { ...info, name: local.getText() };
            if (target) localTypeDeclSymbols.set(renamed, target);
            typeDecls.push(renamed);
          }
        }
      }
    }
  }

  // Extract module-level const declarations. Top-level `const` declarations
  // without `//@ skip` are selected declarations under strict emission (#193),
  // so extraction failure is fatal even in selective `//@ verify` mode.
  const constants: RawConst[] = [];
  const constDeclTypes = new Map<RawConst, Type>();
  for (const stmt of sourceFile.getStatements()) {
    if (Node.isVariableStatement(stmt)) {
      if (hasLeadingDirective(stmt, "skip")) { skipSpan(stmt); continue; }
      for (const decl of stmt.getDeclarationList().getDeclarations()) {
        if (stmt.getDeclarationList().getFlags() & 2 /* const */) {
          const init = decl.getInitializer();
          if (!init || Node.isArrowFunction(init)) continue;
          try {
            // Skip huge string constants — they crash the verifier and have no verification value
            const initType = decl.getType();
            const isHugeString = (initType.isString() || initType.isStringLiteral()) && (init as Expression).getText().length > 200;
            if (isHugeString) continue;
            // Skip anonymous-object consts (e.g., `const Util = { dotMatch(s, p) { ... } }`).
            // ts-morph names these `__type` / `__object`; Dafny has no model for
            // object-namespace-with-methods. The methods themselves should be
            // extracted via the function path if marked `//@ verify`.
            const declTsType = typeToString(initType);
            const isAnonObject = declTsType.startsWith("__");
            if (isAnonObject) continue;
            // Callbacks in the initializer get the same no-shadowing names
            // as those in a function body.
            _lexicalNames = new LexicalNames(init);
            const rawConst: RawConst = {
              name: decl.getName(),
              tsType: declTsType,
              type: extractTy(initType, undefined, currentTypeCtx()),
              value: extractExpr(init as Expression),
            };
            constants.push(rawConst);
            constDeclTypes.set(rawConst, initType);
          } catch (e) {
            const reason = e instanceof Error ? e.message : String(e);
            throw new Error(
              `Failed to extract const '${decl.getName()}' at ${sourceFile.getBaseName()}:${decl.getStartLineNumber()}: ${reason}`,
            );
          } finally {
            _lexicalNames = null;
          }
        }
      }
    }
  }

  // Collect all function-like declarations: function declarations + const arrow functions
  const allFns: { name: string; node: FunctionDeclaration; parentStmt?: Node }[] = [];
  for (const fn of sourceFile.getFunctions()) {
    allFns.push({ name: fn.getName() ?? "<anonymous>", node: fn });
  }
  // const f = (...) => expr  OR  const f = (...) => { ... }
  for (const stmt of sourceFile.getStatements()) {
    if (Node.isVariableStatement(stmt)) {
      for (const decl of stmt.getDeclarationList().getDeclarations()) {
        const init = decl.getInitializer();
        if (init && Node.isArrowFunction(init)) {
          allFns.push({ name: decl.getName(), node: init as unknown as FunctionDeclaration, parentStmt: stmt });
        }
      }
    }
  }
  // Top-level inline closures: a handler passed directly to a module-level call,
  // e.g. `app.get("/x", (req, res) => { //@ verify ... })`. "Move" each such
  // closure to the top level by extracting it as a synthetic named function.
  // Only top-level call arguments are considered (not nested lambdas), and only
  // closures carrying a //@ verify (so ordinary callbacks aren't pulled in). The
  // name is derived from the call's method and route literal (e.g. get_x).
  const usedNames = new Set(allFns.map(f => f.name));
  const sanitizeIdent = (s: string) => s.replace(/[^A-Za-z0-9]+/g, "_").replace(/^_+|_+$/g, "") || "handler";
  for (const stmt of sourceFile.getStatements()) {
    if (!Node.isExpressionStatement(stmt)) continue;
    const call = stmt.getExpression();
    if (!Node.isCallExpression(call)) continue;
    const callee = call.getExpression();
    const method = Node.isPropertyAccessExpression(callee) ? callee.getName()
      : Node.isIdentifier(callee) ? callee.getText() : "handler";
    const routeArg = call.getArguments().find(a => Node.isStringLiteral(a));
    const route = routeArg && Node.isStringLiteral(routeArg) ? routeArg.getLiteralValue() : "";
    for (const arg of call.getArguments()) {
      if (!Node.isArrowFunction(arg)) continue;
      if (!hasLineDirective(arg.getFullText(), "verify")) continue;
      const base = sanitizeIdent(route ? `${method}_${route}` : method);
      let name = base, n = 2;
      while (usedNames.has(name)) name = `${base}_${n++}`;
      usedNames.add(name);
      allFns.push({ name, node: arg as unknown as FunctionDeclaration, parentStmt: stmt });
    }
  }

  // `//@ extern` on a same-file declaration: register the function as an
  // opaque axiom (signature + any //@ requires/ensures), skip its body. Use
  // when the function is outside LS's verification model — e.g., wraps a
  // regex — but its callers should still be verifiable against an
  // uninterpreted predicate. Parallel to auto-extern for cross-file calls,
  // and emitted the same way (`function {:axiom} foo(...)` in Dafny).
  function hasSkip(f: { node: FunctionDeclaration; parentStmt?: Node }) {
    return hasLeadingDirective(f.parentStmt ?? f.node, "skip")
      || (!!f.parentStmt && hasLeadingDirective(f.node, "skip"));
  }
  function hasExtern(f: { node: FunctionDeclaration; parentStmt?: Node }) {
    if (hasLineDirective(f.node.getFullText(), "extern")) return true;
    if (f.parentStmt) {
      for (const r of f.parentStmt.getLeadingCommentRanges()) {
        if (hasLineDirective(r.getText(), "extern")) return true;
      }
    }
    return false;
  }
  // `//@ extern NS.method` registers the extern under a *dotted* qualified name,
  // so a real `NS.method(args)` call dispatches to it (resolve.ts) with no
  // wrapper — e.g. `//@ extern fs.readFileSync` lets you call `fs.readFileSync`
  // directly while still discharging its `//@ requires`. The function declaration
  // just carries the signature/contract; its own name is unused.
  function externName(f: { node: FunctionDeclaration; parentStmt?: Node }): string | null {
    const re = /^[ \t]*\/\/@ extern[ \t]+(\S+)/m;
    const m = f.node.getFullText().match(re);
    if (m) return m[1];
    if (f.parentStmt) {
      for (const r of f.parentStmt.getLeadingCommentRanges()) {
        const m2 = r.getText().match(re);
        if (m2) return m2[1];
      }
    }
    return null;
  }
  // Begin collision tracking for the module's active verified surface
  // (`//@ extern` signatures, selected functions/classes, and resolved types).
  _trackCollisions = true;
  for (const f of allFns) {
    if (hasSkip(f) || !hasExtern(f)) continue;
    const qualified = externName(f) ?? f.name;
    const pureEnsures = extractPureEnsuresOverride(f.node, qualified, f.parentStmt);
    const flat = qualified.replace(/\./g, "_");
    if (_externs.has(qualified)) continue;
    if (Node.isFunctionDeclaration(f.node as Node)) {
      const fnSig = extractFunctionSignature(f.node);
      for (const p of f.node.getParameters()) {
        if (p.getName() === "this" || fnSig.typeOverrideMap.has(p.getName())) continue;
        const tn = p.getTypeNode();
        if (tn) _externTypeNodes.push(tn);
      }
      const rtn = f.node.getReturnTypeNode();
      if (rtn && !fnSig.typeOverrideMap.has("\\result")) _externTypeNodes.push(rtn);
      _externs.set(qualified, {
        qualified, flat, typeParams: fnSig.typeParams, params: fnSig.params,
        returnType: fnSig.returnType, returnTy: fnSig.returnTy,
        requires: fnSig.requires, ensures: fnSig.ensures,
        impure: externIsImpure(f.node, qualified, f.parentStmt),
        ...(pureEnsures !== undefined ? { pureEnsures } : {}),
      });
      _externOrigins.set(qualified, {
        sourceDecl: f.node,
        canonSym: unwrapAliasSymbol(f.node.getSymbol())?.compilerSymbol,
        explicit: true,
      });
      continue;
    }
    const sig = f.node.getType().getCallSignatures()[0];
    if (!sig) continue;
    // Bare names, dropping `extends B` — same as the def path.
    const typeParams = sig.getTypeParameters().map(tp => tp.getText().split(/\s+extends\s+/)[0].trim());
    // Normalize via typeToString (not raw getText): resolves declare-type
    // shadows and yields bare names, so a param typed by an unreachable import
    // becomes `AgentMessage`, not `import("/abs/path").AgentMessage`.
    const externCtx = currentTypeCtx();
    const params = sig.getParameters().map(p => {
      const pt = p.getTypeAtLocation(f.node);
      return {
        name: p.getName(),
        tsType: typeToString(pt),
        type: extractTy(pt, undefined, externCtx),
      };
    });
    const retT = sig.getReturnType();
    const returnType = typeToString(retT);
    const returnTy = extractTy(retT, undefined, externCtx);
    const annots = collectFunctionAnnotations(f.node);
    const requires = annots.filter(a => a.kind === "requires").map(a => a.expr);
    const ensures = annots.filter(a => a.kind === "ensures").map(a => a.expr);
    _externs.set(qualified, {
      qualified, flat, typeParams, params, returnType, returnTy, requires, ensures,
      impure: externIsImpure(f.node, qualified, f.parentStmt),
      ...(pureEnsures !== undefined ? { pureEnsures } : {}),
    });
    _externOrigins.set(qualified, {
      sourceDecl: f.node,
      canonSym: unwrapAliasSymbol(f.node.getSymbol())?.compilerSymbol,
      explicit: true,
    });
  }

  // If any function has //@ verify, only extract those (brownfield mode).
  // For expression-body arrows, //@ verify may be on the parent variable statement.
  function hasVerify(f: { node: FunctionDeclaration; parentStmt?: Node }) {
    if (hasLineDirective(f.node.getFullText(), "verify")) return true;
    if (f.parentStmt) {
      for (const r of f.parentStmt.getLeadingCommentRanges()) {
        if (hasLineDirective(r.getText(), "verify")) return true;
      }
    }
    return false;
  }
  const nonExternFns = allFns.filter(f => !hasSkip(f) && !hasExtern(f));
  const hasVerifiedClassMethod = sourceFile.getClasses().some(cls =>
    !hasLeadingDirective(cls, "skip") && cls.getMethods().some(method =>
      !hasLeadingDirective(method, "skip") && hasLineDirective(method.getFullText(), "verify"),
    ),
  );
  const hasVerifyDirective = nonExternFns.some(hasVerify) || hasVerifiedClassMethod;
  const fnsToExtract = hasVerifyDirective ? nonExternFns.filter(hasVerify) : nonExternFns;
  // A statement holding a selected function keeps its comments checked.
  for (const f of allFns) {
    if (fnsToExtract.includes(f)) continue;
    const wholeStmt = f.parentStmt && !fnsToExtract.some(s => s.parentStmt === f.parentStmt);
    skipSpan(wholeStmt ? f.parentStmt! : f.node);
  }

  // `//@ autohavoc` — enable the auto-havoc abstraction (see autohavoc.ts).
  // File-level: a directive at column 0 (top of file) enables it for every
  // function. Per-function: the annotation attached to a function (or its
  // parent variable statement), mirroring `//@ verify`.
  const fileAutohavoc = /^\/\/@ autohavoc\b/m.test(sourceFile.getFullText());
  function hasAutohavoc(f: { node: FunctionDeclaration; parentStmt?: Node }) {
    if (fileAutohavoc) return true;
    if (hasLineDirective(f.node.getFullText(), "autohavoc")) return true;
    if (f.parentStmt) {
      for (const r of f.parentStmt.getLeadingCommentRanges()) {
        if (hasLineDirective(r.getText(), "autohavoc")) return true;
      }
    }
    return false;
  }

  // The module's export surface, by name — covers inline `export function`,
  // `export { a, b }`, re-exports, and `export const`. Consumers (e.g. the guard
  // plugin) use this to wrap only the boundary, not internal helpers.
  const exportedNames = new Set<string>(sourceFile.getExportedDeclarations().keys());
  const functions = fnsToExtract.map(f => {
    // For expression-body arrows, annotations come from the parent variable statement
    const parentAnnots = f.parentStmt ? parseAnnotations(f.parentStmt) : undefined;
    const raw = extractFunction(f.node, parentAnnots);
    raw.name = f.name;  // use the const name, not "<anonymous>"
    raw.exported = exportedNames.has(f.name);
    raw.autohavoc = hasAutohavoc(f);
    const pureEnsures = extractPureEnsuresOverride(f.node, f.name, f.parentStmt);
    if (pureEnsures !== undefined) raw.pureEnsures = pureEnsures;
    return raw;
  });

  // Class methods participate in the same dependency passes as functions.
  // Keep their source nodes alongside the raw methods for imported-type lookup.
  const selected: { node: FunctionDeclaration | MethodDeclaration; fn: RawFunction; owner: string }[] =
    fnsToExtract.map((f, i) => ({ node: f.node, fn: functions[i], owner: "" }));
  const classes: RawClass[] = [];
  const classFields: PropertyDeclaration[] = [];
  for (const cls of sourceFile.getClasses()) {
    if (hasLeadingDirective(cls, "skip")) { skipSpan(cls); continue; }
    const methodNodes = cls.getMethods().filter(method =>
      !hasLeadingDirective(method, "skip") && hasLineDirective(method.getFullText(), "verify"));
    if (methodNodes.length === 0) { skipSpan(cls); continue; }
    for (const method of cls.getMethods()) if (!methodNodes.includes(method)) skipSpan(method);
    const name = cls.getName() ?? "Anonymous";
    const methods = methodNodes.map(node => {
      const fn = extractFunction(node);
      const pureEnsures = extractPureEnsuresOverride(node, `${name}.${fn.name}`);
      if (pureEnsures !== undefined) fn.pureEnsures = pureEnsures;
      selected.push({ node, fn, owner: name });
      return fn;
    });
    const fields = cls.getProperties().map(prop => {
      classFields.push(prop);
      const override = fieldTypeOverride(prop);
      if (override) {
        return { name: prop.getName(), tsType: override, type: checkPrimitiveOverride(() => prop.getType(), override, parseSpecType(override), `${name}.${prop.getName()}`) };
      }
      const pt = prop.getType();
      return {
        name: prop.getName(),
        tsType: typeToString(pt),
        type: extractTy(pt, undefined, currentTypeCtx()),
      };
    });
    const clsSym = unwrapAliasSymbol(cls.getSymbol());
    if (clsSym) claimSymbolName(name, clsSym);
    classes.push({ name, fields, methods });
  }

  // Resolve type references in function signatures via ts-morph's type
  // checker — walk the TypeNode tree, resolve each TypeReferenceNode to its
  // declaration through symbol resolution, recurse. This is the principled
  // replacement for an earlier regex-based walker that extracted identifier
  // names from tsType strings and searched the whole project by name — that
  // approach had ambiguous resolution (name collisions in generated files
  // could shadow what the user actually imported).
  const knownTypeNames = new Set(typeDecls.map(d => d.name));
  function resolveTypeNodeRefs(tn: Node | undefined, followAliases = false) {
    if (!tn) return;
    if (Node.isTypeReference(tn)) {
      const sym = resolveTypeRefSymbol(tn, currentTypeCtx());
      const target = unwrapAliasSymbol(sym);
      const isDefaultLib = !!target && isDefaultLibSymbol(target);
      if (sym && !isDefaultLib) {
        resolveImportAliasName(sym);
        // Only inspect direct declarations here (not unwrapped ImportSpecifiers):
        // imported types are extracted in Phase 4 `resolveType` so their emission
        // order follows signature/record-field traversal and respects
        // `//@ declare-type` shadowing. For post-Phase-4 extern type nodes
        // (`followAliases`), unwrap aliases to pick up erased primitive aliases.
        for (const d of (followAliases ? (target ?? sym) : sym).getDeclarations()) {
          // Skip ambient/built-in declarations: `.d.ts` files (lib.dom.d.ts,
          // node_modules typings) describe runtime/host types, not user code
          // — backends map these directly (`Map<K,V>` → `map<K,V>`) without
          // needing the interface dump.
          if (d.getSourceFile().getFilePath().endsWith(".d.ts")) continue;
          let added: TypeDeclInfo | null = null;
          if (Node.isTypeAliasDeclaration(d)) {
            const resolvedName = resolveImportAliasName(target ?? sym);
            if (!knownTypeNames.has(resolvedName) && !declaredNames.has(resolvedName)) {
              const extra: TypeDeclInfo[] = [];
              added = extractTypeDecl(d, extra);
              typeDecls.push(...extra);
              if (added) {
                const emitted = added.name === resolvedName ? added : { ...added, name: resolvedName };
                if (target) localTypeDeclSymbols.set(emitted, target);
                typeDecls.push(emitted);
                knownTypeNames.add(resolvedName);
              }
            }
          } else if (Node.isInterfaceDeclaration(d)) {
            const resolvedName = resolveImportAliasName(target ?? sym);
            if (!knownTypeNames.has(resolvedName) && !declaredNames.has(resolvedName)) {
              const extra: TypeDeclInfo[] = [];
              added = extractInterface(d, extra);
              typeDecls.push(...extra);
              if (added) {
                const emitted = added.name === resolvedName ? added : { ...added, name: resolvedName };
                if (target) localTypeDeclSymbols.set(emitted, target);
                typeDecls.push(emitted);
                knownTypeNames.add(resolvedName);
              }
            }
          }
          // Recurse into the newly-added declaration's TypeNodes — preferring
          // the actual AST over re-parsing tsType strings.
          if (added) {
            if (Node.isTypeAliasDeclaration(d)) resolveTypeNodeRefs(d.getTypeNode(), followAliases);
            else if (Node.isInterfaceDeclaration(d)) {
              for (const m of d.getProperties()) resolveTypeNodeRefs(m.getTypeNode(), followAliases);
            }
          }
        }
      }
      // Walk type arguments for user generics and default-lib collections,
      // but not default-lib utility aliases like `Omit<FilePathOptions, ...>`
      // whose inner type is intentionally excluded from the verified surface.
      const defaultLibCollections = new Set(["Array", "ReadonlyArray", "Set", "ReadonlySet", "Map", "ReadonlyMap", "Record"]);
      if (!isDefaultLib || (target && defaultLibCollections.has(target.getName()))) {
        for (const a of tn.getTypeArguments()) resolveTypeNodeRefs(a, followAliases);
      }
      return;
    }
    if (Node.isUnionTypeNode(tn) || Node.isIntersectionTypeNode(tn)) {
      for (const arm of tn.getTypeNodes()) resolveTypeNodeRefs(arm, followAliases);
      return;
    }
    if (Node.isArrayTypeNode(tn)) { resolveTypeNodeRefs(tn.getElementTypeNode(), followAliases); return; }
    if (Node.isTupleTypeNode(tn)) { for (const el of tn.getElements()) resolveTypeNodeRefs(el, followAliases); return; }
    if (Node.isParenthesizedTypeNode(tn)) { resolveTypeNodeRefs(tn.getTypeNode(), followAliases); return; }
    if (Node.isFunctionTypeNode(tn)) {
      for (const p of tn.getParameters()) resolveTypeNodeRefs(p.getTypeNode(), followAliases);
      resolveTypeNodeRefs(tn.getReturnTypeNode(), followAliases);
      return;
    }
    if (Node.isTypeLiteral(tn)) {
      for (const m of tn.getProperties()) resolveTypeNodeRefs(m.getTypeNode(), followAliases);
      return;
    }
  }
  const effectiveTypeOverrides = (fn: RawFunction): Map<string, string> => {
    const map = new Map<string, string>();
    for (const a of fn.typeAnnotations) {
      if (!a.type.startsWith("(")) map.set(a.name, a.type);
    }
    return map;
  };
  for (const f of selected) {
    const overriddenNames = effectiveTypeOverrides(f.fn);
    for (const p of f.node.getParameters()) {
      if (overriddenNames.has(p.getName())) continue;
      resolveTypeNodeRefs(p.getTypeNode());
    }
    if (!overriddenNames.has("\\result")) resolveTypeNodeRefs(f.node.getReturnTypeNode());
  }

  // Resolve union param types: A | B → intersection of fields
  const typeDeclMap = new Map(typeDecls.map(d => [d.name, d]));
  for (const { fn } of selected) {
    const paramOverrides = effectiveTypeOverrides(fn);
    for (const p of fn.params) {
      if (paramOverrides.has(p.name)) continue;
      if (!p.tsType.includes(" | ")) continue;
      const arms = p.tsType.split(" | ").map(a => a.trim());
      const armDecls = arms.map(a => typeDeclMap.get(a)).filter((d): d is TypeDeclInfo => !!d && d.kind === "record");
      if (armDecls.length < 2 || armDecls.length !== arms.length) continue;
      // Compute field name intersection
      const fieldSets = armDecls.map(d => new Set(d.fields!.map(f => f.name)));
      const common = [...fieldSets[0]].filter(name => fieldSets.every(s => s.has(name)));
      // Find an existing type that matches, or use the first arm's fields
      const match = armDecls.find(d => d.fields!.length === common.length && d.fields!.every(f => common.includes(f.name)));
      if (match) {
        p.tsType = match.name;
        p.type = { kind: "user", name: match.name };
      } else {
        // Generate synthetic union type with intersected fields
        const synName = arms.join("Or");
        if (!typeDeclMap.has(synName)) {
          const fields = common.map(name => {
            const f = armDecls[0].fields!.find(f => f.name === name)!;
            return { name: f.name, tsType: f.tsType, ...(f.type ? { type: f.type } : {}) };
          });
          typeDecls.push({ name: synName, kind: "record", fields });
          typeDeclMap.set(synName, typeDecls[typeDecls.length - 1]);
        }
        p.tsType = synName;
        p.type = { kind: "user", name: synName };
      }
    }
  }

  // Resolve imported constant arrays before local constants that reference them.
  constants.unshift(..._importedArrays.values());

  // Lift bare, named cross-file helpers referenced in caller specs (e.g.
  // imported `isBag` used only in `//@ invariant`) or in lifted cross-file
  // contracts (#307). Decline to lift any candidate whose name collides with a
  // caller binding/extern or whose own lifted contract contains free dotted
  // calls, free variables, or colliding types.
  const checker = sourceFile.getProject().getTypeChecker();
  const resolveValueSym = (name: string, loc: Node): MorphSymbol | undefined =>
    unwrapAliasSymbol(checker.resolveName(name, loc, ts.SymbolFlags.Value, false));
  const resolveTypeSym = (name: string, loc: Node): MorphSymbol | undefined =>
    unwrapAliasSymbol(checker.resolveName(name, loc, ts.SymbolFlags.Type, false));

  function collectStmtSpecs(stmts: RawStmt[], bound: ReadonlySet<string>, out: { spec: string; bound: ReadonlySet<string> }[]): void {
    const cur = new Set(bound);
    for (const s of stmts) {
      if (s.kind === "let" || s.kind === "ghostLet") {
        cur.add(s.name);
      } else if (s.kind === "while") {
        for (const inv of s.invariants) out.push({ spec: inv, bound: new Set(cur) });
        if (s.decreases) out.push({ spec: s.decreases, bound: new Set(cur) });
        if (s.doneWith) out.push({ spec: s.doneWith, bound: new Set(cur) });
        collectStmtSpecs(s.body, cur, out);
      } else if (s.kind === "forof") {
        const loopBound = new Set(cur);
        for (const n of s.names) loopBound.add(n);
        for (const inv of s.invariants) out.push({ spec: inv, bound: loopBound });
        if (s.doneWith) out.push({ spec: s.doneWith, bound: loopBound });
        collectStmtSpecs(s.body, loopBound, out);
      } else if (s.kind === "if") {
        collectStmtSpecs(s.then, cur, out);
        collectStmtSpecs(s.else, cur, out);
      } else if (s.kind === "switch") {
        for (const c of s.cases) collectStmtSpecs(c.body, cur, out);
        collectStmtSpecs(s.defaultBody, cur, out);
      } else if (s.kind === "assert") {
        out.push({ spec: s.expr, bound: new Set(cur) });
      }
    }
  }

  // Collect every bare identifier referenced by caller specs and already-copied
  // extern contracts so a newly lifted helper cannot capture a reference that
  // resolved to a different declaration.
  const callerSpecSources: { fn: RawFunction; loc: Node }[] = [
    ...selected.map(f => ({ fn: f.fn, loc: f.node as Node })),
    ...classes.flatMap(cls => {
      const clsDecl = sourceFile.getClass(cls.name);
      return cls.methods.map(m => ({ fn: m, loc: (clsDecl?.getMethod(m.name) ?? sourceFile) as Node }));
    }),
  ];
  const allBareRefs = new Map<string, Set<ts.Symbol | undefined>>();
  const recordBareRef = (name: string, loc: Node) => {
    let syms = allBareRefs.get(name);
    if (!syms) { syms = new Set(); allBareRefs.set(name, syms); }
    syms.add(resolveValueSym(name, loc)?.compilerSymbol);
  };
  const callerParsedSpecs: { loc: Node; refs: SpecRefs }[] = [];
  for (const { fn, loc } of callerSpecSources) {
    const baseBound = new Set(fn.params.map(p => p.name));
    const specs: { spec: string; bound: ReadonlySet<string> }[] = [
      ...fn.requires.map(spec => ({ spec, bound: baseBound })),
      ...fn.ensures.map(spec => ({ spec, bound: baseBound })),
      ...(fn.decreases ? [{ spec: fn.decreases, bound: baseBound }] : []),
    ];
    collectStmtSpecs(fn.body, baseBound, specs);
    for (const { spec, bound } of specs) {
      const refs = collectSpecRefs(spec, bound);
      if (!refs) continue;
      callerParsedSpecs.push({ loc, refs });
      for (const n of refs.bareCalls) recordBareRef(n, loc);
      for (const n of refs.freeVars) recordBareRef(n, loc);
    }
  }
  const existingExternSpecs: { origin: ExternOrigin; refs: SpecRefs }[] = [];
  for (const [qualified, ext] of _externs.entries()) {
    const origin = _externOrigins.get(qualified);
    if (!origin) continue;
    const bound = new Set(ext.params.map(p => p.name));
    for (const clause of [...ext.requires, ...ext.ensures]) {
      const refs = collectSpecRefs(clause, bound);
      if (!refs) continue;
      if (!origin.explicit) existingExternSpecs.push({ origin, refs });
      for (const n of refs.bareCalls) recordBareRef(n, origin.sourceDecl);
      for (const n of refs.freeVars) recordBareRef(n, origin.sourceDecl);
    }
  }

  type PendingHelper = {
    decl: FunctionDeclaration;
    canonSym: ts.Symbol;
    typeSyms: { name: string; sym: MorphSymbol }[];
  };
  function collectLiftable(
    name: string,
    decl: FunctionDeclaration,
    canonSym: ts.Symbol,
    batch: Map<string, PendingHelper>,
  ): boolean {
    if (batch.has(name)) return batch.get(name)!.canonSym === canonSym;
    if (decl.getSourceFile().getFilePath() === sourceFile.getFilePath()) return false;
    const callerSym = resolveValueSym(name, sourceFile)?.compilerSymbol;
    if (callerSym && callerSym !== canonSym) return false;
    const seenSyms = allBareRefs.get(name);
    if (seenSyms && [...seenSyms].some(s => s !== canonSym)) return false;
    const existing = _externOrigins.get(name);
    if (existing) return existing.canonSym === canonSym;

    const entry: PendingHelper = { decl, canonSym, typeSyms: [] };
    batch.set(name, entry);

    const paramNames = new Set(decl.getParameters().map(p => p.getName()).filter(n => n !== "this"));
    const typeParamNames = new Set(decl.getTypeParameters().map(tp => tp.getName()));
    const clauses = collectFunctionAnnotations(decl)
      .filter(a => a.kind === "requires" || a.kind === "ensures")
      .map(a => a.expr);

    for (const clause of clauses) {
      const refs = collectSpecRefs(clause, paramNames);
      if (!refs) return false;
      for (const v of refs.freeVars) {
        if (!SPEC_BUILTIN_GLOBALS.has(v)) return false;
        const sym = resolveValueSym(v, decl);
        if (!sym || !isDefaultLibSymbol(sym)) return false;
        const callerBuiltin = resolveValueSym(v, sourceFile);
        if (callerBuiltin && callerBuiltin.compilerSymbol !== sym.compilerSymbol) return false;
      }
      for (const typeName of refs.typeNames) {
        if (typeParamNames.has(typeName)) continue;
        const providerTypeSym = resolveTypeSym(typeName, decl);
        if (!providerTypeSym) return false;
        if (isDefaultLibSymbol(providerTypeSym)) continue;
        if (declaredNames.has(typeName)) return false;
        const callerTypeSym = resolveTypeSym(typeName, sourceFile);
        if (callerTypeSym && callerTypeSym.compilerSymbol !== providerTypeSym.compilerSymbol) return false;
        const owner = _symbolOwners.get(typeName);
        if (owner && owner.compilerSymbol !== providerTypeSym.compilerSymbol) return false;
        entry.typeSyms.push({ name: typeName, sym: providerTypeSym });
      }
      for (const calleeName of refs.bareCalls) {
        const calleeSym = resolveValueSym(calleeName, decl);
        const calleeDecl = resolveFunctionDeclFromSymbol(calleeSym);
        if (!calleeSym || !calleeDecl) return false;
        if (calleeDecl.getSourceFile().getFilePath() === sourceFile.getFilePath()) {
          if (resolveValueSym(calleeName, sourceFile)?.compilerSymbol !== calleeSym.compilerSymbol) return false;
        } else if (!collectLiftable(calleeName, calleeDecl, calleeSym.compilerSymbol, batch)) {
          return false;
        }
      }
    }
    return true;
  }

  function tryLiftSpecHelper(name: string, decl: FunctionDeclaration, canonSym: ts.Symbol): void {
    const batch = new Map<string, PendingHelper>();
    if (!collectLiftable(name, decl, canonSym, batch)) return;
    for (const [helperName, { decl: hDecl, canonSym: hSym, typeSyms }] of batch) {
      if (_externs.has(helperName)) continue;
      registerSpecHelperExtern(helperName, hDecl, hSym);
      for (const { name: tName, sym: tSym } of typeSyms) {
        claimSymbolName(tName, tSym);
        const d = tSym.getDeclarations()[0];
        if (d && !d.getSourceFile().getFilePath().endsWith(".d.ts")) {
          _externSigTypes.push({ type: d.getType(), node: d });
        }
      }
    }
  }

  // Pass 1: caller-side //@ specs referencing imported cross-file functions.
  for (const { loc, refs } of callerParsedSpecs) {
    for (const calleeName of refs.bareCalls) {
      if (_externs.has(calleeName)) continue;
      const sym = resolveValueSym(calleeName, loc);
      const decl = resolveFunctionDeclFromSymbol(sym);
      if (!decl || !sym) continue;
      tryLiftSpecHelper(calleeName, decl, sym.compilerSymbol);
    }
  }

  // Pass 2: cross-file bare helpers referenced by lifted runtime extern contracts.
  for (const { origin, refs } of existingExternSpecs) {
    for (const calleeName of refs.bareCalls) {
      if (_externs.has(calleeName)) continue;
      const sym = resolveValueSym(calleeName, origin.sourceDecl);
      const decl = resolveFunctionDeclFromSymbol(sym);
      if (!decl || !sym) continue;
      tryLiftSpecHelper(calleeName, decl, sym.compilerSymbol);
    }
  }

  // In brownfield mode, keep dependencies of selected functions and methods.
  if (hasVerifyDirective) {
    const referencedNames = new Set<string>();
    function collectSpecNames(spec: string | null) {
      if (!spec) return;
      for (const m of spec.matchAll(/\b([a-zA-Z_]\w*)\b/g)) referencedNames.add(m[1]);
    }
    function collectTyNames(ty: Ty | undefined) {
      if (!ty) return;
      if (ty.kind === "user") referencedNames.add(ty.name);
      else forEachTyChild(ty, collectTyNames);
    }
    function collectNames(stmts: RawStmt[]) {
      const visitStmt = (s: RawStmt) => {
        if (s.kind === "let") {
          if (s.tsType) referencedNames.add(s.tsType);
          if (s.type?.kind === "user") referencedNames.add(s.type.name);
        } else if (s.kind === "assign") { collectSpecNames(s.target); }
        else if (s.kind === "while") { s.invariants.forEach(collectSpecNames); collectSpecNames(s.decreases); collectSpecNames(s.doneWith); }
        else if (s.kind === "forof") { s.invariants.forEach(collectSpecNames); collectSpecNames(s.doneWith); }
        else if (s.kind === "assert") collectSpecNames(s.expr);
        else if (s.kind === "ghostLet") { collectSpecNames(s.tsType); collectSpecNames(s.init); }
        else if (s.kind === "ghostAssign") { collectSpecNames(s.target); collectSpecNames(s.value); }
        forEachRawStmtChild(s, collectNamesExpr, visitStmt);
      };
      stmts.forEach(visitStmt);
    }
    function collectNamesExpr(e: RawExpr) {
      if (e.kind === "var") referencedNames.add(e.name);
      else if (e.kind === "emptyCollection") { collectSpecNames(e.tsType); collectTyNames(e.type); }
      else if (e.kind === "setFromArray" || e.kind === "setClone") { collectTyNames(e.elemType); }
      else if (e.kind === "forall" || e.kind === "exists") { collectSpecNames(e.varType); }
      forEachRawExprChild(e, collectNamesExpr, s => collectNames([s]));
    }
    // Signature types (params + return) get base-name stripping below; body /
    // spec references stay exact-match (so a body `let xs: Hunk[]` doesn't pull
    // `Hunk` into the filter early and reorder output that resolveType re-adds).
    const sigTypes = new Set<string>();
    for (const { fn } of selected) {
      const paramOverrides = effectiveTypeOverrides(fn);
      for (const p of fn.params) {
        const modeledTsType = paramOverrides.get(p.name) ?? p.tsType;
        referencedNames.add(modeledTsType);
        sigTypes.add(modeledTsType);
      }
      referencedNames.add(fn.returnType); sigTypes.add(fn.returnType);
      collectNames(fn.body);
      // Also scan spec annotations for identifier references
      for (const spec of [...fn.requires, ...fn.ensures, fn.decreases]) collectSpecNames(spec);
    }
    // A constant's initializer can reference other constants
    // (`const ZERO_NINE = ZERO + nthDigit(-1)`). Close over those initializers
    // before filtering — mirroring the transitive type filter below — or a
    // constant reachable only from another constant is dropped and the backend
    // sees an undefined name.
    // Snapshot first: what the closure adds are VALUE references, and a value
    // and a type can share a name (`const Action = Schema.Literals(…)` next to
    // `type Action = Schema.Schema.Type<typeof Action>`). Keeping the constant
    // alive must not also drag in the unrelated type alias, so the type filter
    // below runs off the pre-closure set.
    const typeReferencedNames = new Set(referencedNames);
    for (let grew = true; grew; ) {
      grew = false;
      for (const c of constants) {
        if (!referencedNames.has(c.name)) continue;
        const before = referencedNames.size;
        collectNamesExpr(c.value);
        if (referencedNames.size !== before) grew = true;
      }
    }
    constants.splice(0, constants.length, ...constants.filter(c => referencedNames.has(c.name)));
    // Filter types to only those referenced by verified functions (transitive)
    const neededTypes = new Set<string>();
    function markType(name: string) {
      if (neededTypes.has(name)) return;
      const deferred = deferredTypeErrorsByName.get(name);
      if (deferred) {
        const owner = _symbolOwners.get(name);
        if (!owner || !deferred.symbol || owner.compilerSymbol === deferred.symbol.compilerSymbol) {
          throw deferred.error;
        }
      }
      const d = typeDecls.find(t => t.name === name);
      if (!d) {
        const dot = name.lastIndexOf(".");
        const parent = typeDecls.find(t => t.name === name.slice(0, dot));
        if (dot > 0 && parent?.constEnumMembers?.some(m => m.name === name.slice(dot + 1))) markType(parent.name);
        return;
      }
      const localSym = localTypeDeclSymbols.get(d);
      if (localSym) {
        const owner = _symbolOwners.get(name);
        if (owner && owner.compilerSymbol !== localSym.compilerSymbol) return;
      }
      neededTypes.add(name);
      for (const f of d.fields ?? [])
        for (const m of f.tsType.matchAll(/\b([A-Z]\w*)\b/g)) markType(m[1]);
      for (const v of d.variants ?? [])
        for (const f of v.fields)
          for (const m of f.tsType.matchAll(/\b([A-Z]\w*)\b/g)) markType(m[1]);
      if (d.aliasOf || d.aliasOfTy) {
        const markTy = (ty: Ty | undefined): void => {
          if (!ty) return;
          switch (ty.kind) {
            case "user": markType(ty.name); return;
            case "array": case "set": markTy(ty.elem); return;
            case "map": markTy(ty.key); markTy(ty.value); return;
            case "optional": case "nullish": markTy(ty.inner); return;
            case "tuple": ty.elems.forEach(markTy); return;
            case "fn": ty.params.forEach(markTy); markTy(ty.result); return;
          }
        };
        markTy(d.aliasOfTy);
        if (d.aliasOf) {
          for (const m of d.aliasOf.matchAll(/\b([A-Z]\w*)\b/g)) {
            if (deferredTypeErrorsByName.has(m[1])) markType(m[1]);
          }
        }
      }
    }
    for (const name of typeReferencedNames) markType(name);
    // Signature types also mark their base after stripping array/optional
    // WRAPPERS (`Out[]`/`Msg | undefined` → `Out`/`Msg`), so a function returning
    // a local `Out[]` keeps `Out`. Wrappers only — never dig into generic args
    // (`Omit<FilePathOptions, …>` must not pull in the inner type).
    for (const name of sigTypes) {
      const base = name.replace(/\s*\|\s*(undefined|null)\s*$/, "").replace(/(\[\])+$/, "").trim();
      if (base !== name && /^[A-Za-z_]\w*(?:\.\w+)*$/.test(base)) markType(base);
    }
    // Fields can carry nested generic arguments and lowercase type aliases.
    // Only inspect the modeled type: an override hides the original field type.
    for (const cls of classes) for (const field of cls.fields) {
      for (const m of field.tsType.matchAll(/\b([A-Za-z_]\w*)\b/g)) markType(m[1]);
    }
    typeDecls.splice(0, typeDecls.length, ...typeDecls.filter(d => {
      if (!neededTypes.has(d.name) && !declaredNames.has(d.name)) return false;
      const sym = localTypeDeclSymbols.get(d);
      if (sym) {
        const owner = _symbolOwners.get(d.name);
        if (owner && owner.compilerSymbol !== sym.compilerSymbol) return false;
      }
      return true;
    }));
  } else {
    // Whole-file verification mode: every top-level type is part of the
    // module's verification surface, so report any deferred extraction error.
    for (const { error } of deferredTypeErrorsByName.values()) throw error;
  }

  // Unreachable synthesized types must not collide with the selected surface.
  // Check existing claims after pruning, and keep checking later discoveries.
  _checkSynthCollisions = true;
  for (const [name, sym] of _symbolOwners) claimSymbolName(name, sym);

  // Claim every kept local type declaration and kept constant's type symbols
  // in `_symbolOwners` so collisions with cross-file types resolved below are
  // rejected.
  for (const d of typeDecls) {
    const sym = localTypeDeclSymbols.get(d);
    if (sym) claimSymbolName(d.name, sym);
  }
  const activeTypeCtx = currentTypeCtx();
  for (const c of constants) {
    const constType = constDeclTypes.get(c);
    if (constType) extractTy(constType, undefined, activeTypeCtx);
  }

  // Resolve imported types: extract types referenced in function signatures but not in this file
  const knownTypes = new Set([...typeDecls.map(d => d.name), ...classes.map(c => c.name)]);
  const visitedTypes = new Set<unknown>();
  function resolveType(t: Type, locationNode: Node) {
    // Enums are primitive values, not records of Number prototype methods.
    if (constEnumInfo(t)) return;
    // Resolve type aliases (e.g. string unions imported from other files).
    // BEFORE the visited guard: the same interned compilerType can arrive both
    // with and without its alias symbol (getTypeAtLocation drops it), and an
    // aliasless first visit must not suppress the alias extraction.
    const alias = preferLocalScriptSymbol(t.getAliasSymbol(), activeTypeCtx);
    if (alias) {
      const canonicalAlias = unwrapAliasSymbol(alias) ?? alias;
      const deferredAliasErr = deferredTypeErrorsBySymbol.get(canonicalAlias.compilerSymbol);
      if (deferredAliasErr) throw deferredAliasErr;
      const aliasIsDefaultLib = isDefaultLibSymbol(canonicalAlias);
      if (!aliasIsDefaultLib) {
        const aliasName = resolveImportAliasName(alias);
        // A //@ declare-type already defines the verification surface for this
        // alias. Don't walk the imported structure — its union members would
        // leak unrelated variant datatypes (and the types those reference, which
        // we don't model) into the output. See examples/declareTypeShadow.ts.
        if (declaredNames.has(aliasName)) return;
        if (!knownTypes.has(aliasName) && !aliasName.startsWith("__")) {
          const decls = canonicalAlias.getDeclarations();
          if (decls.length > 0 && Node.isTypeAliasDeclaration(decls[0])) {
            const extra: TypeDeclInfo[] = [];
            const info = extractTypeDecl(decls[0], extra);
            if (info) {
              typeDecls.push(...extra);
              typeDecls.push(info.name === aliasName ? info : { ...info, name: aliasName });
              knownTypes.add(aliasName);
            }
          } else if (t.getProperties().length > 0) {
            // Alias declaration not available (e.g. intersection type) — extract from properties
            const extra: TypeDeclInfo[] = [];
            const info = extractRecord(aliasName, t, locationNode, undefined, extra);
            if (info) { typeDecls.push(...extra); typeDecls.push(info); knownTypes.add(aliasName); }
          }
        }
      }
    }
    // Recursion guard: recursive unions (Expr → variant → body: Expr) are
    // reachable now that anonymous variant fields are walked below. Keyed on
    // the compiler's interned Type object — alias names are not enough,
    // because getTypeAtLocation can drop the alias symbol.
    if (visitedTypes.has(t.compilerType)) return;
    visitedTypes.add(t.compilerType);
    // Modelable generic bounds become concrete signature types after erasure.
    if (t.isTypeParameter()) {
      const bound = t.getConstraint();
      if (bound && !bound.isUnion() && !bound.isIntersection()) resolveType(bound, locationNode);
      return;
    }
    // Walk type arguments of `Record<K, V>` and non-default-lib generic aliases
    // (skip default-lib utility aliases like `Omit<FilePathOptions, ...>`).
    if (alias) {
      const canonicalAlias = unwrapAliasSymbol(alias) ?? alias;
      if (!isDefaultLibSymbol(canonicalAlias) || canonicalAlias.getName() === "Record") {
        for (const arg of t.getAliasTypeArguments()) resolveType(arg, locationNode);
      }
    }
    // Unwrap arrays and generics to find user-defined types
    if (isBuiltinArrayType(t)) { resolveType(t.getArrayElementTypeOrThrow(), locationNode); return; }
    // Honor `//@ declare-type` shadowing on named interfaces/types before
    // walking their index signatures (mirrors the alias check above).
    const rawSym = preferLocalScriptSymbol(t.getSymbol(), activeTypeCtx);
    const rawCanonSym = rawSym ? (unwrapAliasSymbol(rawSym) ?? rawSym) : undefined;
    if (rawSym && !(rawCanonSym && isDefaultLibSymbol(rawCanonSym)) && declaredNames.has(resolveImportAliasName(rawSym))) {
      return;
    }
    if (t.isObject() && !t.isIntersection() && t.getProperties().length === 0 && t.getCallSignatures().length === 0) {
      const stringIndex = t.getStringIndexType();
      if (stringIndex) resolveType(stringIndex, locationNode);
      const numberIndex = t.getNumberIndexType();
      if (numberIndex) resolveType(numberIndex, locationNode);
    }
    if (t.isUnion()) {
      // Discover the same named inner type that typeToString preserves. Walking
      // only individual literals would leave an imported optional enum opaque.
      const inner = t.getNonNullableType();
      if (inner.compilerType !== t.compilerType && inner.isUnion() && inner.getAliasSymbol()) {
        resolveType(inner, locationNode);
        return;
      }
      for (const u of t.getUnionTypes()) resolveType(u, locationNode);
      return;
    }
    for (const arg of t.getTypeArguments()) resolveType(arg, locationNode);
    const sym = preferLocalScriptSymbol(t.getSymbol() ?? t.getAliasSymbol(), activeTypeCtx);
    const canonicalSym = sym ? (unwrapAliasSymbol(sym) ?? sym) : undefined;
    if (canonicalSym) {
      const deferredSymErr = deferredTypeErrorsBySymbol.get(canonicalSym.compilerSymbol);
      if (deferredSymErr) throw deferredSymErr;
    }
    const symIsDefaultLib = !!canonicalSym && isDefaultLibSymbol(canonicalSym);
    const name = sym && !symIsDefaultLib ? resolveImportAliasName(sym) : undefined;
    if (name && !name.startsWith("__") && (t.isObject() || t.isIntersection())) {
      if (declaredNames.has(name)) return;
      let info = typeDecls.find(d => d.name === name);
      if (!knownTypes.has(name)) {
        const extra: TypeDeclInfo[] = [];
        info = extractRecord(name, t, locationNode, undefined, extra) ?? undefined;
        if (info) { typeDecls.push(...extra); typeDecls.push(info); knownTypes.add(name); }
      }
      // Local records are already known, but their field types can still be
      // imported. Follow their modeled fields too, respecting field overrides.
      if (info?.kind === "record") {
        for (const field of info.fields ?? []) {
          const prop = t.getProperty(field.name);
          if (!prop || field.tsType === fieldTypeOverride(prop.getDeclarations()[0])) continue;
          resolveType(prop.getTypeAtLocation(locationNode), locationNode);
        }
      }
    } else if (t.isObject() && (!name || name.startsWith("__")) && !symIsDefaultLib && t.getCallSignatures().length === 0) {
      // Anonymous object type — typically a variant of an imported
      // discriminated union. There is no decl to extract, but its fields can
      // reference named types (`arms: MatchArm[]`) that downstream passes
      // need declared, so walk them.
      for (const prop of t.getProperties()) {
        resolveType(prop.getTypeAtLocation(locationNode), locationNode);
      }
    }
  }
  for (const f of selected) {
    const fn = f.fn;
    // Skip params whose TS type was overridden by `//@ type <param> <Override>`
    // — the verification works against the override, so cross-file resolving
    // the original type pulls in unused datatypes (often with unsupported
    // shapes the override exists precisely to avoid).
    const overriddenNames = effectiveTypeOverrides(fn);
    for (const p of f.node.getParameters()) {
      if (overriddenNames.has(p.getName())) continue;
      resolveType(p.getType(), p);
    }
    if (f.owner && !overriddenNames.has("\\result")) resolveType(f.node.getReturnType(), f.node);
  }
  for (const prop of classFields) {
    if (!fieldTypeOverride(prop)) resolveType(prop.getType(), prop);
  }
  // Extern signature types: see _externSigTypes and _externTypeNodes.
  for (const r of _externSigTypes) resolveType(r.type, r.node);
  knownTypeNames.clear();
  for (const d of typeDecls) knownTypeNames.add(d.name);
  for (const tn of _externTypeNodes) resolveTypeNodeRefs(tn, true);
  // Resolve anonymous object return types into synthetic named types
  for (const f of selected) {
    const fn = f.fn;
    if (effectiveTypeOverrides(fn).has("\\result")) continue;
    const retType = f.node.getReturnType();
    // Preserve the source's local enum binding or member type. Restoring the
    // checker's canonical name here loses renamed imports.
    if (constEnumInfo(retType)) continue;
    // Prefer alias symbol (named type aliases) over underlying object symbol (__type)
    const aliasSym = retType.getAliasSymbol();
    if (aliasSym && !aliasSym.getName().startsWith("__")) {
      // Builtin default-lib aliases like `Record<string, boolean>` are already
      // lowered to their canonical `Ty` (e.g. `map`); skip both user-type
      // resolution and anonymous-object return synthesis.
      if (isDefaultLibSymbol(aliasSym)) continue;
      const aliasName = resolveImportAliasName(aliasSym);
      // If the alias name is already locally declared (e.g. via `//@ declare-type
      // Ruleset = Rule[]`), don't unwrap further — the declared shape is the
      // verification surface, and walking the original cross-file alias pulls
      // unused datatypes (often with unsupported shapes) into the gen.
      if (!knownTypes.has(aliasName)) {
        // Named type alias — resolve it instead of generating a synthetic name
        resolveType(retType, f.node);
      }
      if (knownTypes.has(aliasName)) {
        // Preserve type arguments: Result<Model, Err> not just Result
        const typeArgs = retType.getAliasTypeArguments();
        fn.returnType = typeArgs.length > 0
          ? `${aliasName}<${typeArgs.map(t => typeToString(t)).join(", ")}>`
          : aliasName;
        fn.returnTy = { kind: "user", name: fn.returnType };
      }
      continue;
    }
    // Inline-anon return type — bare `{...}` (no union wrapping).
    //
    // ts-morph's `fn.getReturnType()` returns the COMPUTED type, which strips
    // `| null` in non-strict mode (and sometimes `| undefined`). The source
    // annotation, however, encodes the user's actual intent. Check the
    // already-extracted `fn.returnType` string for nullish suffixes to detect
    // the wrap-in-Optional case.
    let innerType: Type | null = null;
    const sourceReturnText = fn.returnType ?? "";
    const sourceHasNull = /(^|\|\s*)null(\s*\||$)/.test(sourceReturnText);
    const sourceHasUndef = /(^|\|\s*)undefined(\s*\||$)/.test(sourceReturnText);
    let wrapNull = false;
    let wrapUndef = false;
    const sym = retType.getSymbol();
    if ((sym?.getName() === "__type" || sym?.getName() === "__object") && retType.isObject() && !isBuiltinArrayType(retType)) {
      innerType = retType;
      wrapNull = sourceHasNull;
      wrapUndef = sourceHasUndef;
    } else if (retType.isUnion()) {
      const arms = retType.getUnionTypes();
      const nullish = arms.filter(t => t.isNull() || t.isUndefined());
      const others = arms.filter(t => !t.isNull() && !t.isUndefined());
      if (nullish.length >= 1 && others.length === 1) {
        const onlyOther = others[0];
        const otherSym = onlyOther.getSymbol();
        if ((otherSym?.getName() === "__type" || otherSym?.getName() === "__object") && onlyOther.isObject() && !isBuiltinArrayType(onlyOther)) {
          innerType = onlyOther;
          wrapNull = nullish.some(t => t.isNull());
          wrapUndef = nullish.some(t => t.isUndefined());
        }
      }
    }
    const formatReturnNullability = (base: string): string => {
      if (wrapNull && wrapUndef) return `${base} | null | undefined`;
      if (wrapNull) return `${base} | null`;
      if (wrapUndef) return `${base} | undefined`;
      return base;
    };
    if (innerType) {
      // Try typeToString first — it resolves collapsed single-variant unions
      const resolved = typeToString(innerType);
      if (resolved !== "__type" && !resolved.includes("__type") && knownTypes.has(resolved)) {
        fn.returnType = formatReturnNullability(resolved);
        fn.returnTy = wrapNullability({ kind: "user", name: resolved }, wrapNull, wrapUndef);
        continue;
      }
      const synName = f.owner + fn.name.charAt(0).toUpperCase() + fn.name.slice(1) + "Result";
      if (!knownTypes.has(synName)) {
        const extra: TypeDeclInfo[] = [];
        const info = extractRecord(synName, innerType, f.node, undefined, extra);
        if (info) { typeDecls.push(...extra); typeDecls.push(info); knownTypes.add(synName); }
      }
      fn.returnType = formatReturnNullability(synName);
      fn.returnTy = wrapNullability({ kind: "user", name: synName }, wrapNull, wrapUndef);
      // Also resolve imported types referenced in the return type's fields
      for (const prop of innerType.getProperties()) {
        resolveType(prop.getTypeAtLocation(f.node), f.node);
      }
    }
  }

  // Clear the synth-union accumulator so typeToString reverts to plain
  // union stringification outside of an extractModule call.
  _synthArrayUnions = null;

  for (const check of _deferredOverrideChecks) {
    let cur: Ty = check.overrideTy;
    const seen = new Set<string>();
    while (cur.kind === "user" && !seen.has(cur.name)) {
      seen.add(cur.name);
      const base = cur.name.includes("<") ? cur.name.slice(0, cur.name.indexOf("<")) : cur.name;
      const seg = base.slice(base.lastIndexOf(".") + 1);
      const d = typeDecls.find(t => t.name === base) ?? typeDecls.find(t => t.name === seg);
      if (!d) break;
      if (d.kind === "alias" && d.aliasOfTy) {
        cur = (d.aliasOfTy.kind === "optional" || d.aliasOfTy.kind === "nullish") ? d.aliasOfTy.inner : d.aliasOfTy;
      } else if (d.kind === "string-union") {
        cur = { kind: "string" };
      } else if (d.kind === "record" || d.kind === "discriminated-union") {
        throw new Error(`${check.context}: //@ type override '${check.override}' is incompatible with TypeScript type '${check.tag}'`);
      } else {
        break;
      }
    }
    if (cur.kind !== "user" && cur.kind !== "unknown" && !matchesPrimitiveTag(check.tag, cur)) {
      throw new Error(`${check.context}: //@ type override '${check.override}' is incompatible with TypeScript type '${check.tag}'`);
    }
  }

  checkAnnotationsRead(sourceFile);

  return {
    file: sourceFile.getFilePath(),
    typeDecls,
    externs: Array.from(_externs.values()),
    constants,
    functions,
    classes,
  };
}

// ── Main ─────────────────────────────────────────────────────

if (process.argv[1]?.match(/extract\.(ts|js)$/)) {
  const file = process.argv[2];
  if (!file) { console.error("Usage: extract <file.ts>"); process.exit(1); }
  const proj = new Project({ compilerOptions: { strict: true, target: ScriptTarget.ESNext, lib: ["lib.esnext.d.ts"] } });
  console.log(JSON.stringify(extractModule(proj.addSourceFileAtPath(file)), null, 2));
}
