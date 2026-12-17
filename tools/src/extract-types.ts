// Direct TypeScript (ts-morph Type / TypeNode) -> Ty extraction.
//
// Single source of truth for lowering TypeScript source types into LemmaScript's
// canonical `Ty` representation without round-tripping through string
// serialization or re-parsing with a scratch ts-morph SourceFile.

import {
  Node,
  SyntaxKind,
  ts,
  type ClassDeclaration,
  type IndexedAccessTypeNode,
  type InterfaceDeclaration,
  type Signature,
  type SourceFile,
  type Symbol as MorphSymbol,
  type Type,
  type TypeAliasDeclaration,
  type TypeNode,
  type TypeParameterDeclaration,
  type TypeReferenceNode,
} from "ts-morph";
import { optAbsent, type Ty, tyEqual } from "./typedir.js";
import type { TypeDeclInfo } from "./types.js";

export interface ErasedTypeParam {
  text: string;
  ty: Ty;
}

export interface ExtractTypeCtx {
  /** Collapsed single-variant union alias recovery: sorted property names -> alias name. */
  collapsedUnionMap?: ReadonlyMap<string, string>;
  /** Local import alias mapping: imported target `ts.Symbol` -> local alias name. */
  importAliasMap?: ReadonlyMap<ts.Symbol, string>;
  /** Source file currently being extracted, used to resolve bare local type references. */
  localSourceFile?: SourceFile;
  /** Top-level type/interface/enum/class declarations in `localSourceFile`. */
  localTypeSymbols?: ReadonlyMap<string, MorphSymbol>;
  /** Optional hook notified whenever a trackable symbol resolves to an emitted name. */
  onSymbolName?: (emittedName: string, sym: MorphSymbol) => void;
  /** Generic bounds erasure map: type parameter name -> erased text + Ty. */
  typeParamMap?: ReadonlyMap<string, ErasedTypeParam>;
  /** Accumulator for synthesized `T[] | U` array-union and `Opaque_*` TypeDeclInfo entries. */
  synthArrayUnions?: TypeDeclInfo[] | null;
  /** Names already owned by source declarations, including ones not yet extracted. */
  isSynthNameReserved?: (name: string) => boolean;
  /** Returns true when a ts-morph Type is a safe-integer numeric const enum. */
  isConstEnum?: (type: Type) => boolean;
}

const EMPTY_CTX: ExtractTypeCtx = {};

const _defaultLibCache = new WeakMap<ts.SourceFile, boolean>();

function isDefaultLibSourceFile(sf: SourceFile): boolean {
  const cached = _defaultLibCache.get(sf.compilerNode);
  if (cached !== undefined) return cached;
  const program = sf.getProject().getProgram().compilerObject;
  const result = program.isSourceFileDefaultLibrary(sf.compilerNode);
  _defaultLibCache.set(sf.compilerNode, result);
  return result;
}

/** Follow any import/re-export alias chain to the underlying declaration symbol. */
export function unwrapAliasSymbol(sym: MorphSymbol | undefined): MorphSymbol | undefined {
  if (!sym) return undefined;
  const seen = new Set<ts.Symbol>();
  let cur: MorphSymbol | undefined = sym;
  while (cur && !seen.has(cur.compilerSymbol)) {
    seen.add(cur.compilerSymbol);
    const next = cur.getAliasedSymbol();
    if (!next) break;
    cur = next;
  }
  return cur;
}

/** True when `sym` resolves to a declaration in TypeScript's default library (`lib.*.d.ts`). */
export function isDefaultLibSymbol(sym: MorphSymbol | undefined): boolean {
  const target = unwrapAliasSymbol(sym);
  if (!target) return false;
  const decls = target.getDeclarations();
  if (decls.length === 0) return false;
  return decls.some(d => isDefaultLibSourceFile(d.getSourceFile()));
}

const BUILTIN_COLLECTION_NAMES = new Set([
  "Array", "ReadonlyArray", "Set", "ReadonlySet", "Map", "ReadonlyMap", "Record",
]);

/** True when `sym` is a genuine default-library collection type lowered to `seq`/`set`/`map`. */
export function isDefaultLibCollectionSymbol(sym: MorphSymbol | undefined): boolean {
  const target = unwrapAliasSymbol(sym);
  if (!target || !BUILTIN_COLLECTION_NAMES.has(target.getName())) return false;
  return isDefaultLibSymbol(target);
}

/** True when `type` is a genuine default-library `Array<T>` or `ReadonlyArray<T>`.
 *  ts-morph's `Type.isArray()` / `Type.isReadonlyArray()` matches by symbol name
 *  alone and misclassifies user-defined `interface Array<T>` / `ReadonlyArray<T>`. */
export function isBuiltinArrayType(type: Type): boolean {
  if (!type.isArray() && !type.isReadonlyArray()) return false;
  const sym = type.getSymbol();
  if (!sym) return true;
  const target = unwrapAliasSymbol(sym);
  if (!target || target.getDeclarations().length === 0) return true;
  return isDefaultLibSymbol(target);
}

type TypeNodeSubst = ReadonlyMap<string, { node: TypeNode; subst: TypeNodeSubst }>;

function typeNodeMentionsAnyName(tn: TypeNode, names: ReadonlySet<string>): boolean {
  if (names.size === 0) return false;
  if (Node.isTypeReference(tn) && tn.getTypeArguments().length === 0) {
    if (names.has(tn.getTypeName().getText())) return true;
  }
  for (const ref of tn.getDescendantsOfKind(SyntaxKind.TypeReference)) {
    if (ref.getTypeArguments().length === 0 && names.has(ref.getTypeName().getText())) {
      return true;
    }
  }
  return false;
}

function substReferencesAny(tn: TypeNode, subst: TypeNodeSubst | undefined): boolean {
  if (!subst || subst.size === 0) return false;
  return typeNodeMentionsAnyName(tn, new Set(subst.keys()));
}

function enclosingTypeParamOwners(
  node: Node,
): (InterfaceDeclaration | ClassDeclaration | TypeAliasDeclaration)[] {
  const owners: (InterfaceDeclaration | ClassDeclaration | TypeAliasDeclaration)[] = [];
  let cur = node.getParent();
  while (cur) {
    if ((Node.isInterfaceDeclaration(cur) || Node.isClassDeclaration(cur) || Node.isTypeAliasDeclaration(cur))
        && cur.getTypeParameters().length > 0) {
      owners.push(cur);
    }
    cur = cur.getParent();
  }
  return owners;
}

function bindTypeParams(
  tps: readonly TypeParameterDeclaration[],
  argNodes: readonly TypeNode[],
  argSubst: TypeNodeSubst,
): TypeNodeSubst | undefined {
  const nextSubst = new Map<string, { node: TypeNode; subst: TypeNodeSubst }>();
  for (let i = 0; i < tps.length; i++) {
    const explicitArg = argNodes[i];
    const argNode = explicitArg ?? tps[i].getDefault();
    if (!argNode) return undefined;
    nextSubst.set(tps[i].getName(), {
      node: argNode,
      subst: explicitArg ? argSubst : new Map(nextSubst),
    });
  }
  return nextSubst;
}

function getStaticPropertyName(nameNode: Node): string | undefined {
  if (Node.isIdentifier(nameNode)) return nameNode.getText();
  if (Node.isStringLiteral(nameNode)) return nameNode.getLiteralValue();
  if (Node.isNumericLiteral(nameNode)) return String(nameNode.getLiteralValue());
  return undefined;
}

function resolveHeritageSymbol(expr: Node, ctx: ExtractTypeCtx): MorphSymbol | undefined {
  let sym = expr.getSymbol();
  if (
    Node.isIdentifier(expr) &&
    ctx.localTypeSymbols &&
    ctx.localSourceFile &&
    expr.getSourceFile() === ctx.localSourceFile
  ) {
    const localSym = ctx.localTypeSymbols.get(expr.getText());
    if (localSym) {
      const hasLocalDecl = sym?.getDeclarations().some(d => d.getSourceFile() === ctx.localSourceFile) ?? false;
      if (!hasLocalDecl) sym = localSym;
    }
  }
  return unwrapAliasSymbol(sym);
}

function lookupOwnMemberOnDecl(
  decl: InterfaceDeclaration | ClassDeclaration,
  key: string,
): { found: false } | { found: true; node?: TypeNode; optional: boolean } {
  for (const prop of decl.getProperties()) {
    if (Node.isPropertyDeclaration(prop) && prop.isStatic()) continue;
    if (getStaticPropertyName(prop.getNameNode()) === key) {
      return { found: true, node: prop.getTypeNode(), optional: prop.hasQuestionToken() };
    }
  }
  if (Node.isClassDeclaration(decl)) {
    for (const ctor of decl.getConstructors()) {
      for (const param of ctor.getParameters()) {
        if (param.isParameterProperty() && param.getName() === key) {
          return { found: true, node: param.getTypeNode(), optional: param.hasQuestionToken() };
        }
      }
    }
    for (const getter of decl.getGetAccessors()) {
      if (getter.isStatic()) continue;
      if (getStaticPropertyName(getter.getNameNode()) === key) {
        return { found: true, node: getter.getReturnTypeNode(), optional: false };
      }
    }
  }
  return { found: false };
}

function lookupMemberOnNominalSymbol(
  sym: MorphSymbol,
  argNodes: readonly TypeNode[],
  argSubst: TypeNodeSubst,
  key: string,
  ctx: ExtractTypeCtx,
  seen: Set<ts.Symbol>,
  depth: number,
): { node: TypeNode; subst: TypeNodeSubst; optional: boolean } | undefined {
  if (depth > 16) return undefined;
  const target = unwrapAliasSymbol(sym);
  if (!target || seen.has(target.compilerSymbol)) return undefined;
  seen.add(target.compilerSymbol);

  const decls = target.getDeclarations();
  // Check own members across all merged declarations first so overrides on a
  // subtype take precedence over inherited members.
  for (const decl of decls) {
    if (Node.isInterfaceDeclaration(decl) || Node.isClassDeclaration(decl)) {
      const own = lookupOwnMemberOnDecl(decl, key);
      if (own.found) {
        if (!own.node) return undefined;
        const declSubst = bindTypeParams(decl.getTypeParameters(), argNodes, argSubst);
        if (!declSubst) return undefined;
        return { node: own.node, subst: declSubst, optional: own.optional };
      }
    }
  }

  for (const decl of decls) {
    if (Node.isTypeAliasDeclaration(decl)) {
      const rhs = decl.getTypeNode();
      if (!rhs) continue;
      const aliasSubst = bindTypeParams(decl.getTypeParameters(), argNodes, argSubst);
      if (!aliasSubst) continue;
      const hit = lookupMemberOnTypeNode(rhs, aliasSubst, key, ctx, depth + 1);
      if (hit) return hit;
    } else if (Node.isInterfaceDeclaration(decl)) {
      const declSubst = bindTypeParams(decl.getTypeParameters(), argNodes, argSubst);
      if (!declSubst) continue;
      for (const ext of decl.getExtends()) {
        const baseSym = resolveHeritageSymbol(ext.getExpression(), ctx);
        if (!baseSym) continue;
        const hit = lookupMemberOnNominalSymbol(baseSym, ext.getTypeArguments(), declSubst, key, ctx, seen, depth + 1);
        if (hit) return hit;
      }
    } else if (Node.isClassDeclaration(decl)) {
      const declSubst = bindTypeParams(decl.getTypeParameters(), argNodes, argSubst);
      if (!declSubst) continue;
      const ext = decl.getExtends();
      if (ext) {
        const baseSym = resolveHeritageSymbol(ext.getExpression(), ctx);
        if (baseSym) {
          const hit = lookupMemberOnNominalSymbol(baseSym, ext.getTypeArguments(), declSubst, key, ctx, seen, depth + 1);
          if (hit) return hit;
        }
      }
    }
  }

  return undefined;
}

function lookupMemberOnTypeNode(
  tn: TypeNode,
  subst: TypeNodeSubst,
  key: string,
  ctx: ExtractTypeCtx,
  depth: number,
): { node: TypeNode; subst: TypeNodeSubst; optional: boolean } | undefined {
  if (depth > 16) return undefined;
  const resolved = resolveCollectionTypeNode(tn, ctx, subst);
  if (!resolved) return undefined;
  const cur = resolved.node;
  const curSubst = resolved.subst;

  if (Node.isIndexedAccessTypeNode(cur)) {
    const inner = resolveIndexedAccessPropNode(cur, ctx, curSubst, depth + 1);
    if (!inner || inner.optional) return undefined;
    return lookupMemberOnTypeNode(inner.node, inner.subst, key, ctx, depth + 1);
  }

  if (Node.isTypeLiteral(cur)) {
    for (const prop of cur.getProperties()) {
      if (getStaticPropertyName(prop.getNameNode()) === key) {
        const propNode = prop.getTypeNode();
        if (!propNode) return undefined;
        return { node: propNode, subst: curSubst, optional: prop.hasQuestionToken() };
      }
    }
    return undefined;
  }

  if (Node.isTypeReference(cur)) {
    const refSym = resolveTypeRefSymbol(cur, ctx);
    if (!refSym) return undefined;
    return lookupMemberOnNominalSymbol(refSym, cur.getTypeArguments(), curSubst, key, ctx, new Set(), depth + 1);
  }

  if (Node.isIntersectionTypeNode(cur)) {
    let match: { node: TypeNode; subst: TypeNodeSubst; optional: boolean } | undefined;
    for (const arm of cur.getTypeNodes()) {
      const hit = lookupMemberOnTypeNode(arm, curSubst, key, ctx, depth + 1);
      if (hit) {
        if (match) return undefined;
        match = hit;
      }
    }
    return match;
  }

  return undefined;
}

function resolveIndexedAccessPropNode(
  tn: IndexedAccessTypeNode,
  ctx: ExtractTypeCtx,
  subst: TypeNodeSubst,
  depth: number,
): { node: TypeNode; subst: TypeNodeSubst; optional: boolean } | undefined {
  const idxNode = unwrapParenTypeNode(tn.getIndexTypeNode());
  if (!Node.isLiteralTypeNode(idxNode) || idxNode.getLiteral().getKind() !== SyntaxKind.StringLiteral) {
    return undefined;
  }
  const lit = idxNode.getLiteral();
  const key = Node.isStringLiteral(lit) ? lit.getLiteralValue() : lit.getText().slice(1, -1);
  return lookupMemberOnTypeNode(tn.getObjectTypeNode(), subst, key, ctx, depth);
}

function lowerIndexedAccessNode(
  tn: TypeNode,
  ctx: ExtractTypeCtx,
  subst?: TypeNodeSubst,
  resolvedType?: Type,
): Ty {
  if (!Node.isIndexedAccessTypeNode(tn)) return extractTy(resolvedType ?? tn.getType(), undefined, ctx);
  const curSubst: TypeNodeSubst = subst ?? new Map();
  // Resolve `Obj["prop"]` syntactically (walking aliases, generics, extends
  // clauses, and chained indexed accesses) so `| null` / `| undefined` survive
  // non-strict null checks and generic properties use instantiated type args.
  const resolved = resolveIndexedAccessPropNode(tn, ctx, curSubst, 0);
  if (resolved) {
    let ty: Ty;
    if (!substReferencesAny(resolved.node, resolved.subst)) {
      ty = extractTy(resolved.node.getType(), resolved.node, ctx);
    } else {
      const lowered = lowerTypeNode(resolved.node, ctx, resolved.subst);
      ty = ctx.typeParamMap && ctx.typeParamMap.size > 0
        ? eraseGenericTy(lowered, ctx.typeParamMap)
        : lowered;
    }
    return resolved.optional ? wrapNullability(ty, false, true) : ty;
  }
  if (!substReferencesAny(tn, curSubst)) {
    const objNode = unwrapParenTypeNode(tn.getObjectTypeNode());
    const idxNode = unwrapParenTypeNode(tn.getIndexTypeNode());
    if (Node.isLiteralTypeNode(idxNode) && idxNode.getLiteral().getKind() === SyntaxKind.StringLiteral) {
      const lit = idxNode.getLiteral();
      const key = Node.isStringLiteral(lit) ? lit.getLiteralValue() : lit.getText().slice(1, -1);
      const prop = objNode.getType().getProperty(key);
      if (prop) {
        const propDecl = prop.getDeclarations()[0];
        const propType = prop.getTypeAtLocation(tn);
        if (propDecl && (Node.isPropertySignature(propDecl) || Node.isPropertyDeclaration(propDecl))) {
          const propNode = propDecl.getTypeNode();
          if (propNode && prop.isOptional() === propDecl.hasQuestionToken()) {
            const ownerParamNames = new Set(
              enclosingTypeParamOwners(propDecl).flatMap(o => o.getTypeParameters().map(tp => tp.getName())),
            );
            if (!typeNodeMentionsAnyName(propNode, ownerParamNames)) {
              const ty = extractTy(propType, propNode, ctx);
              return prop.isOptional() ? wrapNullability(ty, false, true) : ty;
            }
          }
        }
        return extractTy(propType, undefined, ctx);
      }
    }
    return extractTy(resolvedType ?? tn.getType(), undefined, ctx);
  }
  throw new Error(`Indexed access type '${tn.getText()}' inside generic alias cannot be resolved syntactically`);
}

function formatSubstTypeNode(
  tn: TypeNode,
  subst: TypeNodeSubst,
  ctx: ExtractTypeCtx,
): string {
  const typeParamMap = ctx.typeParamMap;
  if (Node.isIndexedAccessTypeNode(tn)) {
    const resolved = resolveIndexedAccessPropNode(tn, ctx, subst, 0);
    if (resolved) {
      const formatted = formatSubstTypeNode(resolved.node, resolved.subst, ctx);
      return resolved.optional ? `${formatted} | undefined` : formatted;
    }
    if (!substReferencesAny(tn, subst)) {
      return typeToTsString(tn.getType(), ctx);
    }
  }
  if (subst.size === 0 && !hasIndexedAccessType(tn)) return eraseTypeText(tn.getText(), typeParamMap);
  if (Node.isParenthesizedTypeNode(tn)) return `(${formatSubstTypeNode(tn.getTypeNode(), subst, ctx)})`;
  if (Node.isUnionTypeNode(tn)) {
    return tn.getTypeNodes().map(a => formatSubstTypeNode(a, subst, ctx)).join(" | ");
  }
  if (Node.isArrayTypeNode(tn)) {
    return `${formatSubstTypeNode(tn.getElementTypeNode(), subst, ctx)}[]`;
  }
  if (Node.isTypeReference(tn)) {
    const args = tn.getTypeArguments();
    if (args.length === 0) {
      const bound = subst.get(tn.getTypeName().getText());
      if (bound) return formatSubstTypeNode(bound.node, bound.subst, ctx);
      return eraseTypeText(tn.getText(), typeParamMap);
    }
    return `${tn.getTypeName().getText()}<${args.map(a => formatSubstTypeNode(a, subst, ctx)).join(", ")}>`;
  }
  return eraseTypeText(tn.getText(), typeParamMap);
}

function extractSubstTypeNode(
  checkerType: Type,
  tn: TypeNode,
  ctx: ExtractTypeCtx,
  subst: TypeNodeSubst,
): Ty {
  if (subst.size === 0) return extractTy(checkerType, tn, ctx);
  const ty = lowerTypeNode(tn, ctx, subst);
  return ctx.typeParamMap && ctx.typeParamMap.size > 0
    ? eraseGenericTy(ty, ctx.typeParamMap)
    : ty;
}

/** Follow outer parens and user type-alias references (both non-generic and
 *  generic, with capture-avoiding lexical substitution) to the underlying
 *  syntactic collection `TypeNode` (`Map<...>`, `Set<...>`, `Record<...>`,
 *  `{ [k: string]: ... }`, `T[]`), cycle-safe. */
function resolveCollectionTypeNode(
  tn: TypeNode | undefined,
  ctx: ExtractTypeCtx,
  initialSubst: TypeNodeSubst = new Map(),
): { node: TypeNode; subst: TypeNodeSubst } | undefined {
  if (!tn) return undefined;
  let cur = unwrapParenTypeNode(tn);
  let subst: TypeNodeSubst = initialSubst;
  const seen = new Set<ts.Symbol>();
  while (Node.isTypeReference(cur)) {
    const args = cur.getTypeArguments();
    if (args.length === 0) {
      const bound = subst.get(cur.getTypeName().getText());
      if (bound) {
        cur = unwrapParenTypeNode(bound.node);
        subst = bound.subst;
        continue;
      }
    }
    const sym = resolveTypeRefSymbol(cur, ctx);
    const target = unwrapAliasSymbol(sym);
    if (!target || isDefaultLibSymbol(target)) break;
    if (seen.has(target.compilerSymbol)) break;
    const decl = target.getDeclarations().find(Node.isTypeAliasDeclaration);
    if (!decl) break;
    const rhs = decl.getTypeNode();
    if (!rhs) break;
    const tps = decl.getTypeParameters();
    const nextSubst = new Map<string, { node: TypeNode; subst: TypeNodeSubst }>();
    let missingRequiredArg = false;
    for (let i = 0; i < tps.length; i++) {
      const explicitArg = args[i];
      const argNode = explicitArg ?? tps[i].getDefault();
      if (!argNode) { missingRequiredArg = true; break; }
      nextSubst.set(tps[i].getName(), {
        node: argNode,
        subst: explicitArg ? subst : new Map(nextSubst),
      });
    }
    if (missingRequiredArg) break;
    seen.add(target.compilerSymbol);
    cur = unwrapParenTypeNode(rhs);
    subst = nextSubst;
  }
  return { node: cur, subst };
}

/** Extract a builtin collection `Ty` (`array`, `set`, or `map`) and a
 *  non-self-referential TypeScript spelling from the underlying checker `Type`,
 *  ignoring any outer user type-alias wrapper (e.g. `type Multiset = Map<string, number>`,
 *  `type Tags = Set<string>`, `type Counts = Record<string, number>`, or chained /
 *  generic aliases thereof). When `typeNode` is provided, preserves the user's
 *  declared syntactic type arguments (e.g. `| null` / `| undefined` under
 *  non-strict null checks). Returns `null` when `type` is not a default-library
 *  collection. */
export function extractBuiltinCollection(
  type: Type,
  ctx: ExtractTypeCtx = EMPTY_CTX,
  typeNode?: TypeNode,
): { ty: Ty; tsType: string } | null {
  const resolved = resolveCollectionTypeNode(typeNode, ctx);
  const resolvedNode = resolved?.node;
  const resolvedSubst: TypeNodeSubst = resolved?.subst ?? new Map();
  if (isBuiltinArrayType(type)) {
    const elem = type.getArrayElementTypeOrThrow();
    let elemNode: TypeNode | undefined;
    if (resolvedNode) {
      const unwrapped = Node.isTypeOperatorTypeNode(resolvedNode) && resolvedNode.getOperator() === SyntaxKind.ReadonlyKeyword
        ? unwrapParenTypeNode(resolvedNode.getTypeNode())
        : resolvedNode;
      if (Node.isArrayTypeNode(unwrapped)) elemNode = unwrapped.getElementTypeNode();
      else if (Node.isTypeReference(unwrapped) && unwrapped.getTypeArguments().length === 1) {
        const refSym = resolveTypeRefSymbol(unwrapped, ctx);
        const refTarget = unwrapAliasSymbol(refSym);
        if (!refTarget || refTarget.getDeclarations().length === 0 || isDefaultLibCollectionSymbol(refTarget)) {
          elemNode = unwrapped.getTypeArguments()[0];
        }
      }
    }
    const elemTy = elemNode
      ? extractSubstTypeNode(elem, elemNode, ctx, resolvedSubst)
      : lowerCheckerType(elem, ctx, new Set([type]));
    const ty: Ty = { kind: "array", elem: elemTy };
    const finalTy = ctx.typeParamMap && ctx.typeParamMap.size > 0 ? eraseGenericTy(ty, ctx.typeParamMap) : ty;
    const elemText = elemNode ? formatSubstTypeNode(elemNode, resolvedSubst, ctx) : typeToTsString(elem, ctx);
    return { ty: finalTy, tsType: `${elemText}[]` };
  }
  const sym = type.getSymbol();
  if (sym) {
    const symTarget = unwrapAliasSymbol(sym);
    const typeArgs = type.getTypeArguments();
    if (symTarget && isDefaultLibCollectionSymbol(symTarget) && typeArgs.length > 0) {
      const visited = new Set<Type>([type]);
      let argNodes: TypeNode[] | undefined;
      if (resolvedNode && Node.isTypeReference(resolvedNode) && resolvedNode.getTypeArguments().length === typeArgs.length) {
        const refSym = resolveTypeRefSymbol(resolvedNode, ctx);
        const refTarget = unwrapAliasSymbol(refSym);
        if (!refTarget || refTarget.getDeclarations().length === 0
            || (isDefaultLibSymbol(refTarget) && refTarget.getName() === symTarget.getName())) {
          argNodes = resolvedNode.getTypeArguments();
        }
      }
      if (resolvedNode && !argNodes) {
        throw new Error(
          `Collection type alias '${resolvedNode.getText()}' cannot preserve declared type arguments; spell the underlying ${symTarget.getName()}<...> directly`,
        );
      }
      const loweredArgs = typeArgs.map((t, i) =>
        argNodes ? extractSubstTypeNode(t, argNodes[i], ctx, resolvedSubst) : lowerCheckerType(t, ctx, visited),
      );
      const builtin = lowerBuiltinCollection(symTarget.getName(), loweredArgs);
      if (builtin) {
        const finalTy = ctx.typeParamMap && ctx.typeParamMap.size > 0
          ? eraseGenericTy(builtin, ctx.typeParamMap)
          : builtin;
        const argTexts = argNodes
          ? argNodes.map(a => formatSubstTypeNode(a, resolvedSubst, ctx))
          : typeArgs.map(t => typeToTsString(t, ctx));
        return {
          ty: finalTy,
          tsType: `${symTarget.getName()}<${argTexts.join(", ")}>`,
        };
      }
    }
  }
  // Pure index-signature map aliases such as `type Counts = Record<string, number>`
  // or `type Dict = { [k: string]: number }` (excluding finite-key Records like
  // `Record<"a" | "b", number>`, which carry named properties and lower as records).
  if (type.isObject() && !type.isIntersection()
      && type.getProperties().length === 0 && type.getCallSignatures().length === 0) {
    const visited = new Set<Type>([type]);
    let valNode: TypeNode | undefined;
    if (resolvedNode && Node.isTypeReference(resolvedNode) && resolvedNode.getTypeArguments().length === 2) {
      const refSym = resolveTypeRefSymbol(resolvedNode, ctx);
      const refTarget = unwrapAliasSymbol(refSym);
      if (!refTarget || refTarget.getDeclarations().length === 0
          || (isDefaultLibSymbol(refTarget) && refTarget.getName() === "Record")) {
        valNode = resolvedNode.getTypeArguments()[1];
      }
    } else if (resolvedNode && Node.isTypeLiteral(resolvedNode)) {
      const members = resolvedNode.getMembers();
      if (members.length === 1 && Node.isIndexSignatureDeclaration(members[0])) {
        valNode = members[0].getReturnTypeNode();
      }
    }
    const stringIndex = type.getStringIndexType();
    if (stringIndex) {
      if (resolvedNode && !valNode) {
        throw new Error(
          `Collection type alias '${resolvedNode.getText()}' cannot preserve declared index value type; spell Record<..., ...> or an index signature directly`,
        );
      }
      const valTy = valNode ? extractSubstTypeNode(stringIndex, valNode, ctx, resolvedSubst) : lowerCheckerType(stringIndex, ctx, visited);
      const ty: Ty = { kind: "map", key: { kind: "string" }, value: valTy };
      const finalTy = ctx.typeParamMap && ctx.typeParamMap.size > 0 ? eraseGenericTy(ty, ctx.typeParamMap) : ty;
      const valText = valNode ? formatSubstTypeNode(valNode, resolvedSubst, ctx) : typeToTsString(stringIndex, ctx);
      return { ty: finalTy, tsType: `Record<string, ${valText}>` };
    }
    const numberIndex = type.getNumberIndexType();
    if (numberIndex) {
      if (resolvedNode && !valNode) {
        throw new Error(
          `Collection type alias '${resolvedNode.getText()}' cannot preserve declared index value type; spell Record<..., ...> or an index signature directly`,
        );
      }
      const valTy = valNode ? extractSubstTypeNode(numberIndex, valNode, ctx, resolvedSubst) : lowerCheckerType(numberIndex, ctx, visited);
      const ty: Ty = { kind: "map", key: { kind: "int" }, value: valTy };
      const finalTy = ctx.typeParamMap && ctx.typeParamMap.size > 0 ? eraseGenericTy(ty, ctx.typeParamMap) : ty;
      const valText = valNode ? formatSubstTypeNode(valNode, resolvedSubst, ctx) : typeToTsString(numberIndex, ctx);
      return { ty: finalTy, tsType: `Record<number, ${valText}>` };
    }
  }
  return null;
}

/** Property names present on JS Array instances (own `length` plus
 *  `Array.prototype` / `Object.prototype`). Used to detect structural object
 *  types that can admit runtime arrays (`Array.isArray(v) === true`). */
const ARRAY_INSTANCE_PROPS = new Set([
  "length",
  // Array.prototype
  "at", "concat", "copyWithin", "entries", "every", "fill", "filter",
  "find", "findIndex", "findLast", "findLastIndex", "flat", "flatMap",
  "forEach", "includes", "indexOf", "join", "keys", "lastIndexOf", "map",
  "pop", "push", "reduce", "reduceRight", "reverse", "shift", "slice",
  "some", "sort", "splice", "toLocaleString", "toReversed", "toSorted",
  "toSpliced", "toString", "unshift", "values", "with",
  // Object.prototype
  "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
  "valueOf",
]);

/** True when `type` can admit a runtime JavaScript array (`Array.isArray(v) === true`),
 *  such as another array, tuple, `any`/`unknown`, unconstrained type parameter,
 *  empty/all-optional object, or structural array-like interface (e.g. a locally
 *  declared `interface Array<T> { length: number; [n: number]: T }`). */
export function canContainRuntimeArray(type: Type, seen: Set<Type> = new Set()): boolean {
  if (seen.has(type)) return false;
  if (
    type.isString() || type.isStringLiteral()
    || type.isNumber() || type.isNumberLiteral()
    || type.isBigInt() || type.isBigIntLiteral()
    || type.isBoolean() || type.isBooleanLiteral()
    || type.isUndefined() || type.isNull() || type.isVoid() || type.isNever()
    || type.isEnum() || type.isEnumLiteral()
  ) {
    return false;
  }
  if (type.isAny() || type.isUnknown()) return true;
  if (isBuiltinArrayType(type) || type.isTuple()) return true;
  if (type.isTypeParameter()) {
    const constraint = type.getConstraint();
    if (!constraint) return true;
    const next = new Set(seen);
    next.add(type);
    return canContainRuntimeArray(constraint, next);
  }
  if (type.isUnion()) {
    const next = new Set(seen);
    next.add(type);
    return type.getUnionTypes().some(u => canContainRuntimeArray(u, next));
  }
  if (type.isIntersection()) {
    const next = new Set(seen);
    next.add(type);
    const parts = type.getIntersectionTypes();
    if (parts.some(p => isBuiltinArrayType(p) || p.isTuple())) return true;
    return parts.every(p => canContainRuntimeArray(p, next));
  }
  if (type.isObject()) {
    if (type.getCallSignatures().length > 0 || type.getConstructSignatures().length > 0) {
      return false;
    }
    const stringIndex = type.getStringIndexType();
    if (stringIndex && !stringIndex.isAny()) {
      return false;
    }
    const requiredProps = type.getProperties().filter(p => !p.isOptional());
    return requiredProps.every(p => {
      const name = p.getName();
      return ARRAY_INSTANCE_PROPS.has(name)
        || name.startsWith("__@iterator@")
        || name.startsWith("__@unscopables@");
    });
  }
  return false;
}

/** True when `sym` denotes a named user/external type whose emitted name must be collision-checked. */
export function isTrackableTypeSymbol(sym: MorphSymbol | undefined): boolean {
  const target = unwrapAliasSymbol(sym);
  if (!target) return false;
  const rawName = target.getName();
  if (rawName === "unknown") return false;
  if (isDefaultLibCollectionSymbol(target)) return false;
  const decls = target.getDeclarations();
  if (decls.some(Node.isTypeParameterDeclaration)) return false;
  if (decls.length === 0) return !rawName.startsWith("__");
  // Only track actual named type declarations (and unresolved import/export
  // bindings) — including legal user declarations whose names start with `__` —
  // never compiler-generated anonymous symbols (`__type`, `__object`),
  // method/property signatures (e.g. `String.toString` vs `Object.toString` in
  // `lib.es5.d.ts`), or enum members.
  return decls.some(d =>
    Node.isTypeAliasDeclaration(d)
    || Node.isInterfaceDeclaration(d)
    || Node.isClassDeclaration(d)
    || Node.isEnumDeclaration(d)
    || Node.isImportSpecifier(d)
    || Node.isImportClause(d)
    || Node.isNamespaceImport(d)
    || Node.isExportSpecifier(d),
  );
}

function isExternalModuleFile(sf: SourceFile): boolean {
  return Boolean((sf.compilerNode as ts.SourceFile & { externalModuleIndicator?: unknown }).externalModuleIndicator);
}

/**
 * Disambiguate a symbol leaked from an unrelated sibling script file when
 * ts-morph parses files without `import`/`export` into one global script scope
 * (e.g. `module: "node16"` + `"type": "module"`). Only redirects when the
 * current file is a non-module script and every declaration of `sym` lives in a
 * different non-declaration, non-module script file.
 */
export function preferLocalScriptSymbol(
  sym: MorphSymbol | undefined,
  ctx: ExtractTypeCtx,
): MorphSymbol | undefined {
  if (!sym || !ctx.localSourceFile || !ctx.localTypeSymbols) return sym;
  if (isExternalModuleFile(ctx.localSourceFile)) return sym;
  const target = unwrapAliasSymbol(sym) ?? sym;
  const decls = target.getDeclarations();
  if (decls.length === 0) return sym;
  const allFromSiblingScripts = decls.every(d => {
    const sf = d.getSourceFile();
    return sf !== ctx.localSourceFile && !sf.isDeclarationFile() && !isExternalModuleFile(sf);
  });
  if (!allFromSiblingScripts) return sym;
  return ctx.localTypeSymbols.get(target.getName()) ?? sym;
}

/**
 * Resolve the symbol of a `TypeReferenceNode`, preferring the current file's
 * own top-level declaration when a bare identifier written inside
 * `ctx.localSourceFile` resolves outside `ctx.localSourceFile` (e.g. a sibling
 * script file or `lib.es5.d.ts` shadowing local `type Array<T>`).
 */
export function resolveTypeRefSymbol(
  tn: TypeReferenceNode,
  ctx: ExtractTypeCtx,
): MorphSymbol | undefined {
  const typeName = tn.getTypeName();
  let sym = typeName.getSymbol();
  if (
    Node.isIdentifier(typeName) &&
    ctx.localTypeSymbols &&
    ctx.localSourceFile &&
    tn.getSourceFile() === ctx.localSourceFile
  ) {
    const localSym = ctx.localTypeSymbols.get(typeName.getText());
    if (localSym) {
      const hasLocalDecl = sym?.getDeclarations().some(d => d.getSourceFile() === ctx.localSourceFile) ?? false;
      if (!hasLocalDecl) sym = localSym;
    }
  }
  return sym;
}

export function resolveSymbolName(
  sym: MorphSymbol,
  ctx: ExtractTypeCtx,
): string {
  const resolvedSym = preferLocalScriptSymbol(sym, ctx) ?? sym;
  const target = unwrapAliasSymbol(resolvedSym);
  const name = (target && ctx.importAliasMap?.get(target.compilerSymbol))
    ?? ctx.importAliasMap?.get(resolvedSym.compilerSymbol)
    ?? resolvedSym.getName();
  if (ctx.onSymbolName && isTrackableTypeSymbol(target ?? resolvedSym)) {
    ctx.onSymbolName(name, target ?? resolvedSym);
  }
  return name;
}

/** Sanitize an arbitrary type-string fragment for use inside a generated identifier. */
export function sanitizeSynthFragment(s: string): string {
  return s.replace(/[^A-Za-z0-9]+/g, "_").replace(/^_+|_+$/g, "");
}

/** Readable base name for a synthesized `T[] | U` discriminated union. */
export function synthArrayUnionName(elemName: string, otherName: string): string {
  return `ArrayOf_${sanitizeSynthFragment(elemName)}_Or_${sanitizeSynthFragment(otherName)}`;
}

const synthesizedArrayUnions = new WeakSet<TypeDeclInfo>();

/** Distinguish compiler-owned unions from similarly named source declarations. */
export function isSynthArrayUnion(decl: TypeDeclInfo): boolean {
  return synthesizedArrayUnions.has(decl);
}

/** Reuse a synthesized union only when both payload types agree. */
export function registerSynthArrayUnion(
  synthDecls: TypeDeclInfo[],
  elemName: string,
  elemTy: Ty,
  otherName: string,
  otherTy: Ty,
  isReserved: (name: string) => boolean = () => false,
): string {
  const arrayTy: Ty = { kind: "array", elem: elemTy };
  const existing = synthDecls.find(d => isSynthArrayUnion(d)
    && tyEqual(d.variants![0].fields[0].type!, arrayTy)
    && tyEqual(d.variants![1].fields[0].type!, otherTy));
  if (existing) return existing.name;

  const base = synthArrayUnionName(elemName, otherName);
  let name = base;
  for (let suffix = 2; isReserved(name) || synthDecls.some(d => d.name === name); suffix++) {
    name = `${base}_${suffix}`;
  }
  const decl: TypeDeclInfo = {
    name,
    kind: "discriminated-union",
    discriminant: "__isArray__",
    variants: [
      { name: "ArrayBranch", fields: [{ name: "arr", tsType: `${elemName}[]`, type: arrayTy }] },
      { name: "NonArrayBranch", fields: [{ name: "val", tsType: otherName, type: otherTy }] },
    ],
  };
  synthesizedArrayUnions.add(decl);
  synthDecls.push(decl);
  return name;
}

/** Register an opaque union type for an unmodelable multi-member union. */
export function registerSynthOpaque(
  memberNames: string[],
  synthDecls: TypeDeclInfo[] | null | undefined,
): string {
  const name = `Opaque_${memberNames.map(sanitizeSynthFragment).join("_or_")}`;
  if (synthDecls && !synthDecls.some(d => d.name === name)) {
    synthDecls.push({ name, kind: "opaque" });
  }
  return name;
}

/** Merge null / undefined optionality flags with an inner Ty, flattening nested
 *  `optional` / `nullish` wrappers so `optional(T, null) | undefined` becomes
 *  `nullish(T)` and repeated `undefined` never double-wraps. */
export function wrapNullability(inner: Ty, hasNull: boolean, hasUndef: boolean): Ty {
  let payload = inner;
  let mergedNull = hasNull;
  let mergedUndef = hasUndef;
  while (payload.kind === "optional" || payload.kind === "nullish") {
    if (payload.kind === "nullish") {
      mergedNull = true;
      mergedUndef = true;
      payload = payload.inner;
    } else {
      if (payload.absent === "null") mergedNull = true;
      else mergedUndef = true;
      payload = payload.inner;
    }
  }
  if (payload.kind === "null") {
    if (mergedUndef) return { kind: "nullish", inner: { kind: "void" } };
    return payload;
  }
  if (payload.kind === "void") {
    if (mergedNull) return { kind: "nullish", inner: { kind: "void" } };
    return payload;
  }
  if (mergedNull && mergedUndef) return { kind: "nullish", inner: payload };
  if (mergedNull) return { kind: "optional", inner: payload, absent: "null" };
  if (mergedUndef) return { kind: "optional", inner: payload };
  return payload;
}

/** Apply generic bounds erasure (`<T extends B>`) to an already-extracted Ty. */
export function eraseGenericTy(ty: Ty, typeParamMap: ReadonlyMap<string, ErasedTypeParam>): Ty {
  if (typeParamMap.size === 0) return ty;
  switch (ty.kind) {
    case "user": {
      const hit = typeParamMap.get(ty.name);
      if (hit) return hit.ty;
      return ty;
    }
    case "array":
      return { kind: "array", elem: eraseGenericTy(ty.elem, typeParamMap) };
    case "set":
      return { kind: "set", elem: eraseGenericTy(ty.elem, typeParamMap) };
    case "map":
      return {
        kind: "map",
        key: eraseGenericTy(ty.key, typeParamMap),
        value: eraseGenericTy(ty.value, typeParamMap),
      };
    case "optional":
      return ty.absent === "null"
        ? { kind: "optional", inner: eraseGenericTy(ty.inner, typeParamMap), absent: "null" }
        : { kind: "optional", inner: eraseGenericTy(ty.inner, typeParamMap) };
    case "nullish":
      return { kind: "nullish", inner: eraseGenericTy(ty.inner, typeParamMap) };
    case "tuple":
      return { kind: "tuple", elems: ty.elems.map(e => eraseGenericTy(e, typeParamMap)) };
    case "fn":
      return {
        kind: "fn",
        params: ty.params.map(p => eraseGenericTy(p, typeParamMap)),
        result: eraseGenericTy(ty.result, typeParamMap),
      };
    default:
      return ty;
  }
}

/** True when a TypeNode is or contains an `IndexedAccessType` (`T["k"]`, `T["k"][number]`).
 *  Syntactic extraction cannot resolve indexed access, so callers fall back to the
 *  type checker's resolved `Type`. */
export function hasIndexedAccessType(tn: TypeNode): boolean {
  return Node.isIndexedAccessTypeNode(tn)
    || tn.getFirstDescendantByKind(SyntaxKind.IndexedAccessType) !== undefined;
}

function tupleTyFromElems(elems: Ty[]): Ty {
  if (elems.length === 0) return { kind: "array", elem: { kind: "unknown" } };
  if (elems.every(e => tyEqual(e, elems[0]))) return { kind: "array", elem: elems[0] };
  return { kind: "tuple", elems };
}

/** Returns true when a ts-morph tuple Type includes a rest (`...T[]`) or
 *  variadic (`...T`) element — neither has a fixed-arity tuple model. */
export function isVariadicOrRestTuple(type: Type): boolean {
  const ct = type.compilerType as ts.TupleTypeReference;
  const target = (ct.target ?? ct) as ts.TupleType | undefined;
  if (!target) return false;
  if (target.hasRestElement) return true;
  return Boolean(
    target.elementFlags?.some(
      f => (f & (ts.ElementFlags.Rest | ts.ElementFlags.Variadic)) !== 0,
    ),
  );
}

/** Returns true when a ts-morph call signature is an assertion signature
 *  (`asserts x` or `asserts x is T`), which returns `void` or throws rather
 *  than returning `boolean`. */
export function isAssertionSignature(sig: Signature): boolean {
  const decl = sig.getDeclaration();
  if (
    Node.isFunctionDeclaration(decl) ||
    Node.isFunctionExpression(decl) ||
    Node.isArrowFunction(decl) ||
    Node.isMethodDeclaration(decl) ||
    Node.isMethodSignature(decl) ||
    Node.isCallSignatureDeclaration(decl) ||
    Node.isFunctionTypeNode(decl)
  ) {
    const rtn = decl.getReturnTypeNode();
    if (rtn && Node.isTypePredicate(rtn) && rtn.hasAssertsModifier()) return true;
  }
  return false;
}

/** Lower a builtin collection name (`Array`, `ReadonlyArray`, `Set`,
 *  `ReadonlySet`, `Map`, `ReadonlyMap`, `Record`) to a canonical `Ty`, or
 *  `null` when the name and arity do not match. */
function lowerBuiltinCollection(name: string, args: Ty[]): Ty | null {
  if ((name === "Array" || name === "ReadonlyArray") && args.length === 1) {
    return { kind: "array", elem: args[0] };
  }
  if ((name === "Set" || name === "ReadonlySet") && args.length === 1) {
    return { kind: "set", elem: args[0] };
  }
  if ((name === "Map" || name === "ReadonlyMap" || name === "Record") && args.length === 2) {
    return { kind: "map", key: args[0], value: args[1] };
  }
  return null;
}

/** Synthesize `ArrayOf_<Elem>_Or_<Other>` for a 2-arm syntactic union `T[] | U`
 *  (where U is not array/null/undefined). Applies `ctx.typeParamMap` erasure so
 *  bounded generic type parameters never leak into synthesized datatype names
 *  or branch fields. */
export function trySynthArrayUnionFromNodes(arms: TypeNode[], ctx: ExtractTypeCtx): string | null {
  if (!ctx.synthArrayUnions || arms.length !== 2) return null;
  const arrIdx = arms.findIndex(m => isBuiltinArrayType(m.getType()));
  if (arrIdx === -1) return null;
  const other = arms[1 - arrIdx];
  const ot = other.getType();
  if (isBuiltinArrayType(ot) || ot.isUndefined() || ot.isNull() || canContainRuntimeArray(ot)) return null;
  const arrNode = arms[arrIdx];
  const elemNode = Node.isArrayTypeNode(arrNode) ? arrNode.getElementTypeNode() : undefined;
  const rawElemName = elemNode
    ? elemNode.getText()
    : typeToTsString(arrNode.getType().getArrayElementTypeOrThrow(), ctx);
  const rawElemTy = elemNode
    ? lowerTypeNode(elemNode, ctx)
    : lowerCheckerType(arrNode.getType().getArrayElementTypeOrThrow(), ctx, new Set());
  const rawOtherName = other.getText();
  const rawOtherTy = lowerTypeNode(other, ctx);
  const elemName = eraseTypeText(rawElemName, ctx.typeParamMap);
  const otherName = eraseTypeText(rawOtherName, ctx.typeParamMap);
  const elemTy = ctx.typeParamMap && ctx.typeParamMap.size > 0
    ? eraseGenericTy(rawElemTy, ctx.typeParamMap)
    : rawElemTy;
  const otherTy = ctx.typeParamMap && ctx.typeParamMap.size > 0
    ? eraseGenericTy(rawOtherTy, ctx.typeParamMap)
    : rawOtherTy;
  return registerSynthArrayUnion(ctx.synthArrayUnions, elemName, elemTy, otherName, otherTy, ctx.isSynthNameReserved);
}

/** Synthesize `ArrayOf_<Elem>_Or_<Other>` for a 2-member checker union `T[] | U`
 *  (where U is not array/null/undefined). */
function trySynthArrayUnionFromTypes(
  unionTypes: Type[],
  ctx: ExtractTypeCtx,
  visited: Set<Type>,
): string | null {
  if (!ctx.synthArrayUnions || unionTypes.length !== 2) return null;
  const [m0, m1] = unionTypes;
  const arrayMember = isBuiltinArrayType(m0) ? m0 : (isBuiltinArrayType(m1) ? m1 : null);
  const otherMember = arrayMember === m0 ? m1 : m0;
  if (!arrayMember || !otherMember || isBuiltinArrayType(otherMember)
      || otherMember.isUndefined() || otherMember.isNull()
      || canContainRuntimeArray(otherMember)) {
    return null;
  }
  const elemType = arrayMember.getArrayElementTypeOrThrow();
  const rawElemName = typeToTsString(elemType, ctx);
  const rawOtherName = typeToTsString(otherMember, ctx);
  const rawElemTy = lowerCheckerType(elemType, ctx, visited);
  const rawOtherTy = lowerCheckerType(otherMember, ctx, visited);
  const elemName = eraseTypeText(rawElemName, ctx.typeParamMap);
  const otherName = eraseTypeText(rawOtherName, ctx.typeParamMap);
  const elemTy = ctx.typeParamMap && ctx.typeParamMap.size > 0
    ? eraseGenericTy(rawElemTy, ctx.typeParamMap)
    : rawElemTy;
  const otherTy = ctx.typeParamMap && ctx.typeParamMap.size > 0
    ? eraseGenericTy(rawOtherTy, ctx.typeParamMap)
    : rawOtherTy;
  return registerSynthArrayUnion(ctx.synthArrayUnions, elemName, elemTy, otherName, otherTy, ctx.isSynthNameReserved);
}

/** Format a checker `Type` as a TS type string (used for `RawIR` `tsType` metadata,
 *  generic user-type spellings like `Foo<A, B>`, and `Opaque_*` naming). */
export function typeToTsString(type: Type, ctx: ExtractTypeCtx = EMPTY_CTX): string {
  if (ctx.isConstEnum?.(type)) return "number";
  if (type.isUndefined()) return "undefined";
  if (type.isNull()) return "null";
  if (type.isNumber() || type.isNumberLiteral()) return "number";
  if (type.isBigInt() || type.isBigIntLiteral()) return "bigint";
  if (type.isString() || type.isStringLiteral()) return "string";
  // TS expands `boolean` to `false | true`; normalize back so union deduping
  // keeps a single `boolean`.
  if (type.isBoolean() || type.isBooleanLiteral()) return "boolean";
  const aliasSym = type.getAliasSymbol();
  if (aliasSym) {
    const name = resolveSymbolName(aliasSym, ctx);
    const args = type.getAliasTypeArguments();
    if (args.length > 0) return `${name}<${args.map(t => typeToTsString(t, ctx)).join(", ")}>`;
    return name;
  }
  if (type.isUnion()) {
    const unionTypes = type.getUnionTypes();
    const nullish = unionTypes.filter(t => t.isNull() || t.isUndefined());
    if (nullish.length > 0) {
      const inner = type.getNonNullableType();
      if (inner.isUnion() && inner.getAliasSymbol()) {
        return [typeToTsString(inner, ctx), ...nullish.map(t => typeToTsString(t, ctx))].join(" | ");
      }
    }
    const synth = trySynthArrayUnionFromTypes(unionTypes, ctx, new Set());
    if (synth) return synth;
    const parts = [...new Set(unionTypes.map(t => typeToTsString(t, ctx)))];
    const real = parts.filter(p => p !== "undefined" && p !== "null");
    if (real.length <= 1) return parts.join(" | ");
    const opaque = registerSynthOpaque(real, ctx.synthArrayUnions);
    const hasNull = parts.includes("null");
    const hasUndef = parts.includes("undefined");
    if (hasNull && hasUndef) return `${opaque} | null | undefined`;
    if (hasNull) return `${opaque} | null`;
    if (hasUndef) return `${opaque} | undefined`;
    return opaque;
  }
  if (type.isTuple()) {
    return `[${type.getTupleElements().map(t => typeToTsString(t, ctx)).join(", ")}]`;
  }
  if (isBuiltinArrayType(type)) {
    const elem = type.getArrayElementTypeOrThrow();
    return `${typeToTsString(elem, ctx)}[]`;
  }
  const symbol = type.getSymbol() ?? type.getAliasSymbol();
  if (symbol) {
    const name = resolveSymbolName(symbol, ctx);
    if (name === "__type" && ctx.collapsedUnionMap && ctx.collapsedUnionMap.size > 0) {
      const props = type.getProperties().map(p => p.getName()).sort().join(",");
      const alias = ctx.collapsedUnionMap.get(props);
      if (alias) return alias;
    }
    const typeArgs = type.getTypeArguments();
    if (typeArgs.length > 0) {
      return `${name}<${typeArgs.map(t => typeToTsString(t, ctx)).join(", ")}>`;
    }
    return name;
  }
  return type.getText();
}

/** Extract a canonical `Ty` directly from a syntactic ts-morph `TypeNode`.
 *  Preserves syntactic information the checker erases:
 *   - `| null` / `| undefined` in non-strict projects
 *   - type alias names (`ListId | undefined`)
 *   - inline string-literal union `values` (`"a" | "b"`)
 *   - `TypePredicate` (`x is T` -> `bool`)
 *   - `readonly T[]` / `readonly [A, B]`
 *   - `T[] | U` synthesized array unions (when `ctx.synthArrayUnions` is set)
 *  When `tn` contains an `IndexedAccessType`, falls back to `extractTy` on the
 *  resolved checker `Type`. */
export function extractTyFromNode(
  tn: TypeNode,
  resolvedType?: Type,
  ctx: ExtractTypeCtx = EMPTY_CTX,
): Ty {
  if (Node.isIndexedAccessTypeNode(tn)) {
    return lowerIndexedAccessNode(tn, ctx, undefined, resolvedType);
  }
  const ty = lowerTypeNode(tn, ctx);
  return ctx.typeParamMap && ctx.typeParamMap.size > 0
    ? eraseGenericTy(ty, ctx.typeParamMap)
    : ty;
}

export function eraseTypeText(text: string, typeParamMap?: ReadonlyMap<string, ErasedTypeParam>): string {
  if (!typeParamMap || typeParamMap.size === 0) return text;
  if (text.includes(" | ")) {
    const arms = [...new Set(text.split(" | ").map(a => eraseTypeText(a.trim(), typeParamMap)))];
    return arms.length === 1 ? arms[0] : arms.join(" | ");
  }
  if (text.endsWith("[]")) return eraseTypeText(text.slice(0, -2), typeParamMap) + "[]";
  return typeParamMap.get(text)?.text ?? text;
}

function unwrapParenTypeNode(tn: TypeNode): TypeNode {
  let cur = tn;
  while (Node.isParenthesizedTypeNode(cur)) cur = cur.getTypeNode();
  return cur;
}

function lowerTypeNode(tn: TypeNode, ctx: ExtractTypeCtx, subst?: TypeNodeSubst): Ty {
  if (Node.isParenthesizedTypeNode(tn)) return lowerTypeNode(tn.getTypeNode(), ctx, subst);
  if (Node.isIndexedAccessTypeNode(tn)) return lowerIndexedAccessNode(tn, ctx, subst);
  // `readonly T[]`, `readonly [A, B]` — Readonly TypeOperator wrapping the inner type.
  if (Node.isTypeOperatorTypeNode(tn) && tn.getOperator() === SyntaxKind.ReadonlyKeyword) {
    return lowerTypeNode(tn.getTypeNode(), ctx, subst);
  }
  if (Node.isTypePredicate(tn)) {
    if (tn.hasAssertsModifier()) {
      throw new Error(`Assertion type predicate '${tn.getText()}' is not supported`);
    }
    return { kind: "bool" };
  }

  if (Node.isUnionTypeNode(tn)) {
    const arms = tn.getTypeNodes();
    // `T[] | U` synthesis on syntactic unions (preserving alias spellings like `Part[] | string`).
    const synthName = trySynthArrayUnionFromNodes(arms, ctx);
    if (synthName) return { kind: "user", name: synthName };

    const isBoolLit = (a: TypeNode) => {
      const u = unwrapParenTypeNode(a);
      return Node.isLiteralTypeNode(u)
        && (u.getLiteral().getKind() === SyntaxKind.TrueKeyword || u.getLiteral().getKind() === SyntaxKind.FalseKeyword);
    };
    const isNullNode = (a: TypeNode) => {
      const u = unwrapParenTypeNode(a);
      return u.getKind() === SyntaxKind.NullKeyword
        || (Node.isLiteralTypeNode(u) && u.getLiteral().getKind() === SyntaxKind.NullKeyword);
    };
    const isUndefNode = (a: TypeNode) => unwrapParenTypeNode(a).getKind() === SyntaxKind.UndefinedKeyword;
    const isNullish = (a: TypeNode) => isNullNode(a) || isUndefNode(a);

    const hasNull = arms.some(isNullNode);
    const hasUndef = arms.some(isUndefNode);

    const hasTrueLit = arms.some(a => Node.isLiteralTypeNode(a) && a.getLiteral().getKind() === SyntaxKind.TrueKeyword);
    const hasFalseLit = arms.some(a => Node.isLiteralTypeNode(a) && a.getLiteral().getKind() === SyntaxKind.FalseKeyword);
    const collapseBool = hasTrueLit && hasFalseLit;
    const normalized: ({ node: TypeNode } | { syntheticBool: true })[] = collapseBool
      ? [{ syntheticBool: true } as const, ...arms.filter(a => !isBoolLit(a)).map(node => ({ node }))]
      : arms.map(node => ({ node }));

    if (normalized.length === 1 && "syntheticBool" in normalized[0]) return { kind: "bool" };

    const nonNullish = normalized.filter(a => "syntheticBool" in a || !isNullish(a.node));
    if (nonNullish.length === 0) {
      if (hasNull && hasUndef) return { kind: "nullish", inner: { kind: "void" } };
      if (hasNull) return { kind: "null" };
      return { kind: "void" };
    }

    // Inline string-literal union (`"a" | "b"`): preserve literal values so
    // `rec[k]` can lower to an equality chain.
    const isStrLit = (a: { node: TypeNode } | { syntheticBool: true }) =>
      !("syntheticBool" in a)
      && Node.isLiteralTypeNode(a.node)
      && a.node.getLiteral().getKind() === SyntaxKind.StringLiteral;
    if (nonNullish.length >= 2 && nonNullish.every(isStrLit)) {
      const values = nonNullish.map(a => {
        const lit = (a as { node: TypeNode }).node;
        const inner = Node.isLiteralTypeNode(lit) ? lit.getLiteral() : lit;
        return Node.isStringLiteral(inner) ? inner.getLiteralValue() : inner.getText();
      });
      return wrapNullability({ kind: "string", values }, hasNull, hasUndef);
    }

    // Numeric literal unions (`0 | 1 | 2`, `-1 | 0 | 1`) lower to `int`.
    if (nonNullish.length >= 2 && nonNullish.every(a => {
      if ("syntheticBool" in a) return false;
      const ty = lowerTypeNode(a.node, ctx, subst);
      return ty.kind === "int" && !ty.big;
    })) {
      return wrapNullability({ kind: "int" }, hasNull, hasUndef);
    }

    // BigInt literal unions (`0n | 1n`, `-1n | 0n | 1n`) lower to `int (big: true)`.
    if (nonNullish.length >= 2 && nonNullish.every(a => {
      if ("syntheticBool" in a) return false;
      const ty = lowerTypeNode(a.node, ctx, subst);
      return ty.kind === "int" && !!ty.big;
    })) {
      return wrapNullability({ kind: "int", big: true }, hasNull, hasUndef);
    }

    // Deduplicate erased arms (e.g. `T | B` where `T extends B` erases to `B`).
    if (ctx.typeParamMap && ctx.typeParamMap.size > 0 && nonNullish.length >= 2) {
      const lowered = nonNullish.map(a =>
        "syntheticBool" in a ? ({ kind: "bool" } as Ty) : eraseGenericTy(lowerTypeNode(a.node, ctx, subst), ctx.typeParamMap!),
      );
      if (lowered.every(t => tyEqual(t, lowered[0]))) {
        return wrapNullability(lowered[0], hasNull, hasUndef);
      }
    }

    if (nonNullish.length === 1) {
      const sole = nonNullish[0];
      const inner: Ty = "syntheticBool" in sole ? { kind: "bool" } : lowerTypeNode(sole.node, ctx, subst);
      return wrapNullability(inner, hasNull, hasUndef);
    }

    // Multi-member union with a nullish arm (`A | B | undefined`).
    if (hasNull || hasUndef) {
      const restText = nonNullish
        .map(a => ("syntheticBool" in a ? "boolean" : eraseTypeText(a.node.getText(), ctx.typeParamMap)))
        .join(" | ");
      return wrapNullability({ kind: "user", name: restText }, hasNull, hasUndef);
    }
    return { kind: "user", name: eraseTypeText(tn.getText(), ctx.typeParamMap) };
  }

  if (Node.isArrayTypeNode(tn)) {
    return { kind: "array", elem: lowerTypeNode(tn.getElementTypeNode(), ctx, subst) };
  }
  if (Node.isTupleTypeNode(tn)) {
    const elems = tn.getElements().map(e => {
      if (e.getKind() === SyntaxKind.RestType) {
        throw new Error(`Variadic/rest tuple type '${tn.getText()}' is not supported`);
      }
      if (Node.isNamedTupleMember(e)) {
        if (e.getDotDotDotToken()) {
          throw new Error(`Variadic/rest tuple type '${tn.getText()}' is not supported`);
        }
        const ty = lowerTypeNode(e.getTypeNode(), ctx, subst);
        return e.hasQuestionToken() ? wrapNullability(ty, false, true) : ty;
      }
      if (e.getKind() === SyntaxKind.OptionalType) {
        const inner = e.getFirstChild();
        const ty: Ty = inner ? lowerTypeNode(inner as TypeNode, ctx, subst) : { kind: "unknown" };
        return wrapNullability(ty, false, true);
      }
      return lowerTypeNode(e, ctx, subst);
    });
    return tupleTyFromElems(elems);
  }
  if (Node.isFunctionTypeNode(tn)) {
    const params = tn.getParameters().map(p => {
      const ptn = p.getTypeNode();
      const ty: Ty = ptn ? lowerTypeNode(ptn, ctx, subst) : { kind: "unknown" };
      return p.hasQuestionToken() ? wrapNullability(ty, false, true) : ty;
    });
    const rtn = tn.getReturnTypeNode();
    const result: Ty = rtn ? lowerTypeNode(rtn, ctx, subst) : { kind: "void" };
    return { kind: "fn", params, result };
  }
  if (Node.isLiteralTypeNode(tn)) {
    const lit = tn.getLiteral();
    const lk = lit.getKind();
    if (lk === SyntaxKind.NullKeyword) return { kind: "null" };
    if (lk === SyntaxKind.TrueKeyword || lk === SyntaxKind.FalseKeyword) return { kind: "bool" };
    if (lk === SyntaxKind.NumericLiteral) return { kind: "int" };
    if (lk === SyntaxKind.BigIntLiteral) return { kind: "int", big: true };
    if (Node.isPrefixUnaryExpression(lit) && lit.getOperand().getKind() === SyntaxKind.NumericLiteral) {
      return { kind: "int" };
    }
    if (Node.isPrefixUnaryExpression(lit) && lit.getOperand().getKind() === SyntaxKind.BigIntLiteral) {
      return { kind: "int", big: true };
    }
  }
  switch (tn.getKind()) {
    case SyntaxKind.NumberKeyword: return { kind: "int" };
    case SyntaxKind.BigIntKeyword: return { kind: "int", big: true };
    case SyntaxKind.BooleanKeyword: return { kind: "bool" };
    case SyntaxKind.StringKeyword: return { kind: "string" };
    case SyntaxKind.NullKeyword: return { kind: "null" };
    case SyntaxKind.VoidKeyword:
    case SyntaxKind.UndefinedKeyword: return { kind: "void" };
    case SyntaxKind.UnknownKeyword:
    case SyntaxKind.AnyKeyword: return { kind: "unknown" };
  }
  if (Node.isTypeReference(tn)) {
    const typeName = tn.getTypeName();
    const rawName = typeName.getText();
    const args = tn.getTypeArguments();
    if (args.length === 0) {
      const bound = subst?.get(rawName);
      if (bound) return lowerTypeNode(bound.node, ctx, bound.subst);
      const erased = ctx.typeParamMap?.get(rawName);
      if (erased) return erased.ty;
      if (rawName === "nat") return { kind: "nat" };
      if (rawName === "real") return { kind: "real" };
      if (rawName === "int") return { kind: "int" };
    }
    const sym = resolveTypeRefSymbol(tn, ctx);
    const target = unwrapAliasSymbol(sym);
    const loweredArgs = args.map(a => lowerTypeNode(a, ctx, subst));
    // Gate builtin collection lowering on genuine default-lib provenance when a
    // symbol has a non-default-lib declaration so local or imported aliases
    // named `Array`/`Set`/`Map`/`Record` cannot be misclassified as builtin
    // collections. Unbound or declaration-less globals (e.g. `Set<string>` in an
    // ES5 scratch Project without ES2015 lib) still lower as builtins.
    const canLowerBuiltin = !target || target.getDeclarations().length === 0 || isDefaultLibSymbol(target);
    if (canLowerBuiltin) {
      const builtinName = target ? target.getName() : rawName;
      const builtin = lowerBuiltinCollection(builtinName, loweredArgs);
      if (builtin) return builtin;
    }
    if (sym) {
      const resolvedName = resolveSymbolName(sym, ctx);
      if (Node.isIdentifier(typeName)) {
        if (args.length > 0) {
          const argText = args.map(a => eraseTypeText(a.getText(), ctx.typeParamMap)).join(", ");
          return { kind: "user", name: `${resolvedName}<${argText}>` };
        }
        return { kind: "user", name: resolvedName };
      }
    }
    return { kind: "user", name: eraseTypeText(tn.getText(), ctx.typeParamMap) };
  }
  return { kind: "user", name: eraseTypeText(tn.getText(), ctx.typeParamMap) };
}

const PLAIN_USER_TYPE_RE = /^[A-Za-z_$][\w$.]*$/;

/** Extract the instantiated element `Ty` of a `new Set<...>(...)` constructor.
 *  When the checker's instantiated type is a union containing `null` or
 *  `undefined`, expand through type aliases (including generic aliases like
 *  `type Maybe<T> = T | undefined` and indirect sentinel aliases like
 *  `type N = null; type U = undefined; type M = string | N | U`) so the
 *  resolver sees the true `Option<T>` / `Nullish<T>` storage type. Computed
 *  syntactic type forms like `keyof Row` or `Exclude<...>` also fall back to
 *  the resolved checker type. */
export function extractSetElemTy(
  checkerType: Type,
  typeNode?: TypeNode,
  ctx: ExtractTypeCtx = EMPTY_CTX,
): Ty {
  const syntactic = typeNode ? extractTyFromNode(typeNode, checkerType, ctx) : undefined;
  const isPlainInner = (t: Ty) => t.kind !== "user" || PLAIN_USER_TYPE_RE.test(t.name);
  if (checkerType.isUnion()) {
    const unionTypes = checkerType.getUnionTypes();
    const hasNull = unionTypes.some(t => t.isNull());
    const hasUndef = unionTypes.some(t => t.isUndefined());
    if (hasNull || hasUndef) {
      if (
        syntactic &&
        ((hasNull && hasUndef && syntactic.kind === "nullish") ||
          (hasNull !== hasUndef && syntactic.kind === "optional" && optAbsent(syntactic) === (hasNull ? "null" : "undefined"))) &&
        isPlainInner(syntactic.inner)
      ) {
        return syntactic;
      }
      const nonNullish = unionTypes.filter(t => !t.isNull() && !t.isUndefined());
      if (nonNullish.length === 0) {
        return hasNull && hasUndef ? { kind: "nullish", inner: { kind: "void" } }
          : hasNull ? { kind: "null" } : { kind: "void" };
      }
      const inner = checkerType.getNonNullableType();
      const innerTy = lowerCheckerType(inner, ctx, new Set());
      const lowered = wrapNullability(innerTy, hasNull, hasUndef);
      return ctx.typeParamMap && ctx.typeParamMap.size > 0
        ? eraseGenericTy(lowered, ctx.typeParamMap)
        : lowered;
    }
  }
  if (syntactic) {
    if (syntactic.kind === "user") {
      if (checkerType.isNull()) return { kind: "null" };
      if (checkerType.isUndefined()) return { kind: "void" };
      if (checkerType.isUnknown() || checkerType.isAny()) return { kind: "unknown" };
      if (!PLAIN_USER_TYPE_RE.test(syntactic.name)) {
        return extractTy(checkerType, undefined, ctx);
      }
    }
    if ((syntactic.kind === "optional" || syntactic.kind === "nullish") && !isPlainInner(syntactic.inner)) {
      const innerTy = extractTy(checkerType, undefined, ctx);
      return syntactic.kind === "nullish"
        ? { kind: "nullish", inner: innerTy }
        : { ...syntactic, inner: innerTy };
    }
    return syntactic;
  }
  return extractTy(checkerType, undefined, ctx);
}

/** Extract a canonical `Ty` directly from a ts-morph `Type`, optionally using a
 *  syntactic `TypeNode` when available so non-strict nullability, type aliases,
 *  and inline string-literal unions are preserved. */
export function extractTy(
  type: Type,
  typeNode?: TypeNode,
  ctx: ExtractTypeCtx = EMPTY_CTX,
): Ty {
  if (typeNode) return extractTyFromNode(typeNode, type, ctx);
  const ty = lowerCheckerType(type, ctx, new Set());
  return ctx.typeParamMap && ctx.typeParamMap.size > 0
    ? eraseGenericTy(ty, ctx.typeParamMap)
    : ty;
}

function lowerCheckerType(type: Type, ctx: ExtractTypeCtx, visited: Set<Type>): Ty {
  if (ctx.isConstEnum?.(type)) return { kind: "int" };
  if (type.isUndefined()) return { kind: "void" };
  if (type.isNull()) return { kind: "null" };
  if (type.isNumber() || type.isNumberLiteral()) return { kind: "int" };
  if (type.isBigInt() || type.isBigIntLiteral()) return { kind: "int", big: true };
  if (type.isString() || type.isStringLiteral()) return { kind: "string" };
  if (type.isBoolean() || type.isBooleanLiteral()) return { kind: "bool" };

  // Named type alias — MUST run before `isAny()`/`isUnknown()` because
  // TypeScript represents unresolved imported types (e.g. `import type { Foo }`
  // shadowed by `//@ declare-type Foo`) as `isAny() === true` with `aliasSym`
  // carrying the imported name, and MUST check built-in collection aliases
  // (`Record<K, V>`) before returning `{ kind: "user" }`.
  const aliasSym = type.getAliasSymbol();
  if (aliasSym) {
    const aliasTarget = unwrapAliasSymbol(aliasSym);
    const args = type.getAliasTypeArguments();
    if (args.length > 0) {
      if (visited.has(type)) return { kind: "user", name: resolveSymbolName(aliasSym, ctx) };
      const nextVisited = new Set(visited);
      nextVisited.add(type);
      const loweredArgs = args.map(t => lowerCheckerType(t, ctx, nextVisited));
      if (aliasTarget && isDefaultLibSymbol(aliasTarget)) {
        const builtin = lowerBuiltinCollection(aliasTarget.getName(), loweredArgs);
        if (builtin) return builtin;
      }
      const name = resolveSymbolName(aliasSym, ctx);
      return { kind: "user", name: `${name}<${args.map(t => typeToTsString(t, ctx)).join(", ")}>` };
    }
    return { kind: "user", name: resolveSymbolName(aliasSym, ctx) };
  }

  if (type.isUnion()) {
    const unionTypes = type.getUnionTypes();
    const hasNull = unionTypes.some(t => t.isNull());
    const hasUndef = unionTypes.some(t => t.isUndefined());

    // Preserve a named inner union alias under `| null` / `| undefined`
    // (e.g. `Priority | undefined` where `type Priority = "low" | "high"`).
    if (hasNull || hasUndef) {
      const inner = type.getNonNullableType();
      if (inner.isUnion() && inner.getAliasSymbol()) {
        return wrapNullability(lowerCheckerType(inner, ctx, visited), hasNull, hasUndef);
      }
    }

    // `T[] | U` synthesis: exactly two members, one array, the other not
    // array/undefined/null.
    const synthName = trySynthArrayUnionFromTypes(unionTypes, ctx, visited);
    if (synthName) return { kind: "user", name: synthName };

    const nonNullish = unionTypes.filter(t => !t.isNull() && !t.isUndefined());
    if (nonNullish.length === 0) {
      if (hasNull && hasUndef) return { kind: "nullish", inner: { kind: "void" } };
      if (hasNull) return { kind: "null" };
      return { kind: "void" };
    }

    // Boolean literal union (`false | true`, possibly with null/undefined).
    if (nonNullish.every(t => t.isBoolean() || t.isBooleanLiteral())) {
      return wrapNullability({ kind: "bool" }, hasNull, hasUndef);
    }

    // Numeric literal / const-enum union (e.g. `0 | 1 | 2`).
    if (nonNullish.every(t => t.isNumber() || t.isNumberLiteral() || !!ctx.isConstEnum?.(t))) {
      return wrapNullability({ kind: "int" }, hasNull, hasUndef);
    }

    // BigInt literal union.
    if (nonNullish.every(t => t.isBigInt() || t.isBigIntLiteral())) {
      return wrapNullability({ kind: "int", big: true }, hasNull, hasUndef);
    }

    // Inline string-literal union (`"a" | "b"`): preserve literal values so
    // record indexing (`rec[k]`) works on checker-resolved indexed access types too.
    if (nonNullish.length >= 2 && nonNullish.every(t => t.isStringLiteral())) {
      const values = nonNullish.map(t => String(t.getLiteralValue()));
      return wrapNullability({ kind: "string", values }, hasNull, hasUndef);
    }

    // Mixed string + string literals (`string | "a"` -> `string`).
    if (nonNullish.every(t => t.isString() || t.isStringLiteral())) {
      return wrapNullability({ kind: "string" }, hasNull, hasUndef);
    }

    // Single remaining real arm (or all arms lower to the same Ty).
    const loweredArms = nonNullish.map(t => lowerCheckerType(t, ctx, visited));
    if (loweredArms.every(t => tyEqual(t, loweredArms[0]))) {
      return wrapNullability(loweredArms[0], hasNull, hasUndef);
    }

    // Multi-member unmodelable union -> opaque type, preserving outer null/undefined.
    const realNames = [...new Set(nonNullish.map(t => typeToTsString(t, ctx)))]
      .filter(p => p !== "undefined" && p !== "null");
    const opaqueName = registerSynthOpaque(realNames, ctx.synthArrayUnions);
    return wrapNullability({ kind: "user", name: opaqueName }, hasNull, hasUndef);
  }

  // Tuples BEFORE arrays (tuples are assignable to Array in TS).
  if (type.isTuple()) {
    if (isVariadicOrRestTuple(type)) {
      throw new Error(`Variadic/rest tuple type '${type.getText()}' is not supported`);
    }
    if (visited.has(type)) return { kind: "unknown" };
    const nextVisited = new Set(visited);
    nextVisited.add(type);
    const elems = type.getTupleElements().map(t => lowerCheckerType(t, ctx, nextVisited));
    return tupleTyFromElems(elems);
  }

  if (isBuiltinArrayType(type)) {
    if (visited.has(type)) return { kind: "unknown" };
    const nextVisited = new Set(visited);
    nextVisited.add(type);
    const elem = type.getArrayElementTypeOrThrow();
    return { kind: "array", elem: lowerCheckerType(elem, ctx, nextVisited) };
  }

  // Anonymous single-signature pure callable type `(a: T, b: U) => R` (no
  // properties, not a named interface). Named callable interfaces (`interface
  // Fix { (x: Fix): void }`) and overloaded callables (`callSigs.length > 1`,
  // which cannot be modeled as one `(P) -> R` without silently dropping
  // overload return types) fall through so verification fails closed.
  const callSigs = type.getCallSignatures();
  if (callSigs.some(isAssertionSignature)) {
    throw new Error(`Assertion function type '${type.getText()}' is not supported`);
  }
  if (!type.isInterface() && callSigs.length === 1 && type.getProperties().length === 0) {
    if (visited.has(type)) return { kind: "unknown" };
    const nextVisited = new Set(visited);
    nextVisited.add(type);
    const sig = callSigs[0];
    const params = sig.getParameters().map(p => {
      const decl = p.getValueDeclaration();
      const pt = decl ? p.getTypeAtLocation(decl) : p.getDeclaredType();
      return lowerCheckerType(pt, ctx, nextVisited);
    });
    const result = lowerCheckerType(sig.getReturnType(), ctx, nextVisited);
    return { kind: "fn", params, result };
  }

  const symbol = type.getSymbol();

  if (symbol) {
    const symTarget = unwrapAliasSymbol(symbol);
    // Recover collapsed single-variant union alias via property fingerprint.
    const rawName = (symTarget ?? symbol).getName();
    if (rawName === "__type" && ctx.collapsedUnionMap && ctx.collapsedUnionMap.size > 0) {
      const props = type.getProperties().map(p => p.getName()).sort().join(",");
      const alias = ctx.collapsedUnionMap.get(props);
      if (alias) return { kind: "user", name: alias };
    }
    const typeArgs = type.getTypeArguments();
    if (typeArgs.length > 0) {
      if (visited.has(type)) return { kind: "user", name: resolveSymbolName(symbol, ctx) };
      const nextVisited = new Set(visited);
      nextVisited.add(type);
      const loweredArgs = typeArgs.map(t => lowerCheckerType(t, ctx, nextVisited));
      if (symTarget && isDefaultLibSymbol(symTarget)) {
        const builtin = lowerBuiltinCollection(symTarget.getName(), loweredArgs);
        if (builtin) return builtin;
      }
      const name = resolveSymbolName(symbol, ctx);
      return { kind: "user", name: `${name}<${typeArgs.map(t => typeToTsString(t, ctx)).join(", ")}>` };
    }
    return { kind: "user", name: resolveSymbolName(symbol, ctx) };
  }

  if (type.isVoid()) return { kind: "void" };
  if (type.isAny() || type.isUnknown()) return { kind: "unknown" };

  const text = type.getText();
  if (text === "void" || text === "undefined") return { kind: "void" };
  if (text === "null") return { kind: "null" };
  if (text === "any" || text === "unknown") return { kind: "unknown" };
  return { kind: "user", name: text };
}
