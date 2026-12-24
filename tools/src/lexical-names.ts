import { Node, SyntaxKind, ts, type Identifier, type Symbol } from "ts-morph";
import { reserveName } from "./names.js";
import { renameSpecVariables } from "./specparser.js";

function functionLike(node: Node) {
  return Node.isFunctionDeclaration(node) || Node.isMethodDeclaration(node)
    || Node.isArrowFunction(node) || Node.isFunctionExpression(node);
}

function scopeOf(node: Node): Node {
  return node.getFirstAncestor(n => Node.isBlock(n) || Node.isCaseBlock(n)
    || Node.isForStatement(n) || Node.isForOfStatement(n) || Node.isForInStatement(n)
    || functionLike(n)) ?? node.getSourceFile();
}

function bindings(node: Node): Identifier[] {
  if (Node.isIdentifier(node)) return [node];
  if (Node.isObjectBindingPattern(node) || Node.isArrayBindingPattern(node)) {
    return node.getElements().flatMap(e => Node.isBindingElement(e) ? bindings(e.getNameNode()) : []);
  }
  return [];
}

/** `recv.method(callback)`: backends may emit the receiver inside the scope
 *  of the callback's parameter (a comprehension), so the parameter must not
 *  share a name with anything the receiver mentions, library globals included. */
function receiverMentions(callback: Node, name: string): boolean {
  const call = callback.getParent();
  if (!Node.isCallExpression(call) || !call.getArguments().includes(callback)) return false;
  const callee = call.getExpression();
  if (!Node.isPropertyAccessExpression(callee)) return false;
  const receiver = callee.getExpression();
  return [receiver, ...receiver.getDescendantsOfKind(SyntaxKind.Identifier)]
    .some(n => Node.isIdentifier(n) && n.getText() === name);
}

function valueSymbol(node: Identifier): Symbol | undefined {
  const parent = node.getParent();
  return Node.isShorthandPropertyAssignment(parent) ? parent.getValueSymbol() : node.getSymbol();
}

/** Bare blocks and counting-for initializers lose their braces in extraction.
 *  Branch blocks keep separate arms but can absorb their parent's continuation.
 *  `mayCapture` marks a scope that can therefore reach names outside the
 *  function. Loop and lambda scopes remain barriers; siblings there need no
 *  rename, but a binding that shadows an enclosing one always gets one. */
function loweredScope(decl: Node): { scope: Node; mayCapture: boolean } {
  let scope = scopeOf(decl);
  let mayCapture = Node.isForStatement(scope) || Node.isCaseBlock(scope);
  if (Node.isForStatement(scope)) scope = scopeOf(scope);
  while (Node.isBlock(scope) && Node.isBlock(scope.getParent())) {
    mayCapture = true;
    scope = scope.getParentOrThrow();
  }
  const parent = scope.getParent();
  if (parent && (Node.isIfStatement(parent) || Node.isCaseClause(parent) || Node.isDefaultClause(parent))) mayCapture = true;
  return { scope, mayCapture };
}

/** After extraction no binding in a function shadows another: a local, loop
 *  variable, or callback parameter that reuses an enclosing name is renamed.
 *  Later passes may therefore identify a variable by its name alone.
 *  Allocate before extracting any expressions, without mutating the TS tree.
 *  Unambiguous locals and public parameter names keep their existing spelling. */
export class LexicalNames {
  private readonly renamed = new Map<ts.Symbol, string>();
  private readonly used = new Set<string>();
  private readonly sourceNames: Set<string>;
  private readonly outer: Set<string>;
  private readonly moduleNames: Set<string>;
  private readonly loopCounters: Set<string>;
  private readonly taken: Set<string>;
  private ghosts = new Map<string, { name: string; scope: Node; pos: number }>();
  private readonly aliases = new Map<string, string[]>();

  constructor(root: Node) {
    this.sourceNames = new Set(root.getDescendantsOfKind(SyntaxKind.Identifier).map(i => i.getText()));
    // Include spec-only identifiers, including quantifier and ghost binders.
    // A fresh source name must not capture one when annotations are rewritten.
    const specNames = (root.getFullText().match(/\/\/@[^\r\n]*/g) ?? [])
      .flatMap(comment => comment.match(/[A-Za-z_]\w*/g) ?? []);
    // Names bound outside the function. Include value-space import aliases
    // (`SymbolFlags.Alias` is excluded from `SymbolFlags.Value`), while skipping
    // type-only imports. A scope that keeps its braces cannot capture a library
    // global, so only this file's own declarations count there.
    const outer = new Set<string>(), moduleNames = new Set<string>();
    const file = root.getSourceFile();
    for (const symbol of root.getSymbolsInScope(ts.SymbolFlags.Value | ts.SymbolFlags.Alias)) {
      const declarations = symbol.getDeclarations();
      if (declarations.some(d => d.getAncestors().includes(root))) continue;
      if (symbol.getFlags() & ts.SymbolFlags.Alias) {
        const aliased = symbol.getAliasedSymbol();
        if (aliased && !(aliased.getFlags() & ts.SymbolFlags.Value)) continue;
      }
      outer.add(symbol.getName());
      if (declarations.some(d => d.getSourceFile() === file)) moduleNames.add(symbol.getName());
    }
    this.outer = outer;
    this.moduleNames = moduleNames;
    this.taken = new Set([...this.sourceNames, ...specNames, ...outer]);
    const locals: { name: string; scope: Node }[] = [];
    // Prefer enclosing locals even if they occur later in source order. This
    // also preserves the existing names of counters hoisted out of for-loops.
    // Callback parameters are bindings too; the function's own stay public.
    const declarations = [...root.getDescendantsOfKind(SyntaxKind.VariableDeclaration),
      ...root.getDescendantsOfKind(SyntaxKind.Parameter).filter(p => {
        const owner = p.getParent();
        return owner !== root && functionLike(owner);
      })].sort((a, b) =>
      scopeOf(a).getAncestors().length - scopeOf(b).getAncestors().length || a.getStart() - b.getStart());
    for (const decl of declarations) {
      const owner = Node.isParameterDeclaration(decl) ? decl.getParent() : undefined;
      for (const id of bindings(decl.getNameNode())) {
        const name = id.getText();
        const { scope, mayCapture } = loweredScope(decl);
        const parameterClash = decl.getAncestors().some(a => a !== owner && functionLike(a)
          && a.getChildrenOfKind(SyntaxKind.Parameter).some(p => bindings(p.getNameNode()).some(b => b.getText() === name)));
        const symbol = id.getSymbol();
        const localClash = locals.some(l => l.name === name && (l.scope === scope || scope.getAncestors().includes(l.scope)));
        let emitted = name;
        if (symbol && ((mayCapture ? outer : moduleNames).has(name) || parameterClash || localClash
            || (owner && receiverMentions(owner, name)))) {
          const fresh = this.fresh(name);
          emitted = fresh;
          this.renamed.set(symbol.compilerSymbol, fresh);
          this.aliases.set(name, [...this.aliases.get(name) ?? [], fresh]);
        }
        locals.push({ name: emitted, scope });
        this.used.add(name);
      }
    }
    // Reserve loop counters minted for this function's for...of / for...in loops
    // so an earlier block-local ghost (e.g. `//@ ghost let _x_idx = 99`) cannot
    // escape and capture a subsequent loop's invariant or assertion.
    const loopCounters = new Set<string>();
    const loopCounts = new Map<string, number>();
    const loops = [
      ...root.getDescendantsOfKind(SyntaxKind.ForOfStatement),
      ...root.getDescendantsOfKind(SyntaxKind.ForInStatement),
    ].sort((a, b) => a.getStart() - b.getStart());
    for (const loop of loops) {
      const init = loop.getInitializer();
      let head = "_";
      let nameCount = 1;
      if (Node.isVariableDeclarationList(init)) {
        const decl = init.getDeclarations()[0];
        const nameNode = decl?.getNameNode();
        if (nameNode && Node.isArrayBindingPattern(nameNode)) {
          const elems = nameNode.getElements();
          nameCount = elems.length;
          const first = elems[0];
          if (first && Node.isBindingElement(first)) head = this.name(first.getNameNode());
        } else if (nameNode) {
          head = this.name(nameNode);
        }
      }
      if (Node.isForOfStatement(loop)) {
        const expr = loop.getExpression();
        if (Node.isCallExpression(expr) && expr.getArguments().length === 1) {
          const callee = expr.getExpression();
          if (Node.isPropertyAccessExpression(callee) && callee.getExpression().getText() === "Object"
              && callee.getName() === "values" && nameCount === 1) {
            head = "_";
          }
        }
      }
      const count = loopCounts.get(head) ?? 0;
      loopCounts.set(head, count + 1);
      const counter = `_${head}_idx${count === 0 ? "" : count + 1}`;
      loopCounters.add(counter);
      this.taken.add(counter);
    }
    this.loopCounters = loopCounters;
  }

  private fresh(base: string): string {
    let suffix = 2;
    while (this.taken.has(`${base}_${suffix}`)) suffix++;
    const name = `${base}_${suffix}`;
    this.taken.add(name);
    reserveName(name);
    return name;
  }

  name(node: Node): string {
    if (Node.isIdentifier(node)) {
      const symbol = valueSymbol(node);
      return symbol && this.renamed.get(symbol.compilerSymbol) || node.getText();
    }
    // Assignment targets are still strings in Raw IR; rename their root only.
    if (Node.isPropertyAccessExpression(node)) return `${this.name(node.getExpression())}.${node.getName()}`;
    return node.getText();
  }

  /** A local type override follows every renamed binding of that source name. */
  typeNames(name: string): string[] {
    return [name, ...this.aliases.get(name) ?? []];
  }

  withScope<T>(action: () => T): T {
    const outer = this.ghosts;
    this.ghosts = new Map(outer);
    try { return action(); } finally { this.ghosts = outer; }
  }

  ghost(name: string, location: Node, pos: number): string {
    const outerConflict = (loweredScope(location).mayCapture ? this.outer : this.moduleNames).has(name);
    const emitted = this.used.has(name) || this.sourceNames.has(name)
      || this.loopCounters.has(name) || outerConflict ? this.fresh(name) : name;
    this.used.add(name);
    reserveName(emitted);
    this.ghosts.set(name, { name: emitted, scope: scopeOf(location), pos });
    return emitted;
  }

  private visibleGhost(name: string, pos: number, symbol?: Symbol): string | null {
    const ghost = this.ghosts.get(name);
    if (!ghost) return null;
    // A nested source binding shadows an outer ghost in specs. In the same
    // scope, the most recent declaration wins. Runtime reads always use the
    // TS symbol, never this separate ghost environment.
    const shadowed = symbol?.getDeclarations().some(d => {
      const scope = scopeOf(d);
      return scope === ghost.scope ? d.getStart() > ghost.pos && d.getStart() < pos
        : scope.getAncestors().includes(ghost.scope);
    });
    return shadowed ? null : ghost.name;
  }

  /** Emitted name of a visible ghost binding, or null when `name` refers to a
   *  runtime binding (or is undeclared) so `//@ ghost x = ...` cannot mutate
   *  runtime state in the verification model. */
  ghostTarget(name: string, location: Node, pos: number): string | null {
    const symbol = location.getProject().getTypeChecker().resolveName(name, location.getParent(), ts.SymbolFlags.Value, false);
    return this.visibleGhost(name, pos, symbol);
  }

  specName(name: string, location: Node, pos = location.getStart()): string {
    // Leading comments belong to the statement's enclosing scope, including
    // when the statement itself is a block or another loop.
    const checker = location.getProject().getTypeChecker();
    const symbol = checker.resolveName(name, location.getParent(), ts.SymbolFlags.Value, false);
    const ghostName = this.visibleGhost(name, pos, symbol);
    if (ghostName) return ghostName;
    // `_x_idx` is the counter of an enclosing for...of / for...in variable `x`;
    // only rewrite it when `x` actually resolves to an enclosing loop binding.
    const index = /^_(.+)_idx(\d*)$/.exec(name);
    if (index && !this.sourceNames.has(name)) {
      const loopSym = checker.resolveName(index[1], location.getParent(), ts.SymbolFlags.Value, false);
      const inEnclosingLoop = loopSym?.getDeclarations().some(d => {
        const loop = d.getFirstAncestor(n => Node.isForOfStatement(n) || Node.isForInStatement(n));
        if (!loop || !location.getAncestors().includes(loop)) return false;
        const init = loop.getInitializer();
        return d === init || d.getAncestors().includes(init);
      });
      if (inEnclosingLoop && loopSym) {
        const renamed = this.renamed.get(loopSym.compilerSymbol);
        if (renamed) return `_${renamed}_idx${index[2]}`;
      }
    }
    return symbol && this.renamed.get(symbol.compilerSymbol) || name;
  }

  spec(text: string, location: Node, pos?: number): string {
    if (this.renamed.size === 0 && this.ghosts.size === 0) return text;
    return renameSpecVariables(text, name => this.specName(name, location, pos));
  }
}

/** Backend lambdas cannot capture a local that is declared later. Checking
 *  symbols here avoids silently binding the closure to an outer namesake.
 *  Callback parameter defaults have their own initialization model in resolve. */
export function rejectForwardLocalCaptures(arrow: import("ts-morph").ArrowFunction): void {
  const body = arrow.getBody();
  const identifiers = Node.isIdentifier(body) ? [body] : body.getDescendantsOfKind(SyntaxKind.Identifier);
  for (const id of identifiers) {
    if (id.getAncestors().some(n => ts.isTypeNode(n.compilerNode))) continue;
    for (const binding of valueSymbol(id)?.getDeclarations() ?? []) {
      const decl = Node.isVariableDeclaration(binding) ? binding
        : Node.isBindingElement(binding) ? binding.getFirstAncestorByKind(SyntaxKind.VariableDeclaration) : undefined;
      if (!decl || decl.getStart() <= arrow.getStart() || decl.getAncestors().includes(arrow)) continue;
      const list = decl.getParent();
      if (!Node.isVariableDeclarationList(list) || list.getDeclarationKind() === "var") continue;
      if (Node.isSourceFile(scopeOf(decl))) continue;
      throw new Error(`Unsupported forward capture '${id.getText()}' at line ${arrow.getStartLineNumber()}: `
        + `closure captures a local declared later at line ${decl.getStartLineNumber()}`);
    }
  }
}
