/** Static origin resolution, visibility and lexical scopes (4.4; G.2). No execution occurs here. */
import type { SyntaxNode } from './ast.ts';
import { diagnostic, diagnosticReference, linkCause, type Diagnostic } from './diagnostics.ts';
import type { SourceSpan } from './source.ts';
import { suppliedIdentifier, type SourceProcessingResult } from './source-pipeline.ts';
import { interfaceDigest } from './interfaces.ts';
import type { InterfaceBinding, InterfaceEnvironment, ModuleInterface } from './interfaces.ts';
import type { TypeTerm } from './types.ts';
export type BindingCategory = string;
export type BindingSymbol = {
    origin: string;
    name: string;
    category: BindingCategory;
    node?: SyntaxNode;
    source: string;
    scope: LexicalScope;
    owner?: string;
    external?: InterfaceBinding;
    module?: string;
};
export type Access = {
    symbol: BindingSymbol;
    representation: boolean;
    alias?: BindingSymbol;
    view?: InterfaceBinding;
    /** Same original tag across admitted paths. Compare the instantiated
     * signatures together after generic kinds and aliases have been formed. */
    constructorPaths?: Access[];
};
export type Resolution = {
    status: 'resolved' | 'missing' | 'ambiguous';
    access: Access[];
    reason?: string;
};
export type LexicalScope = {
    id: string;
    parent?: LexicalScope;
    module: string;
    source: string;
    node?: SyntaxNode;
    bindings: Map<string, BindingCell>;
    items: SyntaxNode[];
};
type DamagedBinding = {
    span: SourceSpan;
    cause: Diagnostic;
};
/** A source-local occurrence, including its exact submitted source identity. */
function syntaxKey(cause: Diagnostic): string {
    return diagnosticReference(cause);
}
function retainSyntaxCause(d: Diagnostic, damaged: DamagedBinding): void {
    const { cause, span } = damaged, key = syntaxKey(cause);
    if (d.dependencies.includes(key)) return;

    d.related.push({ ...cause.primary, role: 'original syntax failure' },
        { source: cause.primary.source, span, role: 'unavailable declaration header' });
    linkCause(d, cause);
}
type BindingCell = {
    scope: LexicalScope;
    name: string;
    direct: Access[];
    imports: {
        module: string;
        path: string[];
        node: SyntaxNode;
    }[];
    values: Map<string, Access>;
};
type ModuleScope = {
    name: string;
    scope: LexicalScope;
    exports: SyntaxNode[];
    public: Map<string, Access[]>;
    external?: ModuleInterface;
};
export type BoundReference = {
    source: string;
    span: SourceSpan;
    name: string;
    scope: string;
    origins: string[];
    representation: boolean[];
    status: Resolution['status'];
};
export type BindingResult = {
    graph: BindingGraph;
    diagnostics: Diagnostic[];
    references: BoundReference[];
    symbols: BindingSymbol[];
};
const zero: SourceSpan = { start: 0, end: 0, line: 1, column: 0 };
const last = (name: string) => name.split('::').at(-1)!;
const namedDeclarations = new Set(['let', 'fn', 'axis', 'predicate', 'record', 'variant', 'alias', 'operation', 'external', 'operator-declaration', 'group-declaration', 'proof', 'external-evidence', 'relation', 'term', 'condition', 'observation']);
const isType = (s: BindingSymbol) => ['record', 'variant', 'type', 'alias'].includes(s.category);
const accessIdentity = (a: Access) => a.symbol.origin + (a.alias ? '\0alias:' + a.alias.origin : a.view ? '\0view:' + interfaceDigest({ name: '', origin: '', revision: '', bindings: [{ ...a.view, name: '' }] }) : '');
function unique(xs: Access[]): Access[] { const map = new Map<string, Access>(); for (const a of xs) {
    const key = accessIdentity(a), old = map.get(key);
    map.set(key, { ...a, representation: a.representation || !!old?.representation });
} return [...map.values()].sort((a, b) => accessIdentity(a) < accessIdentity(b) ? -1 : accessIdentity(a) > accessIdentity(b) ? 1 : 0); }
function combineConstructorPaths(xs: Access[]): Access[] {
    const paths = unique(xs);
    if (paths.length < 2 || paths[0].symbol.category !== 'constructor' ||
        paths.some(a => a.symbol.origin !== paths[0].symbol.origin)) return paths;
    return [{ ...paths[0], constructorPaths: paths }];
}
const flattened = (items: SyntaxNode[]): SyntaxNode[] => items.flatMap(n => n.kind === 'recursive' ? [n, ...flattened(n.items ?? [])] : [n]);
export class BindingGraph {
    readonly diagnostics: Diagnostic[] = [];
    readonly symbols = new Map<string, BindingSymbol>();
    readonly scopes: LexicalScope[] = [];
    readonly nodeScopes = new Map<SyntaxNode, LexicalScope>();
    readonly declarations = new Map<SyntaxNode, BindingSymbol>();
    readonly references = new Map<SyntaxNode, Resolution>();
    readonly modules = new Map<string, ModuleScope>();
    readonly roots = new Map<SourceProcessingResult, LexicalScope>();
    readonly recursiveGroups = new Map<BindingSymbol, SyntaxNode>();
    readonly callableScopes = new Map<SyntaxNode, LexicalScope>();
    /** Exact generic instantiations supplied by the existing static type checker. */
    readonly callSubstitutions = new WeakMap<SyntaxNode, ReadonlyMap<string, TypeTerm>>();
    /** Checked symbolic applications share the ordinary callable contract path. */
    readonly operatorApplications = new WeakMap<SyntaxNode, SyntaxNode>();
    readonly members = new Map<string, Map<string, BindingSymbol>>();
    readonly referenceRecords: BoundReference[] = [];
    private unavailable = new Map<LexicalScope, Map<string, DamagedBinding[]>>();
    private failedReferences = new Map<SyntaxNode, DamagedBinding[]>();
    private ignored = new Set<SyntaxNode>();
    private cells: BindingCell[] = [];
    private seen = new Set<SyntaxNode>();
    readonly sources: SourceProcessingResult[];
    readonly environment: InterfaceEnvironment;
    constructor(sources: SourceProcessingResult[], environment: InterfaceEnvironment = { modules: [] }) {
        this.sources = sources;
        this.environment = environment;
        this.collectModules();
        this.collectScopes();
        this.solveInterfaces();
        this.validateInterfaces();
        this.resolveReferences();
    }
    private report(node: SyntaxNode | undefined, scope: LexicalScope, code: string, message: string, status: 'established-invalidity' | 'established-ambiguity' | 'unresolved' = 'established-invalidity') {
        const d = diagnostic(scope.source, node?.nameSpan ?? node?.span ?? zero, code, 'binding', status, message);
        this.diagnostics.push(d);
        return d;
    }
    private makeScope(id: string, module: string, source: string, items: SyntaxNode[], parent?: LexicalScope, node?: SyntaxNode): LexicalScope {
        const s: LexicalScope = { id, module, source, items: flattened(items), parent, node, bindings: new Map() };
        this.scopes.push(s);
        return s;
    }
    private cell(scope: LexicalScope, name: string): BindingCell { let c = scope.bindings.get(name); if (!c) {
        c = { scope, name, direct: [], imports: [], values: new Map() };
        scope.bindings.set(name, c);
        this.cells.push(c);
    } return c; }
    private add(scope: LexicalScope, name: string, category: string, node?: SyntaxNode, owner?: string, external?: InterfaceBinding): BindingSymbol {
        const c = this.cell(scope, name), base = external?.origin ?? `${scope.id}::${name}`;
        let origin = base;
        if (this.symbols.has(origin) && !external)
            origin = `${base}#duplicate${c.direct.length}`;
        const symbol: BindingSymbol = { origin, name, category, node, source: scope.source, scope, owner, external };
        if (c.direct.length)
            this.report(node, scope, 'E_DUPLICATE_BINDING', `Independent declarations share ${name} in ${scope.id}`);
        this.symbols.set(origin, symbol);
        if (node)
            this.declarations.set(node, symbol);
        c.direct.push({ symbol, representation: true });
        c.values.set(origin, { symbol, representation: true });
        return symbol;
    }
    private declaration(scope: LexicalScope, n: SyntaxNode): void {
        if (n.kind === 'invalid') {
            const source = this.sources.find(x => x.source === scope.source);
            const ts = source?.tokens.filter(t => t.span.start >= n.span.start && t.span.end <= n.span.end) ?? [];
            // K.4 requires actual keyword tokens, including fixity and "as".
            // An escaped identifier or literal spelling a keyword is not one.
            const [first, second, third, fourth, fifth] = ts;
            if (first?.kind !== 'KEYWORD') return;
            const allowed = scope.node?.kind === 'relation' ? ['term', 'condition', 'observation'] :
                scope.node?.kind === 'local' ? ['let', 'fn', 'predicate', 'proof'] :
                    ['let', 'fn', 'axis', 'predicate', 'record', 'variant', 'alias', 'operation', 'group', 'proof', 'relation', 'operator', 'external', ...(scope.node ? [] : ['module'])];
            if (!allowed.includes(first.value)) return;
            let head = second;
            if (first.value === 'operator') {
                if (second?.kind !== 'KEYWORD' || !['prefix', 'infix', 'postfix'].includes(second.value) ||
                    third?.kind !== 'TEXT' || fourth?.kind !== 'KEYWORD' || fourth.value !== 'as') return;
                head = fifth;
            } else if (first.value === 'external') {
                if (second?.kind !== 'KEYWORD' || !['fn', 'type', 'operation', 'evidence'].includes(second.value)) return;
                head = third;
            }
            const failure = n.syntaxFailureSpan;
            const cause = source?.diagnostics.find(d => d.code === 'E_SYNTAX' && (failure
                ? d.primary.span.start === failure.start && d.primary.span.end === failure.end
                : d.primary.span.start >= n.span.start && d.primary.span.end <= n.span.end));
            if (head?.kind === 'IDENT' && cause) {
                let names = this.unavailable.get(scope);
                if (!names) {
                    names = new Map();
                    this.unavailable.set(scope, names);
                }
                const failures = names.get(head.value) ?? [];
                failures.push({ span: head.span, cause });
                names.set(head.value, failures);
            }
            return;
        }
        if (namedDeclarations.has(n.kind) && n.name) {
            const category = n.kind === 'external' ? n.category === 'type' ? 'type' : n.category! : n.kind;
            this.add(scope, n.name, category, n);
        }
        if (n.kind === 'import') {
            this.ignoreTree(n);
            if (n.category === 'namespace') {
                const name = n.alias ?? last(n.namespace!);
                const symbol: BindingSymbol = { origin: `namespace:${n.namespace}`, name, category: 'namespace', scope, source: scope.source, node: n, module: n.namespace };
                const c = this.cell(scope, name);
                c.direct.push({ symbol, representation: false });
                c.values.set(symbol.origin, { symbol, representation: false });
            }
            else
                for (const entry of n.children?.find(c => c.kind === 'import-list')?.children ?? []) {
                    const name = entry.alias ?? last(entry.name!);
                    this.cell(scope, name).imports.push({ module: n.namespace!, path: entry.name!.split('::'), node: entry });
                }
        }
        if (n.kind === 'export')
            this.ignoreTree(n);
    }
    private ignoreTree(n: SyntaxNode) { this.ignored.add(n); for (const c of n.children ?? [])
        this.ignoreTree(c); }
    private collectModules(): void {
        const sourceIds = new Set<string>();
        for (const source of this.sources) {
            if (sourceIds.has(source.source)) {
                const temp = this.makeScope(`unit:${source.source}`, '', source.source, []);
                this.report(undefined, temp, 'E_DUPLICATE_SOURCE', 'A source identity was supplied twice');
            }
            sourceIds.add(source.source);
            const root = this.makeScope(`unit:${source.source}`, '', source.source, source.items.filter(n => n.kind !== 'module'));
            this.roots.set(source, root);
            for (const n of source.items)
                if (n.kind === 'module') {
                    const s = this.makeScope(`module:${n.name}`, n.name!, source.source, n.items ?? [], undefined, n);
                    if (this.modules.has(n.name!)) {
                        this.report(n, s, 'E_DUPLICATE_MODULE', `Module ${n.name} has more than one definition`);
                        continue;
                    }
                    this.modules.set(n.name!, { name: n.name!, scope: s, exports: s.items.filter(x => x.kind === 'export'), public: new Map() });
                }
        }
        const moduleOrigins = new Map<string, ModuleInterface>();
        // Check the supplied shape at each publication before merging identical
        // origins. Build NFC views for resolution only. The lock and provenance
        // continue to refer to the untouched supplier and its explicit origins.
        const viewsByBinding = new Map<InterfaceBinding, InterfaceBinding>();
        for (const m of this.environment.modules) {
            for (const b of [...m.bindings, ...m.opaqueTypes ?? []]) {
                const invalid = (message: string, unavailable = false) => {
                    this.diagnostics.push(diagnostic('interface:' + m.name, zero, 'E_INTERFACE_FORMATION', 'type',
                        unavailable ? 'unresolved' : 'established-invalidity', b.origin + ': ' + message));
                };
                const record = b.representation === 'record', variant = b.representation === 'variant';
                if ((b.representation !== undefined && b.category !== 'type') ||
                    record !== (b.fields !== undefined) || variant !== (b.constructors !== undefined))
                    invalid('The member map must match the supplied nominal representation');
                const labels = <T>(entries: Record<string, T>): Record<string, T> => {
                    const seen = new Set<string>();
                    return Object.fromEntries(Object.entries(entries).map(([raw, descriptor]) => {
                        const name = suppliedIdentifier(this.sources[0], raw);
                        if (name === undefined) invalid('Member formation needs the source Unicode tables', true);
                        else if (name === null) invalid('Illegal member identifier ' + raw);
                        else if (seen.has(name)) invalid('Duplicate normalised member ' + name);
                        else seen.add(name);
                        return [name ?? raw, descriptor];
                    }));
                };
                const view = b.fields ? { ...b, fields: labels(b.fields) } :
                    b.constructors ? { ...b, constructors: labels(b.constructors) } : b;
                viewsByBinding.set(b, view);
            }
        }
        // An older interface may carry a constructor under a callable signature.
        // Only the exact origin of a declared tag authorises that interpretation.
        const tags = new Map<string, { owner: string; tag: string }>();
        for (const b of viewsByBinding.values())
                if (b.representation === 'variant')
                    for (const tag of Object.keys(b.constructors ?? {}))
                        tags.set(b.origin + '::' + tag, { owner: b.origin, tag });
        const views: {
            binding: InterfaceBinding;
            module: ModuleScope;
        }[] = [];
        for (const m of [...this.environment.modules].sort((a, b) => a.name < b.name ? -1 : a.name > b.name ? 1 : 0)) {
            const s = this.makeScope(`interface:${m.origin}@${m.revision}`, m.name, `interface:${m.name}`, []);
            if (this.modules.has(m.name)) {
                this.report(undefined, s, 'E_DUPLICATE_MODULE', `Interface ${m.name} conflicts with another module definition`);
                continue;
            }
            const previous = moduleOrigins.get(m.origin);
            if (!m.origin || !m.revision || previous)
                this.report(undefined, s, 'E_DEPENDENCY_ORIGIN', `Conflicting or missing module origin/revision ${m.origin}@${m.revision}`);
            else
                moduleOrigins.set(m.origin, m);
            const lock = this.environment.lock?.[m.name];
            if (!lock || lock.origin !== m.origin || lock.revision !== m.revision || lock.sha256 !== interfaceDigest(m))
                this.report(undefined, s, 'E_DEPENDENCY_LOCK', `Interface ${m.name} disagrees with the supplied dependency lock`);
            const module: ModuleScope = { name: m.name, scope: s, exports: [], public: new Map(), external: m };
            this.modules.set(m.name, module);
            const published = new Set<string>();
            // One definition per original origin. Publication paths contribute their legitimate
            // representation views, not a new declaration. Compare complete descriptions.
            const admit = (b: InterfaceBinding, visible: boolean) => {
                const compare = (x: InterfaceBinding, representation: boolean) => {
                    const { name: _publishedName, representation: view, fields, constructors, ...signature } = x;
                    return interfaceDigest({ name: '', origin: '', revision: '', bindings: [{ ...signature, name: '', ...(representation ? { representation: view, fields, constructors } : {}) }] });
                };
                let symbol = this.symbols.get(b.origin);
                const exposed = b.representation === 'record' || b.representation === 'variant';
                if (!b.origin)
                    this.report(undefined, s, 'E_INTERFACE_ORIGIN', 'A published binding needs an exact origin');
                if (symbol) {
                    const prior = symbol.external;
                    const priorExposed = prior?.representation === 'record' || prior?.representation === 'variant';
                    if (!prior || compare(prior, false) !== compare(b, false) || (priorExposed && exposed && compare(prior, true) !== compare(b, true))) {
                        this.report(undefined, s, 'E_INTERFACE_ORIGIN', `Conflicting descriptions of interface origin ${b.origin}`);
                        return;
                    }
                    if (exposed && !priorExposed)
                        symbol.external = b;
                }
                else {
                    symbol = { origin: b.origin, name: b.name, category: b.category, scope: s, source: s.source, external: b };
                    this.symbols.set(b.origin, symbol);
                }
                if (visible) {
                    if (published.has(b.name)) {
                        this.report(undefined, s, 'E_EXPORT_DUPLICATE', `Duplicate published name ${b.name}`);
                        return;
                    }
                    published.add(b.name);
                    const access = { symbol, representation: exposed };
                    this.cell(s, b.name).direct.push(access);
                    this.cell(s, b.name).values.set(accessIdentity(access), access);
                    module.public.set(b.name, [access]);
                }
                if (b.constructors && exposed) {
                    const members = this.members.get(symbol.origin) ?? new Map<string, BindingSymbol>();
                    this.members.set(symbol.origin, members);
                    for (const tag of Object.keys(b.constructors)) {
                        const origin = `${symbol.origin}::${tag}`;
                        if (!members.has(tag)) {
                            const member: BindingSymbol = { origin, name: tag, category: 'constructor', scope: s, source: s.source, owner: symbol.origin };
                            members.set(tag, member);
                            this.symbols.set(origin, member);
                        }
                    }
                }
            };
            for (const b of m.opaqueTypes ?? [])
                admit(viewsByBinding.get(b)!, false);
            for (const raw of m.bindings) {
                const b = viewsByBinding.get(raw)!;
                const tag = tags.get(b.origin);
                if (b.category === 'constructor') views.push({ binding: b, module });
                else if (tag && b.category === 'fn' && b.type?.tag === 'callable') {
                    const result = b.type.result;
                    const args = result.tag === 'apply' ? result.arguments : [];
                    views.push({ binding: { ...b, category: 'constructor',
                        constructorView: b.constructorView ?? { ...tag, arguments: args } }, module });
                } else if (tag) {
                    this.report(undefined, s, 'E_INTERFACE_CONSTRUCTOR', 'A constructor origin cannot publish a different binding category');
                } else admit(b, true);
            }
        }
        for (const { binding: b, module } of views) {
            const v = b.constructorView, owner = v && this.symbols.get(v.owner), member = v && this.members.get(v.owner)?.get(v.tag);
            if (!v || !owner || owner.external?.representation !== 'variant' || !member || b.origin !== member.origin) {
                this.report(undefined, module.scope, 'E_INTERFACE_CONSTRUCTOR', 'Supplied constructor view has no exact admitted owner and tag');
                continue;
            }
            if (module.public.has(b.name)) {
                this.report(undefined, module.scope, 'E_EXPORT_DUPLICATE', `Duplicate published name ${b.name}`);
                continue;
            }
            const access: Access = { symbol: member, representation: true, view: b };
            this.cell(module.scope, b.name).direct.push(access);
            this.cell(module.scope, b.name).values.set(accessIdentity(access), access);
            module.public.set(b.name, [access]);
        }
        for (const name of Object.keys(this.environment.lock ?? {}))
            if (!this.environment.modules.some(m => m.name === name)) {
                const scope = this.makeScope('lock:' + name, '', 'dependency-lock', []);
                this.report(undefined, scope, 'E_DEPENDENCY_LOCK', `Locked dependency ${name} is unavailable`, 'unresolved');
            }
        for (const root of this.roots.values())
            for (const n of root.items)
                this.declaration(root, n);
        for (const module of this.modules.values())
            if (!module.external)
                for (const n of module.scope.items)
                    this.declaration(module.scope, n);
    }
    private collectScopes(): void {
        for (const source of this.sources) {
            const root = this.roots.get(source)!;
            for (const n of source.items) {
                if (n.kind === 'module') {
                    const scope = this.modules.get(n.name!)?.scope;
                    if (scope?.node !== n)
                        continue;
                    this.nodeScopes.set(n, scope);
                    for (const c of n.children ?? [])
                        if (c.kind === 'reference')
                            this.ignoreTree(c);
                    for (const child of n.items ?? [])
                        this.assign(child, scope, `module:${n.name}`);
                }
                else
                    this.assign(n, root, `${root.id}/${n.kind}:${n.name ?? ''}`);
            }
        }
    }
    private assign(n: SyntaxNode, parent: LexicalScope, path: string): void {
        if (this.seen.has(n))
            return;
        this.seen.add(n);
        let scope = parent;
        const declaration = this.declarations.get(n);
        const owner = declaration?.origin ?? path;
        if (n.kind === 'recursive') {
            for (const item of flattened(n.items ?? [])) {
                const s = this.declarations.get(item);
                if (s)
                    this.recursiveGroups.set(s, n);
            }
        }
        else if (n.kind === 'local') {
            scope = this.makeScope(`${path}/local`, parent.module, parent.source, n.items ?? [], parent, n);
            for (const item of scope.items)
                this.declaration(scope, item);
        }
        else if (['fn', 'predicate', 'operation', 'lambda', 'operator-declaration', 'proof', 'external-evidence', 'callable-descriptor', 'external', 'record', 'variant', 'alias', 'relation'].includes(n.kind)) {
            scope = this.makeScope(`${owner}/signature`, parent.module, parent.source, [], parent, n);
            this.callableScopes.set(n, scope);
            for (const g of n.genericParameters ?? [])
                this.add(scope, g.name!, 'generic', g, owner);
            for (const p of n.parameters ?? [])
                if (p.kind === 'parameter')
                    this.add(scope, p.name!, 'parameter', p, owner);
            if (n.kind === 'proof' || n.kind === 'external-evidence')
                for (const c of n.children ?? []) {
                    if (c.kind === 'proof-assumptions')
                        for (const a of c.children ?? [])
                            this.add(scope, a.name!, 'assumption', a, owner);
                    else if (c.kind === 'evidence-step')
                        this.add(scope, c.name!, 'evidence', c, owner);
                }
            if (n.kind === 'relation')
                for (const c of n.children ?? []) {
                    if (['term', 'condition', 'observation'].includes(c.kind) && c.name)
                        this.add(scope, c.name, c.kind, c, owner);
                    else if (c.kind === 'invalid')
                        this.declaration(scope, c);
                }
            if (n.kind === 'record' || n.kind === 'variant') {
                const members = new Map<string, BindingSymbol>();
                this.members.set(owner, members);
                const list = n.children?.find(c => c.kind === (n.kind === 'record' ? 'field-list' : 'constructor-list'));
                for (const member of list?.children ?? []) {
                    if (members.has(member.name!))
                        this.report(member, scope, 'E_DUPLICATE_MEMBER', `Repeated ${member.name} in ${n.name}`);
                    const s: BindingSymbol = { origin: `${owner}::${member.name}`, name: member.name!, category: member.kind, scope, source: scope.source, node: member, owner };
                    members.set(s.name, s);
                    this.symbols.set(s.origin, s);
                    this.declarations.set(member, s);
                }
            }
        }
        else if (n.kind === 'constructor') {
            scope = this.makeScope(`${owner}/payload`, parent.module, parent.source, [], parent, n);
            for (const p of n.parameters ?? []) {
                if (parent.bindings.get(p.name!)?.direct.some(a => a.symbol.category === 'generic'))
                    this.report(p, scope, 'E_DUPLICATE_BINDING', `Constructor parameter ${p.name} collides with its inherited generic binder`);
                this.add(scope, p.name!, 'parameter', p, owner);
            }
            this.callableScopes.set(n, scope);
        }
        else if (n.kind === 'match-arm') {
            scope = this.makeScope(`${path}/arm`, parent.module, parent.source, [], parent, n);
            for (const p of n.children?.find(c => c.kind === 'pattern-bindings')?.children ?? [])
                if (p.name !== '_' || p.escaped)
                    this.add(scope, p.name!, 'pattern', p, owner);
        }
        this.nodeScopes.set(n, scope);
        if (n.kind === 'quantifier') {
            const [binder, domain, body] = n.children!;
            this.assign(domain, parent, `${path}/domain`);
            const inner = this.makeScope(`${path}/quantifier`, parent.module, parent.source, [], parent, n);
            this.add(inner, binder.name!, 'quantified', binder, owner);
            this.nodeScopes.set(binder, inner);
            this.assign(body, inner, `${path}/quantified-body`);
            return;
        }
        for (const [i, c] of (n.children ?? []).entries()) {
            // Declaration names give stable paths under independent declaration permutations.
            const role = c.name && (namedDeclarations.has(c.kind) || ['field-initialiser', 'constructor', 'field', 'generic-parameter', 'parameter'].includes(c.kind)) ? `${c.kind}:${c.name}` : `${c.kind}:${i}`;
            this.assign(c, scope, `${owner}/${role}`);
        }
    }
    private accessKey(a: Access[]) { return unique(a).map(x => accessIdentity(x) + ':' + Number(x.representation)).join('\0'); }
    private publicPath(moduleName: string, parts: string[]): Access[] {
        const m = this.modules.get(moduleName);
        if (!m || !parts.length)
            return [];
        return this.follow(m.public.get(parts[0]) ?? [], parts.slice(1));
    }
    // The least closure can also acquire a full owner through another
    // expressly admitted alias in the defining scope. Record only grounded
    // (alias, owner) facts. Alias cycles alone contribute no representation.
    private readonly representedAliases = new Map<string, Set<string>>();
    private aliasOwner(s: BindingSymbol, visited: Set<string>): Access[] {
        if (visited.has(s.origin) || !s.node?.result)
            return [];
        let n = s.node.result;
        while (n.kind === 'generic' || n.kind === 'group')
            n = n.children![0];
        if (n.kind !== 'reference')
            return [];
        const scope = this.nodeScopes.get(n) ?? s.scope;
        const r = this.lookup(scope, n.name!, new Set(visited).add(s.origin));
        if (r.status !== 'resolved')
            return r.access;
        const a = r.access[0];
        const owners = a.symbol.category === 'alias'
            ? this.aliasOwner(a.symbol, new Set(visited).add(s.origin)) : [a];
        return owners.map(x => ({ ...x, representation: (x.representation && a.representation) ||
            !!this.representedAliases.get(s.origin)?.has(x.symbol.origin) }));
    }
    private follow(initial: Access[], parts: string[], scope?: LexicalScope, visited = new Set<string>()): Access[] {
        let found = unique(initial);
        for (const part of parts) {
            // An ambiguous qualifier cannot be made unique by filtering its members.
            if (found.length > 1)
                return found;
            const next: Access[] = [];
            for (const a of found) {
                if (a.symbol.category === 'namespace')
                    next.push(...(this.modules.get(a.symbol.module!)?.public.get(part) ?? []));
                else if (a.symbol.category === 'alias') {
                    const roots = this.aliasOwner(a.symbol, visited);
                    if (roots.length > 1)
                        return roots;
                    const owner = roots[0];
                    if (owner && ((a.representation && owner.representation) ||
                        (scope && this.representationVisible(scope, owner.symbol.origin, true)))) {
                        const member = this.members.get(owner.symbol.origin)?.get(part);
                        if (member?.category === 'constructor')
                            next.push({ symbol: member, representation: true, alias: a.symbol });
                    }
                }
                else if (a.representation || (scope && this.representationVisible(scope, a.symbol.origin, true))) {
                    const member = this.members.get(a.symbol.origin)?.get(part);
                    if (member && member.category === 'constructor')
                        next.push({ symbol: member, representation: true });
                }
            }
            found = unique(next);
        }
        return found;
    }
    lookup(scope: LexicalScope, name: string, visited = new Set<string>()): Resolution {
        const parts = name.split('::');
        let found: Access[] = [];
        for (let s: LexicalScope | undefined = scope; s; s = s.parent) {
            const c = s.bindings.get(parts[0]);
            if (this.unavailable.get(s)?.has(parts[0]) && !c)
                return this.resolution([], `Declaration ${parts[0]} has invalid source`);
            if (c) {
                found = this.follow([...c.values.values()], parts.slice(1), scope, visited);
                return this.resolution(found, found.length ? undefined : `Binding ${parts[0]} does not supply ${name}`);
            }
        }
        if (parts.length > 1) {
            for (let i = 1; i < parts.length; i++) {
                const m = this.modules.get(parts.slice(0, i).join('::'));
                if (!m)
                    continue;
                const rest = parts.slice(i);
                let access: Access[];
                if (m.name === scope.module)
                    access = this.follow([...(m.scope.bindings.get(rest[0])?.values.values() ?? [])], rest.slice(1), scope, visited);
                else
                    access = this.follow(m.public.get(rest[0]) ?? [], rest.slice(1), scope, visited);
                found.push(...access);
            }
        }
        return this.resolution(found, found.length ? undefined : `No visible origin for ${name}`);
    }
    private resolution(found: Access[], reason?: string): Resolution { const access = combineConstructorPaths(found); return { status: access.length === 1 ? 'resolved' : access.length > 1 ? 'ambiguous' : 'missing', access, reason }; }
    resolve(node: SyntaxNode): Resolution { return this.references.get(node) ?? this.lookup(this.nodeScopes.get(node)!, node.name ?? node.value ?? ''); }
    private exportableRepresentation(a: Access, scope: LexicalScope): boolean {
        if (!isType(a.symbol)) return false;
        const roots = a.symbol.category === 'alias' ? this.aliasOwner(a.symbol, new Set()) : [a];
        if (roots.length !== 1) return false;
        const owner = roots[0].symbol;
        if (!['record', 'variant'].includes(owner.category) &&
            !['record', 'variant'].includes(owner.external?.representation ?? '')) return false;
        return (a.representation && roots[0].representation) || this.representationVisible(scope, owner.origin, true);
    }
    private solveInterfaces(): void {
        // Monotone finite closure. A rootless cycle contributes no guessed origin.
        const publicationPositions = [...this.modules.values()].reduce((n, m) => n + m.exports.reduce((k, e) => k + (e.children?.length ?? 0), 0), 0);
        const namespaceOrigins = [...this.modules.values()].length;
        const aliasCount = [...this.symbols.values()].filter(s => s.category === 'alias').length + [...this.modules.values()].reduce((n, m) => n + [...m.public.values()].flat().filter(a => a.view).length, 0);
        // Each pass adds at least one new origin/view fact or upgrades its view.
        const limit = 1 + 2 * (this.cells.length + publicationPositions) * (this.symbols.size + namespaceOrigins) * (aliasCount + 1);
        let changed = true, rounds = 0;
        while (changed) {
            changed = false;
            if (++rounds > limit)
                throw new Error('Binding closure exceeded its finite bound');
            for (const cell of this.cells) {
                const xs = [...cell.direct];
                for (const im of cell.imports)
                    xs.push(...this.publicPath(im.module, im.path));
                for (const x of unique(xs)) {
                    const key = accessIdentity(x), old = cell.values.get(key);
                    if (!old || (!old.representation && x.representation)) {
                        cell.values.set(key, x);
                        changed = true;
                    }
                }
            }
            for (const symbol of this.symbols.values()) {
                if (symbol.category !== 'alias') continue;
                const roots = this.aliasOwner(symbol, new Set());
                if (roots.length !== 1) continue;
                const owner = roots[0].symbol.origin;
                if (this.representedAliases.get(symbol.origin)?.has(owner)) continue;
                if (roots[0].representation || this.representationVisible(symbol.scope, owner, true)) {
                    const admitted = this.representedAliases.get(symbol.origin) ?? new Set<string>();
                    admitted.add(owner);
                    this.representedAliases.set(symbol.origin, admitted);
                    changed = true;
                }
            }
            for (const module of this.modules.values())
                if (!module.external) {
                    for (const exp of module.exports)
                        for (const e of exp.children ?? []) {
                            const name = e.alias ?? last(e.name!);
                            const next = this.lookup(module.scope, e.name!).access.flatMap(a => a.constructorPaths ?? [a]).map(a => ({ ...a, representation: isType(a.symbol) ? !!e.representation && this.exportableRepresentation(a, module.scope) : a.representation }));
                            const merged = unique([...(module.public.get(name) ?? []), ...next]);
                            if (this.accessKey(merged) !== this.accessKey(module.public.get(name) ?? [])) {
                                module.public.set(name, merged);
                                changed = true;
                            }
                        }
                }
        }
    }
    private damagedPublic(module: string, parts: string[], seen: Set<string>): DamagedBinding[] {
        if (!parts.length)
            return [];
        const m = this.modules.get(module);
        if (!m || m.external)
            return [];
        const key = JSON.stringify(['public', module, parts]);
        if (seen.has(key))
            return [];
        const next = new Set(seen).add(key);
        const as = m.public.get(parts[0]) ?? [];
        if (as.length) {
            if (as.length === 1 && as[0].symbol.category === 'namespace')
                return this.damagedPublic(as[0].symbol.module!, parts.slice(1), next);
            return [];
        }
        return m.exports.flatMap(exp => (exp.children ?? []).filter(e => (e.alias ?? last(e.name!)) === parts[0]).flatMap(e => this.damagedLookup(m.scope, [...e.name!.split('::'), ...parts.slice(1)], next)));
    }
    private damagedLookup(scope: LexicalScope, parts: string[], seen = new Set<string>()): DamagedBinding[] {
        if (!parts.length)
            return [];
        const key = JSON.stringify(['scope', scope.id, parts]);
        if (seen.has(key))
            return [];
        const next = new Set(seen).add(key);
        for (let s: LexicalScope | undefined = scope; s; s = s.parent) {
            const c = s.bindings.get(parts[0]);
            if (c?.values.size) {
                const as = [...c.values.values()];
                if (as.length === 1 && as[0].symbol.category === 'namespace')
                    return this.damagedPublic(as[0].symbol.module!, parts.slice(1), next);
                return [];
            }
            const local = this.unavailable.get(s)?.get(parts[0]);
            if (local)
                return local;
            if (c)
                return c.imports.flatMap(im => this.damagedPublic(im.module, [...im.path, ...parts.slice(1)], next));
        }
        const causes: DamagedBinding[] = [];
        for (let i = 1; i < parts.length; i++) {
            const name = parts.slice(0, i).join('::'), m = this.modules.get(name);
            if (m)
                causes.push(...(name === scope.module ? this.damagedLookup(m.scope, parts.slice(i), next) : this.damagedPublic(name, parts.slice(i), next)));
        }
        return causes;
    }
    private reportDamaged(node: SyntaxNode, scope: LexicalScope, name: string, damaged: DamagedBinding[]): boolean {
        if (!damaged.length)
            return false;
        const d = diagnostic(scope.source, node.nameSpan ?? node.span, 'E_BINDING_UNAVAILABLE', 'binding', 'unresolved', `Reference ${name} depends on a damaged declaration`);
        this.failedReferences.set(node, damaged);
        for (const x of damaged) retainSyntaxCause(d, x);
        this.diagnostics.push(d);
        return true;
    }
    /** Follow the actual resolution graph, including source aliases and cycles.
     * No textual-name search, source-order guess or symbol for an invalid item. */
    syntaxCauses(node: SyntaxNode): DamagedBinding[] {
        if (!this.failedReferences.size) return [];
        const seen = new Set<SyntaxNode>(), pending = [node], causes = new Map<string, DamagedBinding>();
        while (pending.length) {
            const n = pending.pop()!;
            if (seen.has(n)) continue;
            seen.add(n);
            for (const x of this.failedReferences.get(n) ?? []) causes.set(syntaxKey(x.cause), x);
            for (const c of n.children ?? []) pending.push(c);
            const resolved = this.references.get(n);
            if (resolved?.status === 'resolved') {
                const target = resolved.access[0].symbol.node;
                if (target) pending.push(target);
            }
        }
        return [...causes.values()];
    }
    linkSyntaxCauses(d: Diagnostic, node: SyntaxNode): void {
        for (const cause of this.syntaxCauses(node)) retainSyntaxCause(d, cause);
    }
    private validateInterfaces(): void {
        for (const cell of this.cells) {
            if (cell.direct.length > 1 && cell.direct.some(a => a.symbol.category === 'namespace') && cell.direct.some(a => a.symbol.category !== 'namespace'))
                this.report(cell.direct.at(-1)!.symbol.node, cell.scope, 'E_DUPLICATE_BINDING', `Duplicate binding ${cell.name}`);
            if (cell.direct.some(a => a.symbol.category !== 'namespace') && cell.imports.length)
                this.report(cell.imports[0].node, cell.scope, 'E_BINDING_COLLISION', `Import collides with declaration ${cell.name}`);
            if (cell.values.size > 1 && combineConstructorPaths([...cell.values.values()]).length > 1) {
                const d = this.report(cell.imports[0]?.node ?? cell.direct[0]?.symbol.node, cell.scope, 'E_IMPORT_CONFLICT', `Several origins compete for ${cell.name}`, 'established-ambiguity');
                for (const {symbol} of cell.values.values()) {
                    d.evidence.push({origin:symbol.origin});
                    if (symbol.node) d.related.push({source:symbol.source, span:symbol.node.nameSpan ?? symbol.node.span, role:'competing declaration'});
                }
            }
            for (const im of cell.imports) {
                const result = this.publicPath(im.module, im.path);
                if (!this.modules.has(im.module))
                    this.report(im.node, cell.scope, 'E_DEPENDENCY_UNAVAILABLE', `Dependency ${im.module} is not supplied`, 'unresolved');
                else if (!result.length) {
                    if (!this.reportDamaged(im.node, cell.scope, im.path.join('::'), this.damagedPublic(im.module, im.path, new Set())))
                        this.report(im.node, cell.scope, 'E_IMPORT_UNRESOLVED', `No public origin for ${im.module}::${im.path.join('::')}`, 'unresolved');
                }
                else if (im.node.activation && result.some(a => a.symbol.category !== 'operator-declaration'))
                    this.report(im.node, cell.scope, 'E_OPERATOR_IMPORT', `Activated binding is not an operator declaration`);
            }
            for (const a of cell.direct)
                if (a.symbol.category === 'namespace' && !this.modules.has(a.symbol.module!))
                    this.report(a.symbol.node, cell.scope, 'E_DEPENDENCY_UNAVAILABLE', `Dependency ${a.symbol.module} is not supplied`, 'unresolved');
        }
        for (const module of this.modules.values())
            if (!module.external) {
                if (module.exports.length > 1)
                    this.report(module.exports[1], module.scope, 'E_EXPORT_LIST', 'A named module has at most one export list');
                const names = new Set<string>();
                for (const exp of module.exports)
                    for (const e of exp.children ?? []) {
                        const name = e.alias ?? last(e.name!);
                        if (names.has(name))
                            this.report(e, module.scope, 'E_EXPORT_DUPLICATE', `Duplicate public name ${name}`);
                        names.add(name);
                        const r = this.lookup(module.scope, e.name!);
                        if (r.status === 'missing' && !this.reportDamaged(e, module.scope, e.name!, this.damagedLookup(module.scope, e.name!.split('::'))))
                            this.report(e, module.scope, 'E_EXPORT_UNRESOLVED', `Export ${e.name} has no origin`, 'unresolved');
                        if (e.representation && r.access.some(a => !this.exportableRepresentation(a, module.scope)))
                            this.report(e, module.scope, 'E_REPRESENTATION_EXPORT', `Export cannot reveal the representation of ${e.name}`);
                    }
            }
        for (const root of this.roots.values())
            for (const n of root.items)
                if (n.kind === 'export')
                    this.report(n, root, 'E_UNNAMED_EXPORT', 'An unwrapped export requires an explicitly named compilation interface');
    }
    private resolveReferences(): void {
        for (const [node, scope] of this.nodeScopes) {
            // A qualified glyph stores its namespace as a string, not a
            // reference child. Damage still blocks fallback to a global module.
            if (node.kind === 'operator' && node.qualifier && this.unavailable.size) {
                this.reportDamaged(node, scope, node.qualifier, this.damagedLookup(scope, node.qualifier.split('::')));
            }
            if (node.kind !== 'reference' || this.ignored.has(node))
                continue;
            const result = this.lookup(scope, node.name!);
            this.references.set(node, result);
            this.referenceRecords.push({ source: scope.source, span: node.span, name: node.name!, scope: scope.id, origins: result.access.map(a => a.symbol.origin), representation: result.access.map(a => a.representation), status: result.status });
            if (result.status === 'missing') {
                const damage=this.damagedLookup(scope, node.name!.split('::'));
                if (!this.reportDamaged(node, scope, node.name!, damage))
                    this.report(node, scope, 'E_NAME_UNRESOLVED', result.reason!, 'unresolved');
                else if (damage.some(x=>x.cause.primary.source!==scope.source)) {
                    // Distinguish the unavailable declaration from its importing use.
                    const use=this.report(node, scope,'E_NAME_UNRESOLVED',result.reason!, 'unresolved');
                    for(const x of damage) retainSyntaxCause(use,x);
                }
            }
            else if (result.status === 'ambiguous')
                this.report(node, scope, 'E_NAME_AMBIGUOUS', `Several origins resolve ${node.name}`, 'established-ambiguity');
        }
    }
    representationVisible(scope: LexicalScope, origin: string, lexicalOnly = false): boolean {
        const symbol = this.symbols.get(origin);
        if (symbol?.scope.module && symbol.scope.module === scope.module && !symbol.external)
            return true;
        const visible = (access: Access[], visited: Set<string>): boolean => {
            access = unique(access);
            if (access.length !== 1)
                return false;
            const a = access[0];
            if (a.symbol.origin === origin && a.representation)
                return true;
            // During closure, combine independently admitted full views by
            // nominal origin, even under distinct local names. Do not walk
            // aliases recursively or grant all tags from one constructor.
            if (a.symbol.category === 'alias' && a.representation)
                return !!this.representedAliases.get(a.symbol.origin)?.has(origin);
            if (!lexicalOnly && a.symbol.category === 'constructor' && a.representation && a.symbol.owner === origin)
                return true;
            if (a.symbol.category !== 'namespace' || visited.has(a.symbol.origin))
                return false;
            const next = new Set(visited).add(a.symbol.origin);
            return [...(this.modules.get(a.symbol.module!)?.public.values() ?? [])].some(xs => visible(xs, next));
        };
        const shadowed = new Set<string>();
        for (let s: LexicalScope | undefined = scope; s; s = s.parent)
            for (const [name, c] of s.bindings) {
                if (shadowed.has(name))
                    continue;
                shadowed.add(name);
                if (visible([...c.values.values()], new Set()))
                    return true;
            }
        if (lexicalOnly) return false;
        // A global path is available for lookup, but only an explicit use in
        // the current lexical chain admits it. Recheck in the consumer's scope
        // to respect shadowing. Another module's availability grants nothing.
        for (let s: LexicalScope | undefined = scope; s; s = s.parent)
            for (const [node, resolved] of this.references) {
                if (this.nodeScopes.get(node) !== s || resolved.status !== 'resolved' || !node.name?.includes('::')) continue;
                const current = this.lookup(scope, node.name);
                if (current.status !== 'resolved' || current.access[0].symbol !== resolved.access[0].symbol) continue;
                if (visible(current.access, new Set()) && visible(resolved.access, new Set())) return true;
                // A qualified call, e.g. Integer::divide, admits its actual
                // publishing module, including public result schemas. Never
                // infer the defining module from the binding's original name.
                const parts = node.name.split('::');
                if (shadowed.has(parts[0])) continue;
                for (let i = 1; i < parts.length; i++) {
                    const path = parts.slice(0, i).join('::'), m = this.modules.get(path);
                    if (!m || !this.publicPath(path, parts.slice(i)).some(a => a.symbol === current.access[0].symbol)) continue;
                    if ([...m.public.values()].some(xs => visible(xs, new Set()))) return true;
                }
            }
        return false;
    }
    combinedPaths(access: Access[]): Access[] { return combineConstructorPaths(access); }
    publicOrigins(module: string): Set<string> { return new Set([...this.modules.get(module)?.public.values() ?? []].flatMap(xs => xs.map(x => x.symbol.origin))); }
}
export function bindProgramme(sources: SourceProcessingResult[], environment: InterfaceEnvironment = { modules: [] }): BindingResult {
    const graph = new BindingGraph(sources, environment);
    return { graph, diagnostics: graph.diagnostics, references: graph.referenceRecords, symbols: [...graph.symbols.values()] };
}
