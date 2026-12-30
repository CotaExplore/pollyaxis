/** Source-linked static semantics. Contract, evidence and execution judgements remain separate. */
import type {SyntaxNode} from './ast.ts';
import {BindingGraph, type Access, type BindingSymbol, type LexicalScope, type BoundReference} from './bindings.ts';
import {diagnostic, linkCause, type Diagnostic, type Phase, type Judgement} from './diagnostics.ts';
import {processSource,type SourceProcessingResult,type SourceOptions} from './source-pipeline.ts';
import type {Unicode18Tables} from './unicode18-profile.ts';
import {POLLYAXIS_PROFILE,type SourceSpan} from './source.ts';
import {interfaceDigest,canonicalInterfaceDigest,type InterfaceBinding,standardOrigin,LOGIC_PROOF_APPLICATIONS,type ProofArgumentRole,type InterfaceEnvironment} from './interfaces.ts';
import {LOGICAL_OPERATORS,type GroupingTree} from './grouping.ts';
import {selectOperatorMeanings,type OperatorSelection,type OperatorCandidate,type ScopedOperatorEvidence} from './operators.ts';
import {truth,falsity,type Formula} from './propositions.ts';
import {elaborateOperatorTree,type SourceOperatorResolver,type SourceOperatorRequest,type SourceOperatorCandidate,type SourceOperatorResolution,type OperatorTree} from './source-operators.ts';
import {checkStructureEquality,type StructureEqualityOptions} from "./descriptor-equality.ts";
import {hasUnknown,TYPE,AXIS,KindSolver,TypeSolver,atom,rigid,unknown,callable,application,substitute,termKey,kindKey,kindFunction,termOrigins,freeMetas,replaceMetas,stronglyConnected,PROPOSITION,type Kind,type TypeTerm,type GenericParameter,type ContractReference,type EquationOutcome} from './types.ts';
export type ValueLink={kind:string;origin?:string;name?:string;source?:string;span?:SourceSpan;children:ValueLink[];bindings?:Record<string,string>;generics?:Record<string,string>;descriptor?:TypeTerm;typeSubstitution?:Record<string,TypeTerm>};
export type TypedExpression={source:string;span:SourceSpan;type:TypeTerm;value:ValueLink};
export type StaticObligation={id:string;role:string;source:string;span:SourceSpan;clause:string;target:unknown;classification:'static-required'|'governing-rule-required';status:'pending'};
export type CallResolution={source:string;span:SourceSpan;target:ValueLink;status:EquationOutcome|'ambiguous';substitution:Record<string,TypeTerm>;result:TypeTerm;constraints:unknown[];witnesses?:Record<string,TypeTerm>[]};
export type StaticDeclaration={origin:string;name:string;category:string;source:string;span:SourceSpan;type:TypeTerm;generics:GenericParameter[];dependencies:string[];value?:ValueLink};
export type RecursiveTypeResult={origins:string[];status:'formed'|'invalid'|'unresolved';occurrences:{owner:string;target:string;position:'positive'|'negative'|'unknown'}[];finiteInhabitants:Record<string,'nonempty'|'empty'|'unresolved'>};
export type StaticResult={profile:'0.32.1';status:'checked'|'invalid'|'unresolved'|'engine-failure';semanticAdmission:'not-checked';sources:{source:string;sha256:string;profile:string}[];dependencies:{name:string;origin:string;revision:string;sha256:string}[];interfaces:StaticModuleInterface[];warnings:{source:string;notice:unknown}[];diagnostics:Diagnostic[];references:BoundReference[];declarations:StaticDeclaration[];expressions:TypedExpression[];calls:CallResolution[];obligations:StaticObligation[];recursiveTypes:RecursiveTypeResult[];kindEquations:unknown[];checkedLayers:string[];pendingLayers:string[];operators?:SourceOperatorResolution[]};
export type StaticModuleInterface={name:string;origin:string;revision:string;sha256:string;dependencies:{name:string;origin:string;revision:string;sha256:string;digestKind:'source'|'interface'}[];stage:'static-descriptors';semanticAdmission:'not-checked';bindings:{name:string;origin:string;category:string;representation:boolean;type:TypeTerm;generics:GenericParameter[];members?:Record<string,TypeTerm>;dependencies?:string[];value?:ValueLink}[]};
type Alternatives={status:CallResolution["status"];witnesses:Record<string,TypeTerm>[]};
export type StaticOperatorOptions=StructureEqualityOptions&{operatorResolver?:SourceOperatorResolver};
type TypedValue={type:TypeTerm;value:ValueLink};
type Context={pure:boolean;solver?:TypeSolver};
const zero:SourceSpan={start:0,end:0,line:1,column:0};
const base=(n:SyntaxNode):SyntaxNode=>n.kind==='group'?base(n.children![0]):n;
const children=(n:SyntaxNode,kind:string)=>(n.children??[]).filter(c=>c.kind===kind);
const nominalHead=(t:TypeTerm):string|undefined=>t.tag==='atom'?t.origin:t.tag==='apply'&&t.head.tag==='atom'?t.head.origin:undefined;
const typeArguments=(t:TypeTerm)=>t.tag==='apply'?t.arguments:[];
const combine=(a:EquationOutcome,b:EquationOutcome):EquationOutcome=>a==='conflict'||b==='conflict'?'conflict':a==='unresolved'||b==='unresolved'?'unresolved':'solved';

// Callable conditions are checked obligations. They are not overload selectors.
// Compare complete descriptor structures, never their display spellings.
function descriptorShape(t:TypeTerm):TypeTerm {
 if(t.tag==='callable')return {...t,contracts:[],parameters:t.parameters.map(descriptorShape),result:descriptorShape(t.result)};
 if(t.tag==='apply')return {...t,head:descriptorShape(t.head),arguments:t.arguments.map(descriptorShape)};
 return t;
}
const sameShape=(a:TypeTerm,b:TypeTerm)=>canonicalInterfaceDigest(descriptorShape(a))===canonicalInterfaceDigest(descriptorShape(b));
function retainConditions(a:TypeTerm,b:TypeTerm):TypeTerm {
 if(a.tag==='callable'&&b.tag==='callable'){
  const contracts=[...new Map([...a.contracts,...b.contracts].map(c=>[canonicalInterfaceDigest(c),c])).values()];
  return {...a,contracts,parameters:a.parameters.map((t,i)=>retainConditions(t,b.parameters[i])),result:retainConditions(a.result,b.result)};
 }
 if(a.tag==='apply'&&b.tag==='apply')return {...a,head:retainConditions(a.head,b.head),arguments:a.arguments.map((t,i)=>retainConditions(t,b.arguments[i]))};
 return a;
}

// A descriptor use is local to its parsed syntax. Mathematical checking
// rebuilds a binding graph over the same parsed nodes, so a public copy of
// the obligation or an equal-looking location in another parse has no role.
const productiveUses=new WeakMap<StaticObligation,{node:SyntaxNode;digest:string;sourceDigest:string;scopes:string[]}>();
function lexicalPath(scope:LexicalScope|undefined):string[]{
 const path:string[]=[];
 for(let current=scope;current;current=current.parent)path.push(current.id);
 return path;
}
export function checkedProductiveUse(graph:BindingGraph,obligation:StaticObligation){
 const use=productiveUses.get(obligation);
 if(!use||canonicalInterfaceDigest(obligation)!==use.digest)return;
 const site=graph.nodeScopes.get(use.node),scopes=lexicalPath(site);
 if(!site||site.source!==obligation.source||use.scopes.length!==scopes.length||use.scopes.some((id,i)=>id!==scopes[i]))return;
 if(graph.sources.find(source=>source.source===site.source)?.sourceSha256!==use.sourceDigest)return;
 return {scopes,sourceDigest:use.sourceDigest,descriptor:(obligation.target as {descriptor:TypeTerm}).descriptor};
}

export class StaticChecker {
 readonly bindings:BindingGraph;readonly diagnostics:Diagnostic[]=[];readonly obligations:StaticObligation[]=[];readonly calls:CallResolution[]=[];readonly recursiveTypes:RecursiveTypeResult[]=[];
 readonly kinds=new KindSolver();readonly expressionTypes=new Map<SyntaxNode,TypedValue>();readonly values=new Map<string,TypedValue>();
 readonly signatures=new Map<string,TypeTerm>();readonly genericParameters=new Map<string,GenericParameter[]>();readonly genericKinds=new Map<string,Kind>();
 private constructorVariance=new Map<string,('positive'|'negative'|'unknown')[]>();
 private descriptorCache=new Map<SyntaxNode,TypeTerm>();private aliasBodies=new Map<string,TypeTerm>();private aliasActive=new Set<string>();private aliasInvalid=new Set<string>();
 // Formation failures belong to the descriptor or signature that produced them.
 private kindFailures=new WeakMap<SyntaxNode,EquationOutcome>();
 private formation=new Map<string,EquationOutcome>();
 private kindStep=0;
 private signatureChildren(n:SyntaxNode):SyntaxNode[] {
  if(n.kind==='local')return n.body?[n.body]:[];
  if(n.kind==='lambda')return (n.children??[]).filter(c=>c!==n.body);
  return n.children??[];
 }
 private formationAt(n:SyntaxNode):EquationOutcome {
  let outcome=this.kindFailures.get(n)??'solved';
  if(n.kind==='reference'){
   const ref=this.reference(n);
   if(ref)outcome=combine(outcome,this.formation.get(ref.origin)??'solved');
  }
  for(const child of this.signatureChildren(n))outcome=combine(outcome,this.formationAt(child));
  return outcome;
 }
 private descriptorSources=new WeakMap<TypeTerm,SyntaxNode>();
 private headKinds=new Map<string,Kind>();private checking=new Set<string>();private checked=new Set<string>();private declaredValues=new Set<string>();private groups=new Map<SyntaxNode,GroupingTree>();
 private pendingEqualities:{node:SyntaxNode;actual:TypeTerm;expected:TypeTerm;solver:TypeSolver;reason:string}[]=[];
 private pendingCalls:{node:SyntaxNode;call:CallResolution;solver:TypeSolver;parameters:Map<string,TypeTerm>;result:TypeTerm;value:ValueLink;failure?:Alternatives}[]=[];
 private expressionSolvers=new Map<SyntaxNode,TypeSolver>();
 private reportKeys=new Set<string>();private obligationKeys=new Set<string>();private fresh=0;private currentCalls=new Set<SyntaxNode>();
 readonly operatorResolutions:SourceOperatorResolution[]=[];
 private readonly alternatives=new Map<SyntaxNode,GroupingTree[]>();
 readonly operatorOptions:StaticOperatorOptions;
 readonly sources:SourceProcessingResult[]; readonly environment:InterfaceEnvironment;
 constructor(sources:SourceProcessingResult[],environment:InterfaceEnvironment={modules:[]},operatorOptions:StaticOperatorOptions={}) {
  this.operatorOptions=operatorOptions;
  this.sources=sources;this.environment=environment;
  this.bindings=new BindingGraph(sources,environment);this.diagnostics.push(...sources.flatMap(s=>s.diagnostics),...this.bindings.diagnostics);
  for(const source of sources)if(source.profile!==POLLYAXIS_PROFILE)this.diagnostics.push(diagnostic(source.source,zero,'E_PROFILE_MISMATCH','binding','established-invalidity','Parsed source belongs to a different specification profile'));
  for(const source of sources)for(const g of source.groupings)if(g.result.status==='unique'&&g.result.trees[0]){
   if(g.node.children?.some(c=>c.kind==='operator'&&c.qualifier&&this.bindings.syntaxCauses(c).length))continue;
   this.groups.set(g.node,g.result.trees[0]);this.alternatives.set(g.node,g.result.syntaxAlternatives??g.result.trees);
  }
 }
 private scope(n:SyntaxNode):LexicalScope {const s=this.bindings.nodeScopes.get(n);if(!s)throw new Error(`Node ${n.kind} has no lexical scope`);return s;}
 private report(n:SyntaxNode,code:string,phase:Phase,message:string,judgement:Judgement='established-invalidity',descriptors:TypeTerm[]=[]):Diagnostic|undefined {
  if(phase==='kind')this.kindFailures.set(n,combine(this.kindFailures.get(n)??'solved',judgement==='unresolved'?'unresolved':'conflict'));
  const scope=this.scope(n),key=[scope.source,n.span.start,code,message].join('\0');if(this.reportKeys.has(key))return;this.reportKeys.add(key);
  const d=diagnostic(scope.source,n.nameSpan??n.span,code,phase,judgement,message);
  // Only an unavailable premise of this check is a cause. Independent
  // contradictions, invalidities and ambiguities keep their own judgements.
  if(judgement==='unresolved'||code==='E_KIND_VOCABULARY'||code==='E_GENERIC_TARGET'){
   this.bindings.linkSyntaxCauses(d,n);
   for(const type of descriptors){const origin=this.descriptorSources.get(type);if(origin)this.bindings.linkSyntaxCauses(d,origin);}
   if(d.dependencies.length){
    d.code='E_SYNTAX_DEPENDENCY';d.judgement='unresolved';
    d.message='Formation depends on a declaration with invalid syntax ('+code+')';
   }
  }
  this.diagnostics.push(d);
  return d;
 }
 // Only a resolved, unannotated value can transmit a missing inferred descriptor.
 // Walk the actual lexical resolution graph, including imported aliases.
 private linkDescriptorCauses(d:Diagnostic,node:SyntaxNode):void {
  if(d.dependencies.length)return;
  const seen=new Set<SyntaxNode>(),queue=[node];
  while(queue.length){
   const n=queue.pop()!;
   if(seen.has(n))continue;
   seen.add(n);
   const r=this.bindings.references.get(n);
   if(!r){queue.push(...(n.children??[]));continue;}
   if(r.status==='resolved'){
    const def=r.access[0].symbol.node;
    if(def?.kind==='let'&&!def.result&&def.body)queue.push(def.body);
   }else{
    const span=n.nameSpan??n.span,source=this.scope(n).source;
    for(const cause of this.bindings.diagnostics){
     if(cause.primary.source===source&&cause.primary.span.start===span.start&&cause.primary.span.end===span.end)linkCause(d,cause);
    }
   }
  }
 }
 private readonly equationSites=new WeakMap<object,Diagnostic['related'][number]>();
 private comparison(d:Diagnostic|undefined,node:SyntaxNode,solver:TypeSolver,reason:string):void {
  if(!d)return;
  const comparison=solver.trace.at(-1);
  if(!comparison)return;
  d.obligations=[{classification:'static-required',role:reason,left:comparison.left,right:comparison.right}];
  d.evidence=[comparison];
  if(comparison.result==='unresolved')this.linkDescriptorCauses(d,node);
 }
 private require(n:SyntaxNode,role:string,clause:string,target:unknown,classification:StaticObligation['classification']='static-required'){
  const source=this.scope(n).source,key=JSON.stringify([source,n.span.start,n.span.end,role,target]);if(this.obligationKeys.has(key))return;this.obligationKeys.add(key);
  const obligation:StaticObligation={id:`static:${source}:${n.span.start}:${role}:${this.obligations.length}`,role,source,span:n.span,clause,target,classification,status:'pending'};
  this.obligations.push(obligation);
  return obligation;
 }
 private kindConstraint(n:SyntaxNode,left:Kind,right:Kind):EquationOutcome {
  const result=this.kinds.unify(left,right);
  this.kinds.trace.at(-1)!.sourceEquation={source:this.scope(n).source,start:n.span.start,end:n.span.end,left,right};
  if(result==='conflict')this.report(n,'E_KIND_CONFLICT','kind',`Kind ${kindKey(this.kinds.resolve(left))} is incompatible with ${kindKey(this.kinds.resolve(right))}`);else if(result==='unresolved')this.report(n,'E_KIND_EQUALITY_UNRESOLVED','kind','A dependency has an unformed kind; its use cannot infer that dependency signature','unresolved');
  return result;
 }
 private reference(n:SyntaxNode):BindingSymbol|undefined {const r=this.bindings.resolve(n);return r.status==='resolved'?r.access[0].symbol:undefined;}
 private symbolAt(scope:LexicalScope,name:string):BindingSymbol|undefined {const r=this.bindings.lookup(scope,name);return r.status==='resolved'?r.access[0].symbol:undefined;}
 /** Definitional alias expansion follows declared binders, including after generic substitution. */
 private expandAliases(t:TypeTerm,active=new Set<string>()):TypeTerm {
  if(t.tag==='callable')return {...t,parameters:t.parameters.map(p=>this.expandAliases(p,active)),result:this.expandAliases(t.result,active)};
  if(t.tag==='atom'){
   const s=this.bindings.symbols.get(t.origin);if(s?.category==='alias'&&!active.has(s.origin)){
    const gs=this.genericParameters.get(s.origin)??[],body=this.alias(s),next=new Set(active).add(s.origin);
    if(!gs.length)return this.expandAliases(body,next);
    // Transparent eta aliases whose declared tail is exactly their bound parameter list.
    if(body.tag==='apply'&&body.arguments.length>=gs.length){const tail=body.arguments.slice(-gs.length);const retained=[body.head,...body.arguments.slice(0,-gs.length)].flatMap(termOrigins);if(!gs.some(g=>retained.includes(g.origin))&&tail.every((a,i)=>a.tag==='rigid'&&a.origin===gs[i].origin))return this.expandAliases(application(body.head,body.arguments.slice(0,-gs.length),t.kind),next);}
   }return t;
  }
  if(t.tag==='apply'){
   const h=t.head,args=t.arguments.map(a=>this.expandAliases(a,active));const s=h.tag==='atom'?this.bindings.symbols.get(h.origin):undefined;
   if(s?.category==='alias'&&!active.has(s.origin)){
    const gs=this.genericParameters.get(s.origin)??[];
    if(args.length>=gs.length){const expanded=substitute(this.alias(s),new Map(gs.map((g,i)=>[g.origin,args[i]])));return this.expandAliases(application(expanded,args.slice(gs.length),t.kind),new Set(active).add(s.origin));}
   }
   return application(this.expandAliases(h,active),args,t.kind);
  }return t;
 }
 private normalise(t:TypeTerm):TypeTerm {
  t=this.expandAliases(t);
  if(t.tag==='apply')return application(this.normalise(t.head),t.arguments.map(a=>this.normalise(a)),this.kinds.resolve(t.kind));
  if(t.tag==='callable')return {...t,parameters:t.parameters.map(p=>this.normalise(p)),result:this.normalise(t.result),generics:t.generics.map(g=>({...g,kind:this.kinds.resolve(g.kind)})),kind:TYPE};
  return {...t,kind:this.kinds.resolve(t.kind)};
 }
 private contract(n:SyntaxNode,origin:string):ContractReference[] {
  const c=n.contract,scope=this.scope(n);const bindings=[...this.bindings.references].filter(([r])=>c&&r.span.start>=c.span.start&&r.span.end<=c.span.end&&this.scope(r).source===scope.source).flatMap(([,v])=>v.access.map(a=>a.symbol.origin));
  const result:ContractReference[]=[{origin,mode:c?.mode??(n.kind==='callable-descriptor'?'latent':'inferred'),source:scope.source,start:c?.span.start??n.span.start,end:c?.span.end??n.span.end,bindings:[...new Set(bindings)].sort()}];
  const applies=n.children?.find(child=>child.kind==='applicability-clause');
  if(applies){const dependencies=[...this.bindings.references].filter(([r])=>r.span.start>=applies.span.start&&r.span.end<=applies.span.end&&this.scope(r).source===scope.source).flatMap(([,v])=>v.access.map(a=>a.symbol.origin));result.push({origin:`${origin}/applicability`,mode:'latent',role:'applicability',source:scope.source,start:applies.span.start,end:applies.span.end,bindings:[...new Set(dependencies)].sort()});}
  return result;
 }
 private effects(n:SyntaxNode):string[]{return children(n,'effect-annotation').flatMap(e=>children(e,'effect-list').flatMap(l=>(l.children??[]).flatMap(r=>{const s=this.reference(r);if(s&&s.category!=='effect')this.report(r,'E_EFFECT_INTERFACE','effect','Effect annotation does not name an admitted effect interface');return s?[s.origin]:[];}))).sort();}
 private parameterSymbol(p:SyntaxNode):BindingSymbol|undefined{return this.bindings.declarations.get(p);}
 private formKind(n:SyntaxNode):Kind {
  n=base(n);
  if(n.kind==='reference'){const s=this.reference(n);if(s?.external?.kindValue&&s.external.kindValue!=='Arrow')return s.external.kindValue;
   this.report(n,'E_KIND_VOCABULARY','kind','Kind annotation must resolve to an admitted Kind interface');return {tag:'variable',id:`invalid-kind:${this.scope(n).id}:${n.span.start}`};}
  if(n.kind==='generic'){
   const h=base(n.children![0]),s=h.kind==='reference'?this.reference(h):undefined,args=n.children!.slice(1);
   if(s?.external?.kindValue==='Arrow'&&args.length===2)return {tag:'arrow',from:this.formKind(args[0]),to:this.formKind(args[1])};
  }
  this.report(n,'E_KIND_VOCABULARY','kind','Unknown kind constructor or invalid kind arity');return {tag:'variable',id:`invalid-kind:${this.scope(n).id}:${n.span.start}`};
 }
 private initialise():void {
  for(const s of this.bindings.symbols.values()){
   if(s.external){const e=s.external;if(e.type)this.signatures.set(s.origin,e.type);if(e.kind)this.headKinds.set(s.origin,e.kind);const gs=e.generics??(e.type?.tag==='callable'?e.type.generics:undefined);if(gs)this.genericParameters.set(s.origin,gs);continue;}
   if(s.category==='axis')this.headKinds.set(s.origin,AXIS);
   if(s.node?.genericParameters){const gs=s.node.genericParameters.map(p=>{
     const origin=this.bindings.declarations.get(p)!.origin;const kind:Kind=p.annotation?this.formKind(p.annotation):{tag:'variable',id:`kind:${origin}`};this.genericKinds.set(origin,kind);return {origin,name:p.name!,kind};});
    this.genericParameters.set(s.origin,gs);
   }
  }
  for(const s of this.bindings.symbols.values())if(!s.external){const gs=this.genericParameters.get(s.origin)??[];
   if(['record','variant','type'].includes(s.category))this.headKinds.set(s.origin,kindFunction(gs.map(p=>p.kind)));
   if(s.category==='alias')this.headKinds.set(s.origin,kindFunction(gs.map(p=>p.kind),{tag:'variable',id:`alias-result:${s.origin}`}));
  }
  const aliases=[...this.bindings.symbols.values()].filter(s=>s.category==='alias');
  const refs=(n:SyntaxNode):BindingSymbol[]=>{const out:BindingSymbol[]=[];const walk=(x:SyntaxNode)=>{if(x.kind==='reference'){const s=this.reference(x);if(s?.category==='alias')out.push(s);}for(const c of x.children??[])walk(c);};walk(n);return out;};
  for(const component of stronglyConnected(aliases,s=>s.node?.result?refs(s.node.result):[]))if(component.length>1||component.some(s=>s.node?.result&&refs(s.node.result).includes(s))){
   for(const s of component){this.aliasInvalid.add(s.origin);this.report(s.node!,'E_ALIAS_CYCLE','type','Transparent aliases form an ungrounded expansion cycle');}
  }
 }
 private alias(s:BindingSymbol):TypeTerm {
  if(this.aliasInvalid.has(s.origin))return unknown('cyclic alias');const cached=this.aliasBodies.get(s.origin);if(cached)return cached;
  if(this.aliasActive.has(s.origin))return unknown('cyclic alias');this.aliasActive.add(s.origin);
  const value=s.node?.result?this.descriptor(s.node.result):unknown('missing alias definition');this.aliasActive.delete(s.origin);this.aliasBodies.set(s.origin,value);
  const gs=this.genericParameters.get(s.origin)??[];this.kindConstraint(s.node!,this.headKinds.get(s.origin)!,kindFunction(gs.map(p=>p.kind),value.kind));return value;
 }
 private describeSymbol(s:BindingSymbol,n:SyntaxNode):TypeTerm {
  if(s.category==='generic')return rigid(s.origin,this.genericKinds.get(s.origin)??TYPE);
  if(s.category==='axis')return atom(s.origin,AXIS);
  if(s.category==='alias'&&!(this.genericParameters.get(s.origin)?.length))return this.alias(s);
  const kind=this.headKinds.get(s.origin);
  if(kind&&['record','variant','type','alias','structure'].includes(s.category))return {tag:'atom',origin:s.origin,kind,injective:s.category==='alias'?false:s.external?.injective??true,positive:s.external?.positive};
  this.report(n,'E_DESCRIPTOR_CATEGORY','kind',`${s.name} is not a type, axis, structure or constructor descriptor`);return unknown('wrong descriptor category');
 }
 descriptor(n:SyntaxNode):TypeTerm {
  const cached=this.descriptorCache.get(n);if(cached)return cached;let t:TypeTerm;
  const b=base(n);
  if(b!==n)t=this.descriptor(b);
  else if(n.kind==='reference'){const s=this.reference(n);t=s?this.describeSymbol(s,n):unknown('unresolved descriptor reference');}
  else if(n.kind==='generic'){
   const head=this.descriptor(n.children![0]);const args=n.children!.slice(1).map(a=>this.descriptor(a));let k=head.kind;
   for(const [i,a] of args.entries()){
    const resolved=this.kinds.resolve(k);const result:Kind=resolved.tag==='arrow'?resolved.to:{tag:'variable',id:`apply-kind:${this.scope(n).id}:${n.span.start}:${i}:${this.kindStep++}`};
    this.kindConstraint(n,k,{tag:'arrow',from:a.kind,to:result});k=result;
   }
   const h=head.tag==='apply'?head.head:head,previous=head.tag==='apply'?head.arguments:[];
   const symbol=h.tag==='atom'?this.bindings.symbols.get(h.origin):undefined;
   if(symbol?.category==='alias'&&previous.length+args.length>=(this.genericParameters.get(symbol.origin)?.length??0)){
    const all=[...previous,...args],gs=this.genericParameters.get(symbol.origin)??[];
    t=substitute(this.alias(symbol),new Map(gs.map((g,i)=>[g.origin,all[i]])));
    if(all.length>gs.length)t=application(t,all.slice(gs.length),k);
   }else t=application(head,args,k);
  }else if(n.kind==='callable-descriptor'){
   const ps=(n.parameters??[]).map(p=>{const type=this.descriptor(p.annotation??p);this.kindConstraint(p,type.kind,TYPE);const symbol=this.parameterSymbol(p);if(symbol)this.signatures.set(symbol.origin,type);return type;});
   const result=this.descriptor(n.result!);this.kindConstraint(n.result!,result.kind,TYPE);
   t=callable(ps,result,n.category==='operation'?'operation':'fn',[],this.effects(n),this.contract(n,`${this.scope(n).id}:view`));
  }else if(n.kind==='literal'){this.report(n,'E_DESCRIPTOR_CATEGORY','kind','An ordinary literal is not a type, nominal axis or structure descriptor');t=unknown('literal descriptor',{tag:'variable',id:`invalid-descriptor:${this.scope(n).id}:${n.span.start}`});
  }else{this.report(n,'E_DESCRIPTOR_FORM','kind',`Construct ${n.kind} has no admitted descriptor interpretation`,'unresolved');t=unknown('descriptor interpretation');}
  if(this.bindings.syntaxCauses(n).length)this.descriptorSources.set(t,n);
  this.descriptorCache.set(n,t);return t;
 }
 private signature(s:BindingSymbol):TypeTerm {
  const cached=this.signatures.get(s.origin);if(cached)return cached;const n=s.node;
  if(s.category==='constructor'){
   const owner=this.bindings.symbols.get(s.owner!)!,gs=this.genericParameters.get(owner.origin)??[];
   const payload=n?(n.parameters??[]).map(p=>this.descriptor(p.annotation!)):owner.external?.constructors?.[s.name]??[];
   for(const p of payload)if(n)this.kindConstraint(n,p.kind,TYPE);
   const out=application(atom(owner.origin,this.headKinds.get(owner.origin)??TYPE),gs.map(g=>rigid(g.origin,g.kind)),TYPE);
   const type=callable(payload,out,'fn',gs);this.signatures.set(s.origin,type);return type;
  }
  if(!n)return unknown('interface does not supply a value signature');
  if(['fn','operation','predicate','operator-declaration','external','proof','external-evidence'].includes(n.kind)&&s.category!=='type'){
   const ps=(n.parameters??[]).map(p=>{const t=this.descriptor(p.annotation!);this.kindConstraint(p,t.kind,TYPE);const b=this.parameterSymbol(p);if(b)this.signatures.set(b.origin,t);return t;});
   const result=n.kind==='predicate'?PROPOSITION:n.result?this.descriptor(n.result):n.kind==='proof'||n.kind==='external-evidence'?this.admittedType('Evidence','Certificate',n):unknown('missing result');
   this.kindConstraint(n,result.kind,TYPE);const retained=this.retainResultInterface(result,s.origin,n);const type=callable(ps,retained,s.category==='operation'?'operation':s.category==='predicate'?'predicate':'fn',this.genericParameters.get(s.origin)??[],this.effects(n),this.contract(n,s.origin));this.signatures.set(s.origin,type);return type;
  }
  if(s.category==='axis'){const type=this.admittedType('Dimensions','AxisReference',n);this.signatures.set(s.origin,type);return type;}
  if(n.result||n.annotation){const type=this.descriptor((n.annotation??n.result)!);this.kindConstraint(n,type.kind,TYPE);this.signatures.set(s.origin,type);return type;}
  if(['condition','assumption','evidence'].includes(s.category)){this.signatures.set(s.origin,PROPOSITION);return PROPOSITION;}
  return unknown(`Uninferred ${s.category}`);
 }
 private admittedType(module:string,name:string,n:SyntaxNode):TypeTerm {
  const m=this.environment.modules.find(m=>m.name===module),binding=m?.bindings.find(b=>b.name===name&&b.category==='type');
  if(!binding){this.report(n,'E_INTERFACE_UNAVAILABLE','type',`The ${module}::${name} interface is not supplied`,'unresolved');return unknown('missing admitted type');}
  return atom(binding.origin,binding.kind??TYPE,binding.positive);
 }
 private validateEnvironment():void {
  const seen=new Set<string>();
  const report=(s:BindingSymbol,message:string,status:Judgement='established-invalidity')=>{
   this.formation.set(s.origin,combine(this.formation.get(s.origin)??'solved',status==='unresolved'?'unresolved':'conflict'));
   const key=JSON.stringify([s.source,s.origin,message]);if(seen.has(key))return;seen.add(key);this.diagnostics.push(diagnostic(s.source,zero,'E_INTERFACE_FORMATION','type',status,message));};
  const kindValid=(k:Kind):boolean=>k.tag==='base'?['Type','Axis','Structure'].includes(k.name):k.tag==='arrow'&&kindValid(k.from)&&kindValid(k.to);
  const visit=(t:TypeTerm,scope:Map<string,Kind>,s:BindingSymbol):void=>{
   if(!kindValid(t.kind))report(s,'An interface descriptor has an unformed kind');
   if(t.tag==='atom'){
    const owner=this.bindings.symbols.get(t.origin),k=this.headKinds.get(t.origin);
    if(!owner||!['type','structure','axis','record','variant'].includes(owner.category))report(s,`Interface refers to absent descriptor origin ${t.origin}`);
    else if(k&&kindKey(k)!==kindKey(t.kind))report(s,`Interface descriptor kind does not match ${t.origin}`);
   }else if(t.tag==='rigid'){
    const k=scope.get(t.origin);if(!k||kindKey(k)!==kindKey(t.kind))report(s,`Free or wrongly kinded interface parameter ${t.origin}`);
   }else if(t.tag==='meta')report(s,'An unresolved inference metavariable cannot enter a supplied interface');
   else if(t.tag==='unknown')report(s,'The supplied interface explicitly lacks a descriptor interpretation','unresolved');
   else if(t.tag==='apply'){
    visit(t.head,scope,s);let k=t.head.kind;
    for(const a of t.arguments){visit(a,scope,s);if(k.tag!=='arrow'){report(s,'Interface constructor application exceeds its arity');break;}if(kindKey(k.from)!==kindKey(a.kind))report(s,'Interface constructor argument has the wrong kind');k=k.to;}
    if(kindKey(k)!==kindKey(t.kind))report(s,'Interface application result kind is incorrect');
   }else if(t.tag==='callable'){
    if(kindKey(t.kind)!=='Type'||!['fn','predicate','operation'].includes(t.category))report(s,'A callable requires a value kind and an admitted category');
    if(t.category!=='operation'&&t.effects.length)report(s,'A pure callable cannot carry operation effects');
    const local=new Map(scope);
    for(const g of t.generics){
     if(!g.origin||local.has(g.origin))report(s,'Duplicate or missing interface generic origin');
     if(!kindValid(g.kind))report(s,'Unknown interface generic kind');
     local.set(g.origin,g.kind);
    }
    for(const a of [...t.parameters,t.result]){visit(a,local,s);if(kindKey(a.kind)!=='Type')report(s,'Callable parameters and result require value types');}
    for(const origin of t.effects)if(this.bindings.symbols.get(origin)?.category!=='effect')report(s,`Unadmitted effect origin ${origin}`);
   }
  };
  // Check every original view with its own binders and supplier. A full
  // view selected by graph closure must never discharge a different view.
  for(const module of this.bindings.modules.values())if(module.external)for(const e of [...module.external.bindings,...module.external.opaqueTypes??[]]){
   const s:BindingSymbol={name:e.name,origin:e.origin,category:e.category,source:module.scope.source,scope:module.scope,external:e};
   const gs=e.generics??[],scope=new Map(gs.map(g=>[g.origin,g.kind]));
   if(e.kind&&!kindValid(e.kind))report(s,'Unformed published constructor kind');
   if(scope.size!==gs.length||gs.some(g=>!g.origin||!kindValid(g.kind)))report(s,'Duplicate or unformed interface generic binder');
   if(e.representation==='record'||e.representation==='variant'){
    if(!e.kind||kindKey(e.kind)!==kindKey(kindFunction(gs.map(g=>g.kind))))report(s,'Represented data need the exact owner binder kinds ending in Type');
    if(e.positive&&(e.positive.length!==gs.length||e.positive.some(role=>typeof role!=='boolean')))report(s,'Positivity roles must correspond to the owner binders');
   }
   const named=['fn','operation','predicate'].includes(e.category);
   if(named&&(e.type?.tag!=='callable'||e.type.category!==e.category))report(s,'Callable declaration and descriptor categories disagree');
   if(e.type){
    // A published callable may repeat its signature binders at the
    // publication boundary. They bind once, in their declared order.
    const declared=e.type.tag==='callable'&&(named||e.category==='constructor');
    if(declared&&e.generics&&e.type.tag==='callable'){
     const parameters=e.type.generics;
     if(gs.length!==parameters.length||gs.some((g,i)=>g.origin!==parameters[i].origin||kindKey(g.kind)!==kindKey(parameters[i].kind)))
      report(s,'Published generic binders disagree with the callable signature');
    }
    visit(e.type,declared?new Map():scope,s);
   }
   for(const t of [...Object.values(e.fields??{}),...Object.values(e.constructors??{}).flat()]){visit(t,scope,s);if(kindKey(t.kind)!=='Type')report(s,'Record fields and constructor payloads require value types');}
  }
  for(const module of this.bindings.modules.values())if(module.external)for(const access of module.public.values())for(const a of access)if(a.view){
   const b=a.view,v=b.constructorView!,s=a.symbol,owner=this.bindings.symbols.get(v.owner)!;
   const gs=this.genericParameters.get(owner.origin)??[],scope=new Map((b.generics??[]).map(g=>[g.origin,g.kind]));
   if(scope.size!==(b.generics?.length??0)||v.arguments.length!==gs.length)report(s,'Malformed supplied constructor generic view');
   for(const [i,t] of v.arguments.entries()){visit(t,scope,s);if(gs[i]&&kindKey(t.kind)!==kindKey(gs[i].kind))report(s,'Supplied constructor view has a wrongly kinded owner argument');}
   const derived=this.suppliedConstructor(a.symbol,b);
   if(b.type){if(!sameShape(b.type,derived))report(s,'Supplied constructor descriptor disagrees with the original specialised signature');}
  }
  for(const [literal,origin] of Object.entries(this.environment.literals??{}))if(this.bindings.symbols.get(origin)?.category!=='type')this.diagnostics.push(diagnostic('literal-environment',zero,'E_LITERAL_ENVIRONMENT','type','established-invalidity',`Literal ${literal} has no admitted type origin ${origin}`));
 }
 private formDeclarations():void {
  const owners=[...this.bindings.symbols.values()].filter(s=>!s.external&&s.node&&['record','variant','alias','type','fn','operation','predicate','operator-declaration','proof','external-evidence','relation'].includes(s.category));
  const ownerSet=new Set(owners);
  const signatureNodes=(s:BindingSymbol):SyntaxNode[]=>{
   const n=s.node!,nodes=[...(n.genericParameters??[]).flatMap(p=>p.annotation?[p.annotation]:[]),...(n.parameters??[]).flatMap(p=>p.annotation?[p.annotation]:[]),...(n.result?[n.result]:[]),...(n.contract?[n.contract]:[]),
    ...children(n,'applicability-clause'),...children(n,'proof-assumptions'),
    ...((n.kind==='proof'||n.kind==='external-evidence')&&n.body?[n.body]:[])];
   if(s.category==='record'||s.category==='variant')for(const member of this.bindings.members.get(s.origin)?.values()??[]){if(member.node?.annotation)nodes.push(member.node.annotation);for(const p of member.node?.parameters??[])if(p.annotation)nodes.push(p.annotation);}
   if(s.category==='relation')for(const c of n.children??[])if(['term','observation'].includes(c.kind)&&(c.annotation||c.result))nodes.push((c.annotation??c.result)!);
   return nodes;
  };
  const dependencies=(s:BindingSymbol):BindingSymbol[]=>{
   const origins=new Set<string>();
   const walk=(x:SyntaxNode)=>{for(const a of this.bindings.references.get(x)?.access??[])origins.add(a.symbol.origin);this.signatureChildren(x).forEach(walk);};
   signatureNodes(s).forEach(walk);
   const refs=[...origins].flatMap(o=>{const r=this.bindings.symbols.get(o);return r?[r.category==='generic'?this.bindings.symbols.get(r.owner!)??r:r]:[];});
   // Inner signatures cannot contribute kind facts to an enclosing signature.
   for(let scope=s.scope;scope;scope=scope.parent!){const n=scope.node,outer=n&&this.bindings.declarations.get(n);if(outer&&outer!==s&&ownerSet.has(outer))refs.push(outer);}
   return refs.filter(r=>r!==s&&ownerSet.has(r));
  };
  for(const group of stronglyConnected(owners,dependencies)){
   for(const s of group){const n=s.node!;
    if(s.category==='alias')this.alias(s);
    else if(s.category==='record'||s.category==='variant')for(const member of this.bindings.members.get(s.origin)?.values()??[]){if(member.category==='field'){const t=this.descriptor(member.node!.annotation!);this.kindConstraint(member.node!,t.kind,TYPE);this.signatures.set(member.origin,t);}else this.signature(member);}
    else if(s.category==='relation'){
     // Relationship parameters constrain their owner's generic kinds exactly as
     // other explicit signatures do. A schema remains distinct from a callable.
     for(const parameter of n.parameters??[]){const type=this.descriptor(parameter.annotation!);this.kindConstraint(parameter,type.kind,TYPE);const binding=this.parameterSymbol(parameter);if(binding)this.signatures.set(binding.origin,type);}
     for(const c of n.children??[]){const member=this.bindings.declarations.get(c);if(member&&['term','observation'].includes(member.category))this.signature(member);}
    }
    else this.signature(s);
   }
   // Within a recursive component, import only an established argument kind.
   // The work list shrinks on every productive pass. An unformed callee
   // cannot acquire a kind from a consumer, a proof step or a function body.
   const pending=new Map<SyntaxNode,Kind>();
   const visit=(x:SyntaxNode,clause=false)=>{
    clause=clause||['obligation-clause','applicability-clause','proof-assumptions'].includes(x.kind);
    if(clause&&x.kind==='generic'){
     const h=base(x.children![0]),callee=h.kind==='reference'?this.reference(h):undefined;
     const gs=callee?this.genericParameters.get(callee.origin):undefined;
     if(gs)for(const [i,a] of x.children!.slice(1).entries())if(gs[i])pending.set(a,gs[i].kind);
    }
    for(const c of this.signatureChildren(x))visit(c,clause||x.contract===c);
   };
   for(const s of group)for(const root of signatureNodes(s))visit(root,root===s.node!.contract||root===s.node!.body);
   for(let last=-1;pending.size&&last!==pending.size;){
    last=pending.size;
    for(const [arg,k] of pending)if(this.kinds.complete(k)){
     this.kindConstraint(arg,this.descriptor(arg).kind,this.kinds.resolve(k));pending.delete(arg);
    }
   }
   for(const s of group){for(const g of this.genericParameters.get(s.origin)??[]){g.kind=this.kinds.resolve(g.kind);this.genericKinds.set(g.origin,g.kind);if(!this.kinds.complete(g.kind)){this.report(s.node!,'E_KIND_UNRESOLVED','kind',`Signature does not determine the kind of ${g.name}`,'unresolved');this.kinds.freeze(g.kind);}}
    const head=this.headKinds.get(s.origin);if(head)this.kinds.freeze(head);
   }
  }
  // A malformed nested descriptor may still have a ground outer kind.
  // Propagate the failure along signature edges only, including transparent aliases.
  let changed=true;
  while(changed){
   changed=false;
   for(const s of owners){
    const old=this.formation.get(s.origin)??'solved';
    let status=combine(old,this.kindFailures.get(s.node!)??'solved');
    for(const node of signatureNodes(s))status=combine(status,this.formationAt(node));
    for(const m of this.bindings.members.get(s.origin)?.values()??[])
     if(m.node)status=combine(status,this.kindFailures.get(m.node)??'solved');
    if(status!==old){
     this.formation.set(s.origin,status);changed=true;
     for(const m of this.bindings.members.get(s.origin)?.values()??[])this.formation.set(m.origin,status);
    }
   }
  }
  // Body annotations are checked only after every owning signature has been sealed.
  for(const s of this.bindings.symbols.values())if(!s.external&&s.node){
   if(['parameter','axis','term','observation'].includes(s.category)||(s.category==='let'&&s.node.result))this.signature(s);
  }
  for(const [id,k] of this.headKinds)this.headKinds.set(id,this.kinds.resolve(k));
  for(const [id,t] of this.signatures)this.signatures.set(id,this.normalise(t));
 }
 private rigidScope(n:SyntaxNode):string[]{const out:string[]=[];for(let s:LexicalScope|undefined=this.scope(n);s;s=s.parent)for(const cell of s.bindings.values())for(const a of cell.values.values())if(a.symbol.category==='generic')out.push(a.symbol.origin);return out;}
 private constrain(n:SyntaxNode,actual:TypeTerm,expected:TypeTerm,solver:TypeSolver,reason:string):EquationOutcome {
  if(expected.tag==='proposition'&&actual.tag!=='proposition'){
   const b=this.environment.literals?.boolean;if(actual.tag==='atom'&&actual.origin===b){this.require(n,'boolean-proposition-interpretation','9.1',{type:actual,source:n.span});return 'solved';}
  }
  const first=solver.trace.length,r=solver.unify(actual,expected,reason);
  for(let i=first;i<solver.trace.length;i++)this.equationSites.set(solver.trace[i],{source:this.scope(n).source,span:n.span,role:reason});
  if(r==='conflict')this.comparison(this.report(n,'E_TYPE_CONFLICT','type',`${termKey(actual)} does not meet ${termKey(expected)} (${reason})`),n,solver,reason);
  else if(r==='unresolved')this.pendingEqualities.push({node:n,actual,expected,solver,reason});
  if(actual.tag==='callable'&&expected.tag==='callable'&&expected.contracts.some(c=>c.mode==='complete'))this.require(n,'callable-view','D.6.2',{direction:'view implies actual',actual:actual.contracts,view:expected.contracts,actualType:actual,viewType:expected,sourceUse:{source:this.scope(n).source,span:n.span},observations:'retained separately'});
  return r;
 }
 private literal(n:SyntaxNode,expected?:TypeTerm):TypeTerm {
  const env=this.environment.literals;if(!env){this.report(n,'E_LITERAL_ENVIRONMENT','type','Literal type bindings were not supplied','unresolved');return unknown('literal environment');}
  const key=n.literalKind==='BOOLEAN'?'boolean':n.literalKind==='SCALAR'?'scalar':n.literalKind==='TEXT'?'text':/[.eE]/.test(n.value??'')&&!/^0[xXbBoO]/.test(n.value??'')?'rational':'integer';
  const origin=env[key],symbol=this.bindings.symbols.get(origin);if(!symbol||symbol.category!=='type'){this.report(n,'E_LITERAL_ENVIRONMENT','type','Literal origin is absent from the supplied interfaces','unresolved');return unknown('literal origin');}
  if(expected?.tag==='atom'&&['integer','rational'].includes(key)){
   const target=this.bindings.symbols.get(expected.origin);const core=this.environment.modules.find(m=>m.name==='Core');
   if(core?.bindings.some(b=>b.origin===expected.origin)&&['Integer','Natural','Byte','Rational'].includes(target?.name??'')){
    if(key==='rational'&&target?.name!=='Rational'){this.report(n,'E_LITERAL_RANGE','type','A rational literal has no implicit integral conversion');return expected;}
    if(target?.name==='Natural'||target?.name==='Byte'){try{const v=BigInt(n.value!);if(v<0n||(target.name==='Byte'&&v>255n))this.report(n,'E_LITERAL_RANGE','type','Literal is outside its expected descriptor');}catch{this.report(n,'E_LITERAL_RANGE','type','Literal is not an exact integer');}}
    return expected;
   }
  }
  return atom(origin);
 }
 private recordValue(n:SyntaxNode,v:TypedValue):TypedValue {this.expressionTypes.set(n,v);return v;}
 private suppliedConstructor(s:BindingSymbol,b:InterfaceBinding):TypeTerm {
  const actual=this.signature(s),v=b.constructorView!;
  if(actual.tag!=='callable'||!s.owner)return unknown('invalid supplied constructor');
  const gs=this.genericParameters.get(s.owner)??[];
  if(gs.length!==v.arguments.length)return unknown('invalid supplied constructor arity');
  const view=substitute(actual,new Map(gs.map((g,i)=>[g.origin,v.arguments[i]])));
  const derived=view.tag==='callable'?{...view,generics:b.generics??[]}:view;
  return b.type&&sameShape(derived,b.type)?retainConditions(derived,b.type):derived;
 }
 private constructorPath(s:BindingSymbol,access?:Access):TypeTerm {
  const alias=access?.alias;
  if(access?.view)return this.suppliedConstructor(s,access.view);
  const actual=this.signature(s);
  if(!alias||actual.tag!=='callable')return actual;
  const owner=this.bindings.symbols.get(s.owner!)!,n=alias.node!;
  const gs=this.genericParameters.get(alias.origin)??[];
  const target=this.expandAliases(this.alias(alias));
  if(nominalHead(target)!==owner.origin){this.report(n,'E_CONSTRUCTOR_VIEW','type','Alias does not supply the original constructor owner');return unknown('constructor owner');}
  const args=typeArguments(target),ownerGs=this.genericParameters.get(owner.origin)??[];
  if(args.length!==ownerGs.length){this.report(n,'E_CONSTRUCTOR_VIEW','type','Alias constructor requires a fully formed owner descriptor');return unknown('constructor owner application');}
  const view=substitute(actual,new Map(ownerGs.map((g,i)=>[g.origin,args[i]])));
  return view.tag==='callable'?{...view,generics:gs}:view;
 }
 private mergedConstructor(s:BindingSymbol,access?:Access):TypeTerm|undefined {
  if(!access?.constructorPaths)return this.constructorPath(s,access);
  const [first,...rest]=access.constructorPaths.map(a=>this.normalise(this.constructorPath(s,a)));
  if(!rest.every(t=>sameShape(first,t)))return;
  return rest.reduce(retainConditions,first);
 }
 private constructorView(n:SyntaxNode,s:BindingSymbol):TypeTerm {
  const r=this.bindings.resolve(n);
  return this.mergedConstructor(s,r.access[0])??unknown('ambiguous constructor view');
 }
 private checkConstructorPaths():void {
  // A tag is unique by owner. Its paths can still describe incompatible
  // specialisations. Resolve them before any call can contribute operands.
  const incompatible=(a?:Access)=>a?.constructorPaths&&!this.mergedConstructor(a.symbol,a);
  for(const scope of this.bindings.scopes)for(const c of scope.bindings.values()){
   if(c.values.size<2)continue;
   const [a]=this.bindings.combinedPaths([...c.values.values()]);
   if(incompatible(a)&&c.imports.length)this.report(c.imports[0].node,'E_IMPORT_CONFLICT','binding',
    'Competing constructor specialisations for '+c.name,'established-ambiguity');
  }
  for(const m of this.bindings.modules.values())for(const [name,paths] of m.public){
   if(paths.length<2)continue;
   const [a]=this.bindings.combinedPaths(paths);
   if(incompatible(a)&&m.exports.length)this.report(m.exports[0],'E_NAME_AMBIGUOUS','binding',
    'Competing public constructor specialisations for '+name,'established-ambiguity');
  }
  for(const [ref,r] of this.bindings.references){
   if(r.status!=='resolved'||!incompatible(r.access[0]))continue;
   r.status='ambiguous';
   const record=this.bindings.referenceRecords.find(x=>x.span===ref.span&&x.source===this.scope(ref).source);
   if(record)record.status='ambiguous';
   this.report(ref,'E_NAME_AMBIGUOUS','binding','Several constructor specialisations resolve '+ref.name,'established-ambiguity');
  }
 }
 private referenceValue(n:SyntaxNode):TypedValue {
  const s=this.reference(n);if(!s)return {type:unknown('unresolved value reference'),value:{kind:'unresolved',name:n.name,children:[]}};
  if(['type','record','variant','alias','generic','structure','kind','namespace','group-declaration','semantics','effect'].includes(s.category)){this.report(n,'E_VALUE_CATEGORY','type',`${s.name} is not an ordinary value at this position`);return {type:unknown('not an ordinary value'),value:{kind:'reference',origin:s.origin,children:[]}};}
  if(s.category==='let')return this.checkValue(s);
  const t=s.category==='constructor'?this.constructorView(n,s):this.signatures.get(s.origin)??this.signature(s);
  return {type:t,value:{kind:'reference',origin:s.origin,children:[]}};
 }
 private checkValue(s:BindingSymbol):TypedValue {
  const previous=this.values.get(s.origin);if(previous)return previous;const n=s.node!;
  if(this.checking.has(s.origin)){
   this.require(n,'recursive-interpretation','D.8',{origin:s.origin,group:this.bindings.recursiveGroups.get(s)?.span});
   if(!n.result)this.report(n,'E_CYCLIC_TYPE_UNRESOLVED','type','A cyclic value needs an established result description','unresolved');
   return {type:this.signatures.get(s.origin)??unknown('cyclic unannotated value'),value:{kind:'reference',origin:s.origin,children:[]}};
  }
  this.checking.add(s.origin);const expected=n.result?this.descriptor(n.result):undefined;
  const v=n.body?this.infer(n.body,expected,{pure:true}):{type:unknown('missing value body'),value:{kind:'unresolved',children:[]}};
  this.checking.delete(s.origin);this.values.set(s.origin,v);this.signatures.set(s.origin,v.type);this.checked.add(s.origin);this.declaredValues.add(s.origin);return v;
 }
 /** Nonpublishing synthesis used to collect all immediate-argument constraints before checking. */
 private probe(n:SyntaxNode,active=new Set<SyntaxNode>()):TypeTerm|undefined {
  if(active.has(n))return;active=new Set(active).add(n);n=base(n);
  if(n.kind==='literal')return this.literal(n);
  if(n.kind==='reference'){
   const s=this.reference(n);if(!s)return;
   if(s.category==='let')return this.checkValue(s).type;
   return s.category==='constructor'?this.constructorView(n,s):this.signatures.get(s.origin);
  }
  if(n.kind==='lambda')return this.lambdaSignature(n);
  if(n.kind==='field'){
   const t=this.probe(n.children![0],active);if(!t)return;return this.fieldType(t,n.name!,n,false);
  }
  if(n.kind==='if'){
   const ts=n.children!.slice(1).map(c=>this.probe(c,active)).filter((t):t is TypeTerm=>!!t&&t.tag!=='unknown');
   if(ts.length===1)return ts[0];if(ts.length===2&&termKey(ts[0])===termKey(ts[1]))return ts[0];return;
  }
  if(n.kind==='local')return this.probe(n.body!,active);
  if(n.kind==='record-expression'){
   const d=this.descriptor(n.children![0]);return this.kinds.resolve(d.kind).tag==='base'&&kindKey(this.kinds.resolve(d.kind))==='Type'?d:undefined;
  }
  if(n.kind==='generic'){
   const f=this.probe(n.children![0],active);if(f?.tag!=='callable')return;
   const args=n.children!.slice(1).map(a=>this.descriptor(a));if(args.length!==f.generics.length)return;
   return substitute(f,new Map(f.generics.map((g,i)=>[g.origin,args[i]])));
  }
  if(n.kind==='call'){
   const target=base(n.children![0]),f=this.probe(target.kind==='generic'?target.children![0]:target,active);if(f?.tag!=='callable')return;
   const solver=new TypeSolver(this.kinds,t=>this.expandAliases(t)),explicit=target.kind==='generic'?target.children!.slice(1).map(a=>this.descriptor(a)):[];
   if(explicit.length>f.generics.length)return;
   const env=new Map(f.generics.map((g,i)=>[g.origin,explicit[i]??({tag:'meta',id:`probe:${this.fresh++}:${g.origin}`,kind:g.kind,scope:this.rigidScope(n)} as TypeTerm)]));
   const inst=substitute(f,env);if(inst.tag!=='callable'||inst.parameters.length!==n.children!.length-1)return;
   const ts=n.children!.slice(1).map(a=>this.probe(a,active));
   for(let i=0;i<ts.length;i++)if(ts[i]&&solver.unify(ts[i]!,inst.parameters[i])==='conflict')return;
   const r=solver.resolve(inst.result);return freeMetas(r).length||r.tag==='unknown'?undefined:r;
  }
  if(n.kind==='operator-chain'){
   const group=this.groups.get(n);if(!group)return;
   // Each tree is one complete grouping assignment. A missing descriptor
   // leaves an assignment possible. Only an independent operand conflict
   // removes it. No expected result is passed into this calculation.
   type Probe=TypeTerm|undefined|null; // unknown, or null for an impossible assignment
   const consensus=(values:Probe[]):Probe=>{
    const possible=values.filter(v=>v!==null);if(!possible.length)return null;
    const first=possible[0];return first&&possible.every(t=>t&&termKey(t)===termKey(first))?first:undefined;
   };
   const leaves=new Map<SyntaxNode,TypeTerm|undefined>();
   const inspect=(tree:GroupingTree):Probe=>{
    if(tree.kind==='operand'){
     if(!leaves.has(tree.node))leaves.set(tree.node,this.probe(tree.node,active));
     return leaves.get(tree.node);
    }
    const inputs=tree.children.map(inspect);if(inputs.includes(null))return null;
    return consensus(tree.origins.map((origin):Probe=>{
     if(LOGICAL_OPERATORS.some(o=>o.origin===origin&&o.glyph===tree.operator.value))return PROPOSITION;
     const symbol=this.operatorSymbol(origin,n),signature=symbol&&this.signatures.get(symbol.origin);
     if(signature?.tag!=='callable'||signature.generics.length)return;
     if(signature.parameters.length!==inputs.length)return null;
     for(const [i,input] of inputs.entries()){
      if(!input||input.tag==='unknown'||freeMetas(input).length||input.tag==='callable'&&input.generics.length)continue;
      const child=tree.children[i],parameter=signature.parameters[i];
      // Numeric literals may take a contextual descriptor at final checking.
      if(child.kind==='operand'&&base(child.node).literalKind==='NUMBER')continue;
      if(parameter.tag==='proposition'&&input.tag==='atom'&&input.origin===this.environment.literals?.boolean)continue;
      const solver=new TypeSolver(new KindSolver(),t=>this.expandAliases(t));
      if(solver.unify(input,parameter)==='conflict')return null;
     }
     return signature.result;
    }));
   };
   return consensus((this.alternatives.get(n)??[group]).map(inspect))??undefined;
  }
  return;
 }
 private localSolver(n:SyntaxNode):TypeSolver {
  return new TypeSolver(this.kinds,t=>this.normalise(t),(a,b)=>{
   const site=this.scope(n);
   const use=canonicalInterfaceDigest({source:site.source,span:n.span,path:lexicalPath(site),
    inputs:this.sources.map(s=>[s.source,s.sourceSha256]),interfaces:this.environment.modules.map(interfaceDigest),
    literals:this.environment.literals,locks:this.environment.lock});
   return checkStructureEquality(a,b,site.id,use,this.operatorOptions);
  });
 }
 /** Only names resolving at this use, including qualified public namespace paths. */
 private visibleDescriptors(n:SyntaxNode):TypeTerm[]{
  const result=new Map<string,TypeTerm>(),scope=this.scope(n),visited=new Set<string>();
  const visit=(name:string)=>{
   const r=this.bindings.lookup(scope,name);if(r.status!=='resolved')return;
   const s=r.access[0].symbol;
   if(s.category==='namespace'&&s.module&&!visited.has(s.module)){
    visited.add(s.module);for(const key of this.bindings.modules.get(s.module)?.public.keys()??[])visit(name+'::'+key);
   }
   if(!['generic','alias','type','axis','record','variant','structure'].includes(s.category)||this.aliasInvalid.has(s.origin))return;
   const k=this.headKinds.get(s.origin)??this.genericKinds.get(s.origin);if(!k||!this.kinds.complete(k))return;
   result.set(s.origin,this.normalise(this.describeSymbol(s,n)));
  };
  for(let at:LexicalScope|undefined=scope;at;at=at.parent)for(const key of at.bindings.keys())visit(key);
  for(const m of this.bindings.modules.values())for(const key of m.public.keys())visit(m.name+'::'+key);
  return [...result].sort(([x],[y])=>x.localeCompare(y)).map(([,t])=>t);
 }
 // Equal on arbitrary fresh arguments proves a definition. One concrete
 // counterexample proves a distinction. Failure of either test proves neither.
 private distinguish(a:TypeTerm,b:TypeTerm,visible:TypeTerm[]):'same'|'different'|'open'{
  const check=new TypeSolver(new KindSolver(),t=>this.normalise(t));
  if(check.definitionallyEqualConstructors(a,b))return 'same';
  const domains:Kind[]=[];let k=a.kind;
  while(k.tag==='arrow'){domains.push(k.from);k=k.to;}
  let budget=128;
  const witness=(args:TypeTerm[]):boolean=>{
   if(--budget<0)return false;
   if(args.length===domains.length){
    const c=new TypeSolver(new KindSolver(),t=>this.normalise(t));
    return c.unify(application(a,args,k),application(b,args,k))==='conflict';
   }
   return visible.some(v=>budget>0&&kindKey(v.kind)===kindKey(domains[args.length])&&witness([...args,v]));
  };
  return witness([])?'different':'open';
 }
 /** Replay the complete local problem for each visible head/prefix. No branch
  * adds equations to the live solver until a unique interpretation is proved. */
 private constructorInference(n:SyntaxNode,env:Map<string,TypeTerm>,patterns:TypeTerm[],actual:(TypeTerm|undefined)[],
    result:TypeTerm,expected:TypeTerm|undefined,literals:(SyntaxNode|undefined)[]=[],publish=true):Alternatives|undefined {
  const used=(t:TypeTerm,id:string):boolean=>t.tag==='apply'?
   (t.head.tag==='rigid'&&t.head.origin===id)||used(t.head,id)||t.arguments.some(x=>used(x,id)):
   t.tag==='callable'&&(t.parameters.some(x=>used(x,id))||used(t.result,id));
  const heads=[...env].filter(([id,v])=>v.tag==='meta'&&v.kind.tag==='arrow'&&[...patterns,result].some(t=>used(t,id)));
  if(!heads.length)return;
  const visible=this.visibleDescriptors(n),scope=this.rigidScope(n);
  const choices=heads.map(([id,v])=>visible.flatMap(head=>{
   const prefix:TypeTerm[]=[];let kind=head.kind;
   while(kindKey(kind)!==kindKey(v.kind)&&kind.tag==='arrow'){
    prefix.push({tag:'meta',kind:kind.from,id:'trial:'+id+':'+prefix.length,scope});kind=kind.to;
   }
   if(kindKey(kind)!==kindKey(v.kind))return [];
   return [application(head,prefix,kind)];
  }));
  const witnesses:Record<string,TypeTerm>[]=[];
  const available=(i:number)=>{
   const t=actual[i];
   return !!literals[i]||!!t&&!hasUnknown(t)&&!freeMetas(t).length&&!(t.tag==='callable'&&t.generics.length);
  };
  const partial=patterns.some((_,i)=>!available(i));
  let open=false,budget=2048;
  const candidate=new Map(env);
  const admit=(values:Record<string,TypeTerm>)=>{
   for(const prior of witnesses){
    const tests=Object.keys(prior).map(key=>this.distinguish(prior[key],values[key],visible));
    if(!tests.includes('different')){if(tests.includes('open'))open=true;return;}
   }
   witnesses.push(values);
  };
  const trial=(depth:number)=>{
   if(--budget<0){open=true;return;}
   if(depth<heads.length){
    for(const value of choices[depth]){
     candidate.set(heads[depth][0],value);trial(depth+1);
     if(witnesses.length>=2||budget<0)break;
    }
    return;
   }
   const solver=this.localSolver(n),ps=patterns.map(t=>this.normalise(substitute(t,candidate)));
   const eq=(l:TypeTerm,r:TypeTerm)=>solver.unify(l,r,'constructor interpretation');
   // E0 is the restriction to established descriptors. Completion is checked in apply or constructRecord.
   if(expected)eq(this.normalise(substitute(result,candidate)),expected);
   ps.forEach((p,i)=>{
    if(literals[i])return;
    const t=actual[i];
    if(!t||!available(i))return;
    eq(p,t);
   });
   // Take the same snapshot for every default. A speculative candidate
   // cannot publish range diagnostics for a subsequently rejected branch.
   const defaults=literals.map((lit,i)=>lit&&ps[i]?this.trialLiteral(lit,solver.resolve(ps[i])):undefined);
   defaults.forEach((t,i)=>{if(t)eq(ps[i],t);});
   const answer=solver.solve([],Array.from(candidate.values()));
   if(answer.status==='conflict')return;
   if(answer.residual.length){open=true;return;}
   if(answer.status==='unresolved'){
    const possible=this.ambiguityWitnesses(candidate,solver,n);
    for(const w of possible)admit(w);
    open=true;return;
   }
   const values=Object.fromEntries([...candidate].map(([id,t])=>[id,solver.resolve(t)]));
   const replay=this.localSolver(n);
   const resolved=new Map(Object.entries(values));
   const matches=(p:TypeTerm,a:TypeTerm)=>replay.unify(this.normalise(substitute(p,resolved)),a,'replay')==='solved';
   if(!patterns.every((p,i)=>!available(i)||matches(p,(defaults[i]??actual[i])!))||expected&&!matches(result,expected)){open=true;return;}
   admit(values);
  };
  trial(0);
  // Two partial solutions need not extend to two full applications.
  if(partial&&witnesses.length>=2){open=true;witnesses.length=0;}
  const status:Alternatives['status']=witnesses.length>=2?'ambiguous':open?'unresolved':witnesses.length?'solved':'conflict';
  if(status==='solved')for(const [key,value] of Object.entries(witnesses[0]))env.set(key,value);
  if(status!=='solved'&&publish){
   if(status==='ambiguous'){
    const d=this.report(n,'E_GENERIC_AMBIGUOUS','type','Distinct admissible constructor instantiations satisfy the local equations','established-ambiguity');
    if(d)d.evidence=witnesses.map(substitution=>({substitution}));
   }
   else if(status==='unresolved'){
    const d=this.report(n,'E_CONSTRUCTOR_UNIQUENESS','type','A constructor interpretation remains unresolved','unresolved');
    if(d&&budget<0)d.capability={kind:'resource-limit',detail:'Constructor search budget exhausted'};
   }
   else this.report(n,'E_TYPE_CONFLICT','type','No visible constructor satisfies the local equations');
   this.require(n,'constructor-uniqueness','G.8',{status,witnesses,exhausted:budget<0});
  }
  return {status,witnesses};
 }
 private trialLiteral(n:SyntaxNode,expected:TypeTerm):TypeTerm{
  const d=this.literal(n);
  if(d.tag!=='atom'||expected.tag!=='atom'||![this.environment.literals?.integer,this.environment.literals?.rational].includes(d.origin))return d;
  const target=this.bindings.symbols.get(expected.origin);
  if(!this.environment.modules.find(m=>m.name==='Core')?.bindings.some(b=>b.origin===expected.origin))return d;
  if(target?.name==='Rational')return expected;
  if(d.origin!==this.environment.literals?.integer)return d;
  if(target?.name==='Integer')return expected;
  if(target?.name==='Natural'||target?.name==='Byte'){
   try{const x=BigInt(n.value!);if(x>=0n&&(target.name==='Natural'||x<=255n))return expected;}catch{return d;}
  }
  return d;
 }
 private instantiate(f:Extract<TypeTerm,{tag:'callable'}>,n:SyntaxNode,explicit:SyntaxNode[],_solver:TypeSolver,origin?:string):{type:Extract<TypeTerm,{tag:'callable'}>;arguments:Map<string,TypeTerm>;invalid:boolean;formation:EquationOutcome} {
  let formation:EquationOutcome=origin?this.formation.get(origin)??'solved':'solved';
  if(explicit.length>f.generics.length)formation='conflict';
  if(explicit.length>f.generics.length)this.report(n,'E_GENERIC_ARITY','kind',`Expected at most ${f.generics.length} generic arguments, received ${explicit.length}`);
  const env=new Map<string,TypeTerm>();for(const [i,g] of f.generics.entries()){
   const value=explicit[i]?this.descriptor(explicit[i]):{tag:'meta' as const,id:`call:${this.scope(n).source}:${n.span.start}:${this.fresh++}:${g.origin}`,kind:g.kind,scope:this.rigidScope(n)};
   formation=combine(formation,this.kindConstraint(explicit[i]??n,value.kind,g.kind));
   if(explicit[i])formation=combine(formation,this.formationAt(explicit[i]));
   if(!this.kinds.complete(g.kind)||hasUnknown(value))formation=combine(formation,'unresolved');
   env.set(g.origin,value);
  }
  return {type:substitute(f,env) as Extract<TypeTerm,{tag:'callable'}>,arguments:env,invalid:formation!=='solved',formation};
 }
 private ambiguityWitnesses(parameters:Map<string,TypeTerm>,solver:TypeSolver,n:SyntaxNode):Record<string,TypeTerm>[] {
  const metas=new Map<string,Extract<TypeTerm,{tag:'meta'}>>();
  const visit=(t:TypeTerm)=>{t=solver.resolve(t);if(t.tag==='meta')metas.set(t.id,t);else if(t.tag==='apply'){visit(t.head);t.arguments.forEach(visit);}else if(t.tag==='callable'){t.parameters.forEach(visit);visit(t.result);}};
  parameters.forEach(visit);if(!metas.size||metas.size>4)return [];
  const candidates=this.visibleDescriptors(n).filter(c=>c.tag==='atom'&&c.injective!==false&&kindKey(c.kind)!=='Structure'&&['type','record','variant','axis'].includes(this.bindings.symbols.get(c.origin)?.category??''));
  const vars=[...metas.values()],choices=vars.map(v=>candidates.filter(c=>kindKey(c.kind)===kindKey(v.kind)).slice(0,6));
  if(choices.some(c=>!c.length))return [];
  const results:Record<string,TypeTerm>[]=[],picked=new Map<string,TypeTerm>();let tried=0;
  const search=(i:number)=>{
   if(results.length>=2||tried>=256)return;
   if(i<vars.length){for(const c of choices[i]){picked.set(vars[i].id,c);search(i+1);if(results.length>=2)break;}picked.delete(vars[i].id);return;}
   tried++;const check=this.localSolver(n);
   for(const e of solver.equations){const l=replaceMetas(solver.resolve(e.left),picked),r=replaceMetas(solver.resolve(e.right),picked);if(check.unify(l,r,e.reason)!=='solved')return;}
   const candidate=Object.fromEntries([...parameters].map(([id,t])=>[id,replaceMetas(solver.resolve(t),picked)]));
   if(Object.values(candidate).some(t=>freeMetas(t).length))return;
   // Candidates differ only at known nominal constructors/axes; no arbitrary structural inequality is asserted.
   if(!results.length||Object.keys(candidate).some(key=>this.distinguish(candidate[key],results[0][key],candidates)==='different'))results.push(candidate);
  };search(0);return results;
 }
 private apply(n:SyntaxNode,target:TypedValue,args:SyntaxNode[],explicit:SyntaxNode[],expected:TypeTerm|undefined,context:Context,applicationKind:'call'|'proof-application'='call'):TypedValue {
  const f=target.type;
  if(f.tag!=='callable'){for(const a of args)this.infer(a,undefined,context);if(f.tag!=='unknown')this.report(n,'E_NOT_CALLABLE','type','The target has no callable interface');return {type:unknown('not callable'),value:{kind:'call',children:[target.value]}};}
  if(f.category==='operation'&&context.pure)this.report(n,'E_PURITY','effect','A pure expression cannot invoke an observable operation');
  if(args.length!==f.parameters.length)this.report(n,'E_CALL_ARITY','type',`Expected ${f.parameters.length} arguments, received ${args.length}`);
  const solver=context.solver??this.localSolver(n),inst=this.instantiate(f,n,explicit,solver,target.value.origin);
  const preliminary=args.map(a=>this.probe(a)),literals=args.map(a=>base(a).kind==='literal'?base(a):undefined);
  const choice:Alternatives|undefined=inst.invalid||args.length!==f.parameters.length?{status:args.length!==f.parameters.length?'conflict':inst.formation,witnesses:[]}:
   this.constructorInference(n,inst.arguments,f.parameters,preliminary,f.result,expected,literals);
  const form=choice?.status==='solved'?this.normalise(substitute(f,inst.arguments)) as typeof inst.type:inst.type;
  const before=solver.trace.length;let status:EquationOutcome='solved';
  // Proposition interpretation admits the supplied Boolean descriptor. Let
  // immediate value arguments determine a generic result before that judgement.
  const deferredProposition=expected?.tag==='proposition'&&freeMetas(form.result).length>0;
  if(expected&&!deferredProposition)status=combine(status,this.constrain(n,form.result,expected,solver,'immediate expected result'));
  // Every directly known argument contributes before any unresolved nested call is instantiated.
  for(let i=0;i<args.length&&i<form.parameters.length;i++)if(preliminary[i]&&!freeMetas(preliminary[i]!).length&&preliminary[i]!.tag!=='unknown'){
    // Literals obtain a type from their admitted immediate expectation, rather than a guessed conversion.
    if(base(args[i]).kind==='literal')continue;
    // A generic callable is instantiated in the immediate callable context below.
    // Its universally bound signature cannot be equated to that monomorphic instance.
    if(preliminary[i]!.tag==='callable'&&(preliminary[i] as Extract<TypeTerm,{tag:'callable'}>).generics.length)continue;
    status=combine(status,this.constrain(args[i],preliminary[i]!,form.parameters[i],solver,'immediate argument constraint'));
  }
  // Literal defaults also constrain an otherwise unsolved parameter. Known numeric expectations are honoured.
  const defaults=literals.map((a,i)=>a&&form.parameters[i]?this.literal(a,solver.resolve(form.parameters[i])):undefined);
  defaults.forEach((t,i)=>{if(t)status=combine(status,this.constrain(args[i],t,form.parameters[i],solver,'literal argument'));});
  const values:TypedValue[]=[];
  for(let i=0;i<args.length;i++){
    // If constructor selection is open, nominal decomposition in the recovery
    // solver cannot pick an interpretation for a dependent direct argument.
    const formal=form.parameters[i];
    const deferred=choice&&choice.status!=='solved'&&formal&&freeMetas(formal).length&&!preliminary[i];
    const expectation=deferred?unknown('unestablished direct parameter'):formal?solver.resolve(formal):undefined;
    const v=this.infer(args[i],expectation,{...context,solver});values.push(v);
    if(expectation)status=combine(status,solver.unify(v.type,expectation,'completed argument'));
  }
  if(expected&&deferredProposition)status=combine(status,this.constrain(n,solver.resolve(form.result),expected,solver,'immediate proposition result'));
  const substitutions=new Map([...inst.arguments].map(([k,v])=>[k,solver.resolve(v)]));
  if([...substitutions.values()].some(v=>freeMetas(v).length||v.tag==='unknown'))status=combine(status,'unresolved');
  const result=solver.resolve(form.result),value:ValueLink={kind:applicationKind,source:this.scope(n).source,span:n.span,children:[target.value,...values.map(v=>v.value)],generics:Object.fromEntries([...substitutions].map(([k,v])=>[k,termKey(v)])),typeSubstitution:Object.fromEntries(substitutions)};
  const call:CallResolution={source:this.scope(n).source,span:n.span,target:target.value,status,substitution:Object.fromEntries(substitutions),result,constraints:solver.trace.slice(before)};this.calls.push(call);this.pendingCalls.push({node:n,call,solver,parameters:inst.arguments,result:form.result,value,failure:choice?.status==='solved'?undefined:choice});
  this.require(n,applicationKind==='proof-application'?'proof-application':'invocation-contract',applicationKind==='proof-application'?'F.5':'D.6.1',{target:target.value,arguments:values.map(v=>v.value),argumentTypes:values.map(v=>v.type),substitution:call.substitution,contracts:form.contracts},applicationKind==='proof-application'?'static-required':'governing-rule-required');
  return {type:result,value};
 }
 private fieldType(subject:TypeTerm,label:string,n:SyntaxNode,diagnose=true):TypeTerm|undefined {
  const head=nominalHead(subject),s=head?this.bindings.symbols.get(head):undefined;
  if(!s)return;
  if(diagnose&&!this.bindings.representationVisible(this.scope(n),s.origin)){this.report(n,'E_REPRESENTATION_ACCESS','type',`The representation of ${s.name} is hidden`);return unknown('hidden representation');}
  const field=this.bindings.members.get(s.origin)?.get(label);
  const fields=s.external?.representation==='record'?s.external.fields:undefined;
  const raw=field?.category==='field'?this.signatures.get(field.origin):fields&&Object.hasOwn(fields,label)?fields[label]:undefined;
  if(!raw){if(diagnose)this.report(n,'E_RECORD_FIELD','type',`No accessible record field ${label} belongs to ${s.name}`);return;}
  const gs=this.genericParameters.get(s.origin)??[],args=typeArguments(subject);
  return substitute(raw,new Map(gs.map((g,i)=>[g.origin,args[i]??unknown('missing owner argument',g.kind)])));
 }
 private lambdaSignature(n:SyntaxNode):TypeTerm {
  const p=(n.parameters??[]).map(p=>{const t=this.descriptor(p.annotation!);this.kindConstraint(p,t.kind,TYPE);const s=this.parameterSymbol(p);if(s)this.signatures.set(s.origin,t);return t;});
  const r=this.descriptor(n.result!);this.kindConstraint(n.result!,r.kind,TYPE);return callable(p,r,'fn',[],[],this.contract(n,this.scope(n).id));
 }
 private retainResultInterface(result:TypeTerm,origin:string,n:SyntaxNode):TypeTerm {
  if(result.tag!=='callable')return result;
  const signature=this.bindings.callableScopes.get(n),bindings=signature?[...signature.bindings.values()].flatMap(c=>c.direct.map(a=>a.symbol.origin)):[];
  const reference:ContractReference={origin:`${origin}/result`,mode:'latent',source:this.scope(n).source,start:n.span.start,end:n.span.end,bindings};
  return {...result,contracts:[...result.contracts,reference],result:this.retainResultInterface(result.result,`${origin}/result`,n)};
 }
 private retainCallable(declared:TypeTerm,actual:TypeTerm):TypeTerm {
  if(declared.tag!=='callable'||actual.tag!=='callable')return declared;
  const contracts=[...new Map([...declared.contracts,...actual.contracts].map(c=>[c.origin+':'+c.mode,c])).values()];
  return {...declared,contracts,result:this.retainCallable(declared.result,actual.result)};
 }
 private constructRecord(n:SyntaxNode,expected:TypeTerm|undefined,context:Context):TypedValue {
  let d=this.descriptor(n.children![0]);
  const seed=nominalHead(d),alias=seed?this.bindings.symbols.get(seed):undefined;
  if(alias?.category==='alias'){
   // Instantiate the alias binders once. Distinct owner slots may depend
   // on the same binder, or in an order different from the source spelling.
   const args=typeArguments(d),parameters=this.genericParameters.get(alias.origin)??[];
   d=this.expandAliases(substitute(this.alias(alias),new Map(parameters.map((g,i)=>[g.origin,args[i]??
      {tag:'meta' as const,id:`record-alias:${this.fresh++}:${g.origin}`,kind:g.kind,scope:this.rigidScope(n)}]))));
  }
  const head=nominalHead(d),s=head?this.bindings.symbols.get(head):undefined;
  const fs=n.children?.find(c=>c.kind==='field-initialisers')?.children??[];
  if(!s||!(s.category==='record'||s.external?.representation==='record')){
   for(const f of fs)if(f.body)this.infer(f.body,undefined,context);
   if(d.tag!=='unknown')this.report(n,'E_RECORD_TYPE','type','Record construction requires a nominal record descriptor');return {type:unknown('record descriptor'),value:{kind:'record',children:[]}};
  }
  if(!this.bindings.representationVisible(this.scope(n),s.origin))this.report(n,'E_REPRESENTATION_ACCESS','type',`The representation of ${s.name} is hidden`);
  const gs=this.genericParameters.get(s.origin)??[],given=typeArguments(d),solver=context.solver??this.localSolver(n),env=new Map<string,TypeTerm>();
  for(const [i,g] of gs.entries())env.set(g.origin,given[i]??{tag:'meta',id:`record:${this.fresh++}:${g.origin}`,kind:g.kind,scope:this.rigidScope(n)});
  const originalType=application(atom(s.origin,this.headKinds.get(s.origin)??TYPE),gs.map(g=>rigid(g.origin,g.kind)),TYPE);
  const fields=s.external?.fields??Object.fromEntries([...(this.bindings.members.get(s.origin)??[])].filter(([,m])=>m.category==='field').map(([name,m])=>[name,this.signatures.get(m.origin)!]));
  // Only declared labels are product positions, including names such
  // as constructor or toString that also occur on the host prototype.
  const fieldAt=(name:string)=>Object.hasOwn(fields,name)?fields[name]:undefined;
  const supplied=fs.filter(f=>f.body&&fieldAt(f.name!));
  const selection=this.constructorInference(n,env,supplied.map(f=>fieldAt(f.name!)!),supplied.map(f=>this.probe(f.body!)),originalType,expected,
   supplied.map(f=>base(f.body!).kind==='literal'?base(f.body!):undefined));
  const type=substitute(originalType,env);
  if(expected)this.constrain(n,type,expected,solver,'record expected result');
  const labels=new Set<string>();for(const f of fs){if(labels.has(f.name!))this.report(f,'E_DUPLICATE_FIELD','type',`Field ${f.name} is supplied more than once`);labels.add(f.name!);if(!Object.hasOwn(fields,f.name!))this.report(f,'E_EXTRA_FIELD','type',`Unknown field ${f.name}`);}
  for(const label of Object.keys(fields))if(!labels.has(label))this.report(n,'E_MISSING_FIELD','type',`Required field ${label} is absent`);
  for(const f of fs){const declared=fieldAt(f.name!);if(!declared||!f.body)continue;const p=this.probe(f.body);if(p&&p.tag!=='unknown'&&base(f.body).kind!=='literal')this.constrain(f,p,substitute(declared,env),solver,'record field');}
  const defaults=supplied.filter(f=>base(f.body!).kind==='literal').map(f=>{
   const expected=substitute(fieldAt(f.name!)!,env);return {f,expected,t:this.literal(base(f.body!),solver.resolve(expected))};
  });
  for(const {f,t,expected} of defaults)this.constrain(f,t,expected,solver,'record literal field');
  const children:ValueLink[]=[];
  for(const f of fs)if(f.body){
   const declared=fieldAt(f.name!),formal=declared&&substitute(declared,env);
   const deferred=selection&&selection.status!=='solved'&&formal&&freeMetas(formal).length&&!this.probe(f.body);
   const t=deferred?unknown('unestablished record field'):formal?solver.resolve(formal):undefined;
   const v=this.infer(f.body,t,{...context,solver});children.push({kind:'field',name:f.name,children:[v.value]});
  }
  const resolved=solver.resolve(type);if(freeMetas(resolved).length)this.report(n,'E_GENERIC_UNRESOLVED','type','Record arguments are not determined by its immediate context','unresolved');
  this.require(n,'record-formation','5.5',{type:resolved,fields:children});return {type:resolved,value:{kind:'record',origin:s.origin,children}};
 }
 private commonBranchType(nodes:SyntaxNode[]):TypeTerm|undefined {
  const established=nodes.filter(n=>base(n).kind!=='literal').map(n=>this.probe(n)).filter((t):t is TypeTerm=>!!t&&t.tag!=='unknown');
  if(established.length)return established.slice().sort((a,b)=>termKey(a).localeCompare(termKey(b)))[0];
  const literals=nodes.filter(n=>base(n).kind==='literal').map(n=>this.literal(base(n)));
  if(!literals.length)return;
  // Numeric literals share an exact Rational context when one literal requires it.
  const rational=this.environment.literals?.rational,integer=this.environment.literals?.integer;
  if(literals.every(t=>t.tag==='atom'&&(t.origin===rational||t.origin===integer))&&literals.some(t=>t.tag==='atom'&&t.origin===rational))return atom(rational!);
  return literals.slice().sort((a,b)=>termKey(a).localeCompare(termKey(b)))[0];
 }
 private checkMatch(n:SyntaxNode,expected:TypeTerm|undefined,context:Context):TypedValue {
  const input=this.infer(n.children![0],undefined,context),origin=nominalHead(input.type),owner=origin?this.bindings.symbols.get(origin):undefined;
  const arms=n.children!.slice(1),names=owner?.external?.constructors?Object.keys(owner.external.constructors):owner?.category==='variant'?[...(this.bindings.members.get(owner.origin)?.keys()??[])]:undefined;
  if(!owner||!names){this.report(n,'E_MATCH_TYPE','type','Match requires an established variant type');for(const arm of arms){const body=arm.children!.at(-1)!;this.infer(body,expected,context);}return {type:unknown('variant type'),value:{kind:'match',children:[input.value]}};}
  // An explicit case may itself name the admitted constructor in its arm scope.
  const namedView=arms.some(arm=>{
   const ref=arm.children?.find(c=>c.kind==='reference'),access=ref&&this.bindings.resolve(ref);
   return access?.status==='resolved'&&access.access[0].symbol.owner===owner.origin&&access.access[0].representation;
  });
  if(!namedView&&!this.bindings.representationVisible(this.scope(n),owner.origin))this.report(n,'E_REPRESENTATION_ACCESS','type','Variant constructors are hidden by its public view');
  const used=new Set<string>();let defaults=0;
  const env=new Map((this.genericParameters.get(owner.origin)??[]).map((g,i)=>[g.origin,typeArguments(input.type)[i]??unknown('owner generic',g.kind)]));
  for(const arm of arms){
   if(arm.category==='else'){defaults++;continue;}
   const ref=arm.children!.find(c=>c.kind==='reference')!,ctor=this.reference(ref);
   if(!ctor||ctor.owner!==owner.origin||ctor.category!=='constructor'){this.report(arm,'E_MATCH_CONSTRUCTOR','type','Case does not name a constructor of the scrutinee type');continue;}
   if(used.has(ctor.origin))this.report(arm,'E_MATCH_DUPLICATE','type','Constructor has more than one arm');used.add(ctor.origin);
   const view=this.constructorView(ref,ctor),ct=this.signature(ctor);
   if(view.tag==='callable'){
    const scope=this.rigidScope(ref),solver=new TypeSolver(this.kinds,t=>this.expandAliases(t));
    const ps=new Map(view.generics.map(g=>[g.origin,{tag:'meta' as const,id:`match:${this.fresh++}:${g.origin}`,kind:g.kind,scope}]));
    this.constrain(ref,substitute(view.result,ps),input.type,solver,'constructor view owner');
   }
   const payload=ct.tag==='callable'?ct.parameters.map(p=>substitute(p,env)):[];
   const patterns=arm.children!.find(c=>c.kind==='pattern-bindings')?.children??[];
   if(payload.length!==patterns.length)this.report(arm,'E_MATCH_PAYLOAD','type','Pattern payload count does not match the constructor');
   for(let i=0;i<patterns.length;i++){const p=patterns[i],s=this.parameterSymbol(p);if(s)this.signatures.set(s.origin,payload[i]??unknown('payload arity'));}
  }
  if(defaults>1)this.report(n,'E_MATCH_DEFAULT','type','A match has more than one default arm');
  if(!defaults&&names.some(name=>!used.has(`${owner.origin}::${name}`)))this.report(n,'E_MATCH_EXHAUSTIVE','type','Match does not cover every visible constructor');
  const bodies=arms.map(a=>a.children!.at(-1)!);let common=expected;
  if(!common)common=this.commonBranchType(bodies);
  if(!common){this.report(n,'E_RESULT_UNRESOLVED','type','The match result descriptor needs an immediate expected context','unresolved');common=unknown('match result');}
  const values=bodies.map(b=>this.infer(b,common,context));return {type:values.reduce((r,x)=>this.retainCallable(r,x.type),common),value:{kind:'match',children:[input.value,...values.map(v=>v.value)]}};
 }
 private operatorSymbol(origin:string,consumer:SyntaxNode):BindingSymbol|undefined {
  const direct=this.bindings.symbols.get(origin);if(direct)return direct;
  if(origin.startsWith('$source::')){
   return this.bindings.symbols.get(`unit:${this.scope(consumer).source}::${origin.slice('$source::'.length)}`);
  }
  return this.bindings.symbols.get(`module:${origin}`);
 }
 private operatorGeneric(n:SyntaxNode):boolean {
  for(let scope:LexicalScope|undefined=this.scope(n);scope;scope=scope.parent)if(scope.node&&['fn','lambda','predicate','operator-declaration'].includes(scope.node.kind)&&((scope.node.parameters?.length??0)>0||(scope.node.genericParameters?.length??0)>0))return true;
  return false;
 }
 private selectSourceOperator(request:SourceOperatorRequest):OperatorSelection {
  if(this.operatorOptions.operatorResolver)return this.operatorOptions.operatorResolver(request);
  const scope={scope:request.scope,occurrence:`${request.source}:${request.operator.span.start}:${request.operator.span.end}`,domain:JSON.stringify(request.arguments.map(a=>({type:termKey(a.type),span:a.kind==='operand'?a.node.span:a.span}))),assumptions:{}};
  const candidates:OperatorCandidate[]=[],evidence:ScopedOperatorEvidence[]=[];
  for(const c of request.candidates){
   const clauses=c.definition?.children?.find(x=>x.kind==='applicability-clause')?.children??[];
   const parts=clauses.map(x=>base(x)),known=!!c.definition&&parts.every(x=>x.kind==='literal'&&x.literalKind==='BOOLEAN');
   const applicability:Formula=known?(parts.some(x=>x.value==='false')?falsity:truth):{tag:'atom',origin:`OperatorApplicability:${c.origin}:${scope.domain}`};
   candidates.push({...c,applicability,instance:JSON.stringify(c.substitution)});
   evidence.push({origin:c.origin,revision:c.revision,instance:JSON.stringify(c.substitution),scope,proposition:applicability,status:known?(applicability.tag==='false'?'refuted':'established'):'unresolved',provenance:[c.origin,c.revision,'E.1']});
  }
  return selectOperatorMeanings({scope,candidates,evidence,generic:request.generic});
 }
 private grouped(n:SyntaxNode,t:GroupingTree,expected:TypeTerm|undefined,context:Context):TypedValue {
  const source=this.scope(n).source,alternatives=this.alternatives.get(n)??[t],leaves=new Map<SyntaxNode,TypedValue>();
  const selections:OperatorSelection[]=[];let work=0;
  type Plan={tree?:OperatorTree;status:OperatorSelection['status'];origins:string[];reason?:string};
  const request=(operator:SyntaxNode,args:OperatorTree[],origins:string[],wanted?:TypeTerm):SourceOperatorRequest=>{
   const candidates:SourceOperatorCandidate[]=origins.flatMap(origin=>{
    const symbol=this.operatorSymbol(origin,n),signature=symbol&&(this.signatures.get(symbol.origin)??this.signature(symbol));if(!symbol||signature?.tag!=='callable')return [];
    const solver=new TypeSolver(this.kinds,x=>this.expandAliases(x)),env=new Map<string,TypeTerm>(signature.generics.map(g=>[g.origin,{tag:'meta' as const,id:`operator:${this.fresh++}:${g.origin}`,kind:g.kind,scope:this.rigidScope(n)}]));
    const choice=this.constructorInference(n,env,signature.parameters,args.map(a=>a.type),signature.result,origins.length===1?wanted:undefined,
     args.map(a=>a.kind==='operand'&&base(a.node).kind==='literal'?base(a.node):undefined),origins.length===1);
    const formed=this.normalise(substitute(signature,env)) as Extract<TypeTerm,{tag:'callable'}>;let status:EquationOutcome=formed.parameters.length===args.length?'solved':'conflict';
    args.forEach((a,i)=>{if(!formed.parameters[i])return;let actual=a.type;
     if(a.kind==='operand'&&base(a.node).kind==='literal')actual=this.literal(base(a.node),solver.resolve(formed.parameters[i]));
     if(actual.tag==='callable'&&actual.generics.length){const generics=new Map(actual.generics.map(g=>[g.origin,{tag:'meta' as const,id:`operator-callable:${this.fresh++}:${g.origin}`,kind:g.kind,scope:this.rigidScope(n)}]));actual={...substitute(actual,generics) as Extract<TypeTerm,{tag:'callable'}>,generics:[]};}
     status=combine(status,solver.unify(actual,formed.parameters[i],'operator operand'));});
    let substitution=Object.fromEntries([...env].map(([key,type])=>[key,solver.resolve(type)])),type=solver.resolve(formed) as Extract<TypeTerm,{tag:'callable'}>;
    // An expected descriptor can solve this candidate's variables but never exclude a competing origin.
    if(wanted&&status!=='conflict'&&Object.values(substitution).some(x=>freeMetas(x).length)){
     const contextual=new TypeSolver(this.kinds,x=>this.expandAliases(x));
     if(contextual.unify(type.result,wanted,'candidate result inference')!=='conflict'){type=contextual.resolve(type) as typeof type;substitution=Object.fromEntries(Object.entries(substitution).map(([key,value])=>[key,contextual.resolve(value)]));}
    }
    if(status!=='conflict'&&(Object.values(substitution).some(x=>freeMetas(x).length||x.tag==='unknown')||type.parameters.some(x=>x.tag==='unknown')))status='unresolved';
    if(choice&&choice.status!=='solved'){status=choice.status==='conflict'?'conflict':'unresolved';substitution={};}
    return [{origin:symbol.origin,revision:this.sources.find(s=>s.source===symbol.source)?.sourceSha256??this.environment.modules.find(m=>m.bindings.some(b=>b.origin===symbol.origin))?.revision??'unavailable',definition:symbol.node,signature:status,type,substitution}];
   });
   return {source,node:n,operator,scope:this.scope(n).id,generic:this.operatorGeneric(n),arguments:args,candidates};
  };
  const plan=(tree:GroupingTree,wanted?:TypeTerm):Plan=>{
   if(++work>20000)return {status:'unresolved',origins:[],reason:'Operator interpretation analysis budget reached'};
   if(tree.kind==='operand'){let value=leaves.get(tree.node);if(!value){const leaf=base(tree.node),probed=this.probe(leaf);value=leaf.kind==='reference'&&probed?.tag==='callable'&&probed.generics.length?this.referenceValue(leaf):this.infer(tree.node,undefined,context);leaves.set(tree.node,value);}return {status:'selected',origins:[],tree:{kind:'operand',node:tree.node,type:value.type}};}
   const children=tree.children.map(child=>plan(child)),failed=children.filter(x=>!x.tree);
   if(failed.length){const status=failed.some(x=>x.status==='contradictory')?'contradictory':failed.some(x=>x.status==='ambiguous')?'ambiguous':failed.some(x=>x.status==='refuted'||x.status==='invalid')?'refuted':'unresolved';return {status,origins:failed.flatMap(x=>x.origins),reason:failed.map(x=>x.reason).filter(Boolean).join('; ')};}
   const args=children.map(c=>c.tree!),spans=[tree.operator.span,...args.map(a=>a.kind==='operand'?a.node.span:a.span)];
   const first=spans.reduce((a,b)=>a.start<=b.start?a:b),span={...first,end:Math.max(...spans.map(s=>s.end))};
   if(tree.origins.every(x=>LOGICAL_OPERATORS.some(o=>o.origin===x&&o.glyph===tree.operator.value)))return {status:children.some(x=>x.status==='conditional')?'conditional':'selected',origins:tree.origins,tree:{kind:'application',source,span,operator:tree.operator,origin:tree.origins[0],origins:tree.origins,children:args,type:PROPOSITION,substitution:{},logical:tree.operator.value}};
   const query=request(tree.operator,args,tree.origins,wanted),selection=this.selectSourceOperator(query);selections.push(selection);
   const selected=query.candidates.find(c=>c.origin===selection.selectedOrigin);
   if(!selected||!['selected','conditional'].includes(selection.status))return {status:selection.status,origins:selection.viableOrigins,reason:selection.diagnostics.map(x=>x.reason).join('; ')};
   return {status:selection.status==='conditional'||children.some(x=>x.status==='conditional')?'conditional':'selected',origins:selection.viableOrigins,tree:{kind:'application',source,span,operator:tree.operator,origin:selected.origin,origins:selection.selectedOrigins,children:args,type:selected.type.result,substitution:selected.substitution,selection}};
  };
  const plans=alternatives.map(tree=>plan(tree,expected)),possible=plans.filter(p=>p.status!=='refuted'),resolved=possible.filter(p=>p.tree),pending=possible.filter(p=>!p.tree);
  const equivalent=(left:OperatorTree,right:OperatorTree):boolean=>{
   if(left.kind==='operand'||right.kind==='operand')return left.kind==='operand'&&right.kind==='operand'&&left.node===right.node;
   if(left.children.length!==right.children.length||!left.children.every((c,i)=>equivalent(c,right.children[i])))return false;
   if(left.logical||right.logical)return left.logical===right.logical;
   if(left.origin===right.origin&&JSON.stringify(left.substitution)===JSON.stringify(right.substitution))return true;
   const selection=this.selectSourceOperator(request(left.operator,left.children,[...new Set([...left.origins,...right.origins])]));selections.push(selection);
   return selection.status==='selected'&&selection.meaningClasses.length===1&&[left.origin,right.origin].every(origin=>selection.selectedOrigins.includes(origin));
  };
  let status:OperatorSelection['status']=!possible.length?'refuted':pending.some(p=>p.status==='contradictory')?'contradictory':pending.length?(resolved.length||pending.some(p=>p.status==='ambiguous')?'ambiguous':'unresolved'):resolved.slice(1).some(p=>!equivalent(resolved[0].tree!,p.tree!))?'ambiguous':resolved.some(p=>p.status==='conditional')?'conditional':'selected';
  if(possible.some(p=>p.status==='engine-failure'))status='engine-failure';
  else if(possible.some(p=>p.status==='invalid'))status='invalid';
  const chosen=['selected','conditional'].includes(status)?resolved[0]?.tree:undefined,origins=[...new Set(possible.flatMap(p=>p.origins))].sort();
  const record:SourceOperatorResolution={source,span:n.span,status,alternatives:alternatives.length,tree:chosen,selections,origins,reason:pending.map(p=>p.reason).filter(Boolean).join('; ')||undefined};this.operatorResolutions.push(record);
  this.require(n,'operator-applicability','E.5/E.6',{status,origins,alternatives:alternatives.length},'static-required');
  if(!chosen){
   this.report(n,status==='ambiguous'?'E_OPERATOR_AMBIGUOUS':status==='contradictory'?'E_OPERATOR_CONTRADICTION':status==='refuted'?'E_OPERATOR_INAPPLICABLE':status==='invalid'?'E_OPERATOR_INVALID':status==='engine-failure'?'E_OPERATOR_ENGINE':'E_OPERATOR_MEANING_UNRESOLVED','applicability',record.reason??(status==='ambiguous'?'Complete grouping assignments retain competing operator meanings':status==='refuted'?'No applicable operator meaning':'Operator meaning remains unresolved'),status==='ambiguous'?'established-ambiguity':status==='contradictory'?'established-contradiction':status==='refuted'||status==='invalid'?'established-invalidity':status==='engine-failure'?'engine-failure':'unresolved');
   return {type:unknown('operator selection'),value:{kind:'operator',source,span:n.span,children:[]}};
  }
  const call=elaborateOperatorTree(this.bindings,chosen,n);this.bindings.operatorApplications.set(n,call);
  const value=this.infer(call,expected,context);
  return {...value,value:{...value.value,kind:'operator',origin:chosen.kind==='application'?chosen.origin:undefined,source,span:n.span}};
 }
 infer(n:SyntaxNode,expected:TypeTerm|undefined,context:Context):TypedValue {
  let v:TypedValue;const solver=context.solver??this.localSolver(n);
  if(n.kind==='group')v=this.infer(n.children![0],expected,context);
  else if(n.kind==='literal')v={type:this.literal(n,expected&&solver.resolve(expected)),value:{kind:'literal',name:n.literalKind,source:this.scope(n).source,span:n.span,children:[]}};
  else if(n.kind==='reference'){
   v=this.referenceValue(n);
   if(v.type.tag==='callable'&&v.type.generics.length){
    if(expected?.tag==='callable'){
     v=this.callableValue(n,v.type,v.value,[],expected,solver);
    }else this.report(n,'E_GENERIC_UNRESOLVED','type','A generic callable requires explicit arguments or an immediate callable context','unresolved');
   }
  }else if(n.kind==='call'){
   const callee=base(n.children![0]),generic=callee.kind==='generic',target=generic?base(callee.children![0]):callee;
   const value=target.kind==='reference'?this.referenceValue(target):this.infer(target,undefined,context);
   v=this.apply(n,value,n.children!.slice(1),generic?callee.children!.slice(1):[],expected,context);
  }else if(n.kind==='generic'){
   const target=base(n.children![0]),value=target.kind==='reference'?this.referenceValue(target):this.infer(target,undefined,context);
   if(value.type.tag!=='callable'){this.report(n,'E_GENERIC_TARGET','type','Generic application needs a generic callable in this value position');v={type:unknown('generic target'),value:value.value};}
   else v=this.callableValue(n,value.type,value.value,n.children!.slice(1),expected,solver);
  }else if(n.kind==='lambda'){
   const t=this.lambdaSignature(n) as Extract<TypeTerm,{tag:'callable'}>;
   const body=this.infer(n.body!,t.result,{pure:true});this.checkClause(n);
   const captures=this.captureOrigins(n);
   v={type:{...t,result:this.retainCallable(t.result,body.type)},value:{kind:'lambda',origin:this.scope(n).id,source:this.scope(n).source,span:n.span,children:[body.value],bindings:Object.fromEntries(captures.map(o=>[o,o]))}};
   this.retainCaptures(n,this.scope(n).id,captures);
  }else if(n.kind==='record-expression')v=this.constructRecord(n,expected,context);
  else if(n.kind==='field'){
   const value=this.infer(n.children![0],undefined,context),type=this.fieldType(value.type,n.name!,n)??unknown('field type');
   v={type,value:{kind:'field-selection',name:n.name,children:[value.value]}};
  }else if(n.kind==='if'){
   const cond=this.infer(n.children![0],this.literalBoolean(n),context);
   let common=expected;const branches=n.children!.slice(1);
   if(!common)common=this.commonBranchType(branches);
   if(!common){this.report(n,'E_RESULT_UNRESOLVED','type','Conditional branches have no established common descriptor','unresolved');common=unknown('conditional result');}
   const values=branches.map(b=>this.infer(b,common,context));v={type:values.reduce((r,x)=>this.retainCallable(r,x.type),common),value:{kind:'if',children:[cond.value,...values.map(x=>x.value)]}};
  }else if(n.kind==='match')v=this.checkMatch(n,expected,context);
  else if(n.kind==='local'){
   for(const item of n.items??[])this.checkItem(item);v=this.infer(n.body!,expected,context);
  }else if(n.kind==='quantifier'){
   const [binder,domain,body]=n.children!,d=this.infer(domain,undefined,{pure:true}),head=nominalHead(d.type),s=head?this.bindings.symbols.get(head):undefined;
   const index=s?.external?.domainElementArgument;const element=index!==undefined?typeArguments(d.type)[index]:undefined,b=this.parameterSymbol(binder);
   if(!element)this.report(domain,'E_QUANTIFIER_DOMAIN','type','Domain has no established element descriptor/coverage interface','unresolved');if(b)this.signatures.set(b.origin,element??unknown('domain element'));
   const value=this.infer(body,PROPOSITION,{pure:true});this.require(n,'quantified-domain','10.1',{domain:d.value,binder:b?.origin,body:value.value});v={type:PROPOSITION,value:{kind:n.value!,children:[d.value,value.value],bindings:b?{[binder.name!]:b.origin}:{}}};
  }else if(n.kind==='operator-chain'){
   if(typeof n.logicalOperator==='string'){
    const values=(n.children??[]).filter(c=>c.kind!=='operator').map(c=>this.infer(c,PROPOSITION,context));
    v={type:PROPOSITION,value:{kind:n.logicalOperator,children:values.map(x=>x.value)}};
   }else {const g=this.groups.get(n);v=g?this.grouped(n,g,expected,context):{type:unknown('source grouping unavailable'),value:{kind:'unresolved-grouping',children:[]}};}
  }else if(n.kind==='index'){
   const target=this.infer(n.children![0],undefined,context),indices=n.children!.slice(1).map(c=>this.infer(c,undefined,context)),h=nominalHead(target.type),s=h?this.bindings.symbols.get(h):undefined;
   const dim=this.environment.modules.find(m=>m.name==='Dimensions')?.bindings.find(b=>b.name==='Values');
   if(s?.origin===dim?.origin&&target.type.tag==='apply'){
    v={type:target.type.arguments[1],value:{kind:'index',children:[target.value,...indices.map(v=>v.value)]}};
    this.require(n,'coordinate-indexing','5.6.3',{target:target.value,indices:indices.map(v=>v.value),structure:target.type.arguments[0]},'governing-rule-required');
   }else{this.report(n,'E_INDEX_INTERFACE','type','No uniquely established indexing interface for this descriptor','unresolved');v={type:unknown('indexing interface'),value:{kind:'index',children:[target.value,...indices.map(v=>v.value)]}};}
  }else{
   this.report(n,'E_STATIC_CONSTRUCT','type',`No value judgement for ${n.kind}`,'unresolved');v={type:unknown(n.kind),value:{kind:'unresolved',children:[]}};
  }
  if(expected)this.constrain(n,v.type,expected,solver,'expected expression descriptor');
  v={...v,type:solver.resolve(v.type)};this.expressionSolvers.set(n,solver);return this.recordValue(n,v);
 }
 private literalBoolean(n:SyntaxNode):TypeTerm {const origin=this.environment.literals?.boolean;if(origin&&this.bindings.symbols.has(origin))return atom(origin);return this.admittedType('Core','Boolean',n);}
 private referencesIn(n:SyntaxNode):string[]{const out=new Set<string>(),seen=new Set<SyntaxNode>();const walk=(x:SyntaxNode)=>{if(seen.has(x))return;seen.add(x);for(const a of this.bindings.references.get(x)?.access??[])out.add(a.symbol.origin);for(const c of x.children??[])walk(c);};walk(n);return [...out].sort();}
 private captureOrigins(n:SyntaxNode):string[]{
  if(!n.body)return [];
  const own=this.bindings.callableScopes.get(n)??this.scope(n),declaration=this.bindings.declarations.get(n)?.origin;
  return [...new Set([...this.referencesIn(n.body),...(n.contract?this.referencesIn(n.contract):[])])].sort().filter(origin=>{
   const symbol=this.bindings.symbols.get(origin);
   if(!symbol||origin===declaration||!['parameter','pattern','quantified','let','value','axis','fn','predicate','operation'].includes(symbol.category))return false;
   for(let scope:LexicalScope|undefined=symbol.scope;scope;scope=scope.parent)if(scope===own)return false;
   return true;
  });
 }
 private retainCaptures(n:SyntaxNode,origin:string,origins:string[]):void {
  if(!origins.length)return;
  const captures=origins.map(id=>{const s=this.bindings.symbols.get(id)!;return {origin:id,category:s.category,source:s.source,span:s.node?.span,type:this.signatures.get(id),value:this.values.get(id)?.value};});
  this.require(n,'capture-validity','7.4/D.6.3',{origin,origins,captures,sourceUse:{source:this.scope(n).source,span:n.span}},'governing-rule-required');
 }
 /** A proof schema's value parameters use its declaring scope. Evidence labels
  * remain references to derivations and are never coerced to Boolean values.
  */
 private checkProofApplication(n:SyntaxNode):void {
  const reference=children(n,'reference')[0],args=children(n,'expression-list')[0]?.children??[],explicit=children(n,'generic-suffix')[0]?.children??[];
  const symbol=reference?this.reference(reference):undefined;
  if(!symbol){for(const a of args)this.infer(a,undefined,{pure:true});for(const g of explicit)this.descriptor(g);return;}
  if(!['proof','external-evidence'].includes(symbol.category)){
   this.report(n,'E_PROOF_TARGET','evidence','A proof application must name a proof declaration or admitted proof rule');
   for(const a of args)this.infer(a,undefined,{pure:true});for(const g of explicit)this.descriptor(g);return;
  }
  const roles=symbol.external&&symbol.origin===standardOrigin('Logic',symbol.name)?LOGIC_PROOF_APPLICATIONS[symbol.name]:undefined;
  if(!roles&&(symbol.node||symbol.external?.type)){
   const type=this.signature(symbol),target={type,value:{kind:'reference',origin:symbol.origin,source:this.scope(n).source,span:reference!.span,children:[]} as ValueLink};
   this.recordValue(n,this.apply(n,target,args,explicit,undefined,{pure:true},'proof-application'));
   return;
  }
  const genericTypes=explicit.map(g=>this.descriptor(g));
  const minimum=roles?.minimum??roles?.roles.length;
  if(roles&&(args.length<minimum!||(!roles.variadic&&args.length>roles.roles.length)))this.report(n,'E_PROOF_ARITY','evidence',`Proof rule ${symbol.name} expects ${minimum===roles.roles.length?minimum:`${minimum} to ${roles.roles.length}`} arguments, received ${args.length}`);
  const links:ValueLink[]=[],argumentRoles:(ProofArgumentRole|'typed')[]=[];
  for(const [i,arg] of args.entries()){
   const actual=base(arg),resolved=actual.kind==='reference'?this.reference(actual):undefined;
   const role=roles?.roles[i]??roles?.variadic??'typed';argumentRoles.push(role);
   if(role==='value'||(role==='typed'&&!resolved)||role==='typed'&&resolved&&!['evidence','assumption','proof','external-evidence'].includes(resolved.category)){
    links.push(this.infer(arg,undefined,{pure:true}).value);continue;
   }
   const categories=role==='assumption'?['assumption']:role==='evidence'?['assumption','evidence']:['assumption','evidence','proof','external-evidence'];
   if(actual.kind!=='reference'||resolved&&!categories.includes(resolved.category))this.report(arg,'E_PROOF_ARGUMENT','evidence',`The ${role} argument must retain an exact ${role==='assumption'?'conditional assumption':'evidence or derivation'} reference`);
   links.push({kind:role,origin:resolved?.origin,source:this.scope(arg).source,span:arg.span,children:[]});
  }
  this.require(n,'proof-rule-application','F.2/F.3',{origin:symbol.origin,arguments:links,argumentRoles,genericArguments:genericTypes,sourceUse:{source:this.scope(n).source,span:n.span}});
 }
 private checkClause(n:SyntaxNode):void {
  const clauses=[...(n.contract&&n.kind!=='recursive'?[n.contract]:[]),...children(n,'applicability-clause')];
  for(const clause of clauses){for(const p of clause.children??[])this.infer(p,PROPOSITION,{pure:true});this.require(clause,'clause-formation','D.3',{mode:clause.mode,origins:this.referencesIn(clause)});}
 }
 private checkItem(n:SyntaxNode):void {
  const s=this.bindings.declarations.get(n);
  if(s&&this.checked.has(s.origin))return;
  if(n.kind==='let'){if(s)this.checkValue(s);return;}
  if(n.kind==='recursive'){
   this.infer(n.contract!,this.admittedType('Recursion','Contract',n),{pure:true});
   this.require(n,'recursive-interpretation','D.8.9',{extent:(n.items??[]).map(i=>this.bindings.declarations.get(i)?.origin),contract:n.contract});
   for(const item of n.items??[])this.checkItem(item);return;
  }
  if(n.kind==='module'){for(const item of n.items??[])this.checkItem(item);return;}
  if(n.kind==='axis'){
   const v=n.body?this.infer(n.body,undefined,{pure:true}):undefined;
   const accepted=this.environment.modules.find(m=>m.name==='Dimensions')?.bindings.find(b=>b.name==='AxisDescription')?.origin;
   if(v&&v.type.tag!=='unknown'&&(!accepted||nominalHead(v.type)!==accepted))this.report(n,'E_AXIS_DESCRIPTION','type','An axis declaration requires an admitted AxisDescription interface');
   this.require(n,'axis-description','4.2',{origin:s?.origin,description:v?.value,type:v?.type});if(s)this.checked.add(s.origin);return;
  }
  if(['fn','operation','predicate','operator-declaration'].includes(n.kind)&&s){
   const type=this.signature(s);if(type.tag!=='callable')return;
   if(this.checking.has(s.origin))return;this.checking.add(s.origin);this.checkClause(n);
   const body=this.infer(n.body!,type.result,{pure:type.category!=='operation'});
   // The signature's result link already refers to this complete definition; do not make it depend on body-check order.
   this.signatures.set(s.origin,type);
   this.values.set(s.origin,{type:this.signatures.get(s.origin)!,value:{kind:'callable-definition',origin:s.origin,children:[body.value]}});
   this.retainCaptures(n,s.origin,this.captureOrigins(n));
   this.require(n,'callable-contract','D.5',{origin:s.origin,mode:n.contract?.mode??'inferred',body:body.value,contracts:type.contracts});
   this.checking.delete(s.origin);this.checked.add(s.origin);return;
  }
  if(n.kind==='external'&&n.category!=='type'){
   this.checkClause(n);this.require(n,'provider-interface','15.9.2',{origin:s?.origin,provider:n.value,signature:s?this.signature(s):undefined});if(s)this.checked.add(s.origin);return;
  }
  if(n.kind==='check'){
   if(n.body){const value=this.infer(n.body,PROPOSITION,{pure:true});this.require(n,'evidence','9.1',{proposition:value.value},'governing-rule-required');}return;
  }
  if(n.kind==='proof'||n.kind==='external-evidence'){
   if(n.body)this.infer(n.body,PROPOSITION,{pure:true});
   for(const c of n.children??[]){
    if(c.kind==='proof-assumptions')for(const p of c.children??[])if(p.body)this.infer(p.body,PROPOSITION,{pure:true});
    if(c.kind==='evidence-step'&&c.body)this.infer(c.body,PROPOSITION,{pure:true});
   }
   this.require(n,'proof-schema','F.2',{origin:s?.origin,dependencies:this.referencesIn(n)});if(s)this.checked.add(s.origin);return;
  }
  if(n.kind==='relation'){
   const meaning=this.symbolAt(this.scope(n),n.namespace!);if(meaning&&meaning.category!=='semantics')this.report(n,'E_RELATION_KIND','type','Relationship semantics must name an independently admitted interpretation interface');
   for(const c of n.children??[]){if(c.kind==='term'&&c.body)this.infer(c.body,this.signature(this.bindings.declarations.get(c)!),{pure:true});if(c.kind==='condition'&&c.body)this.infer(c.body,PROPOSITION,{pure:true});}
   this.require(n,'relationship-formation','I.2',{origin:s?.origin,meaning:meaning?.origin});if(s)this.checked.add(s.origin);return;
  }
  if(n.kind==='entry'){
   const ref=n.children?.find(c=>c.kind==='reference');const symbol=ref?this.reference(ref):undefined;
   if(ref&&symbol?.category==='constructor')this.recordValue(ref,this.referenceValue(ref));
   if(symbol&&this.signature(symbol).tag!=='callable')this.report(n,'E_ENTRY_CALLABLE','type','Entry does not select a callable');return;
  }
  if(s)this.checked.add(s.origin);
 }
 private dataFields(s:BindingSymbol):TypeTerm[]{
  if(s.external)return [...Object.values(s.external.fields??{}),...Object.values(s.external.constructors??{}).flat()];
  return [...(this.bindings.members.get(s.origin)?.values()??[])].flatMap(m=>{
   const t=m.category==='constructor'?this.signature(m):this.signatures.get(m.origin);
   return m.category==='constructor'&&t?.tag==='callable'?t.parameters:t?[t]:[];
  });
 }
 private checkRecursiveTypes():void {
  // One resolved graph for source and supplied products/sums. A full
  // representation is checked even if the programme never constructs it.
  const data=[...this.bindings.symbols.values()].filter(s=>s.category==='record'||s.category==='variant'||
   s.external?.representation==='record'||s.external?.representation==='variant');
  const byOrigin=new Map(data.map(s=>[s.origin,s]));
  const constructorGroups=(s:BindingSymbol):TypeTerm[][]=>{
   if(s.external?.representation==='record')return [Object.values(s.external.fields??{}).map(t=>this.expandAliases(t))];
   if(s.external?.representation==='variant')return Object.values(s.external.constructors??{}).map(ps=>ps.map(t=>this.expandAliases(t)));
   if(s.category==='record')return [this.dataFields(s)];
   return [...(this.bindings.members.get(s.origin)?.values()??[])].map(m=>{const t=this.signature(m);return t.tag==='callable'?t.parameters:[];});
  };
  const groups=new Map(data.map(s=>[s,constructorGroups(s)]));
  const fields=new Map(data.map(s=>[s,groups.get(s)!.flat()]));
  const issue=(s:BindingSymbol,code:string,message:string,judgement:Judgement='established-invalidity')=>{
   if(s.node){this.report(s.node,code,'type',message,judgement);return;}
   // Preserve every occurrence in the traversal but report each identical
   // provider judgement once, as for source terms. A narrower view of this
   // origin may have been registered first.
   const key=JSON.stringify([s.origin,code,message,judgement]);
   if(this.reportKeys.has(key))return;
   this.reportKeys.add(key);
   for(const module of this.environment.modules){
    const supplied=[...module.bindings,...module.opaqueTypes??[]].some(b=>b.origin===s.origin&&(b.representation==='record'||b.representation==='variant'));
    if(supplied)this.diagnostics.push(diagnostic('interface:'+module.name,zero,code,'type',judgement,s.origin+': '+message));
   }
  };
  // Full schemas determine their roles by a finite fixed point. A declared
  // exclusion stays excluded. A positive claim must survive every path.
  type Variance='positive'|'negative'|'unknown';const variance=new Map<string,Variance[]>();
  for(const s of this.bindings.symbols.values()){
   if(byOrigin.has(s.origin))variance.set(s.origin,(this.genericParameters.get(s.origin)??[]).map((_,i)=>s.external?.positive?.[i]===false?'negative':'positive'));
   else if(s.external?.positive)variance.set(s.origin,s.external.positive.map(p=>p?'positive':'negative'));
  }
  const worst=(a:Variance,b:Variance):Variance=>a==='negative'||b==='negative'?'negative':a==='unknown'||b==='unknown'?'unknown':'positive';
  function appearances(t:TypeTerm,target:string,role:'atom'|'rigid',position:Variance='positive'):Variance[]{
   if(t.tag==='rigid'||t.tag==='atom')return t.tag===role&&t.origin===target?[position]:[];
   if(t.tag==='callable'){
    if(role==='rigid'&&t.generics.some(g=>g.origin===target))return [];
    // Strict positivity forbids all inputs, including double negation.
    return [...t.parameters.flatMap(p=>appearances(p,target,role,'negative')),...appearances(t.result,target,role,position)];
   }
   if(t.tag==='apply'){
    const h=t.head;const own=appearances(h,target,role,position);const vars=h.tag==='atom'?variance.get(h.origin):undefined;
    return [...own,...t.arguments.flatMap((a,i)=>appearances(a,target,role,worst(position,vars?.[i]??'unknown')))];
   }return [];
  }
  let changed=true;while(changed){changed=false;for(const s of data){const gs=this.genericParameters.get(s.origin)??[],old=variance.get(s.origin)!;
   const next=gs.map((g,i)=>fields.get(s)!.flatMap(t=>appearances(t,g.origin,'rigid')).reduce(worst,old[i]));
   if(next.some((v,i)=>v!==old[i])){variance.set(s.origin,next);changed=true;}
  }}
  for(const s of data)for(const [i,role] of variance.get(s.origin)!.entries()){
   if(!s.external?.positive?.[i])continue;
   if(role==='negative')issue(s,'E_INTERFACE_FORMATION',`Parameter ${i+1} is declared positive but occurs in a forbidden position`);
   if(role==='unknown')issue(s,'E_POSITIVITY_UNRESOLVED',`Parameter ${i+1} depends on a constructor without an established positivity law`,'unresolved');
  }
  this.constructorVariance=variance;
  const nominalOrigins=(t:TypeTerm):string[]=>{
   if(t.tag==='atom')return [t.origin];
   if(t.tag==='apply')return [...nominalOrigins(t.head),...t.arguments.flatMap(nominalOrigins)];
   if(t.tag==='callable')return [...t.parameters.flatMap(nominalOrigins),...nominalOrigins(t.result)];
   return [];
  };
  const edges=(s:BindingSymbol)=>fields.get(s)!.flatMap(nominalOrigins).flatMap(o=>byOrigin.has(o)?[byOrigin.get(o)!]:[]);
  // G.3 least finite-constructor-tree account. Task 32 records generic
  // inhabitance summaries: a type parameter's inhabitation, not its spelling,
  // determines whether a concrete labelled product/sum can have an inhabitant.
  type Inhabited='empty'|'nonempty'|'unresolved';
  const rank:Record<Inhabited,number>={empty:0,unresolved:1,nonempty:2};
  const join=(xs:Inhabited[],sum:boolean):Inhabited=>sum?(xs.includes('nonempty')?'nonempty':xs.includes('unresolved')?'unresolved':'empty'):(xs.includes('empty')?'empty':xs.includes('unresolved')?'unresolved':'nonempty');
  type State={symbol:BindingSymbol;args:Inhabited[];value:Inhabited};
  const states=new Map<string,State>();
  changed=false;
  const state=(symbol:BindingSymbol,args:Inhabited[]):State=>{
   const key=JSON.stringify([symbol.origin,args]);let value=states.get(key);
   if(!value){value={symbol,args,value:'empty'};states.set(key,value);changed=true;}return value;
  };
  const primitives=new Set(['Boolean','Unit','Scalar','Text','Byte','Bytes','Integer','Natural','Rational'].map(name=>standardOrigin('Core',name)));
  const inhabited=(t:TypeTerm,env:Map<string,Inhabited>):Inhabited=>{
   if(t.tag==='rigid')return env.get(t.origin)??'unresolved';
   const h=nominalHead(t);if(!h)return 'unresolved';
   const s=this.bindings.symbols.get(h);if(!s)return 'unresolved';
   if(byOrigin.has(h)){
    const gs=this.genericParameters.get(h)??[],arguments_=typeArguments(t);
    if(gs.length!==arguments_.length)return 'unresolved';
    return state(s,gs.map((g,i)=>kindKey(this.kinds.resolve(g.kind))==='Type'?inhabited(arguments_[i],env):'unresolved')).value;
   }
   return primitives.has(h)&&s.category==='type'&&s.external&&kindKey(s.external.kind??TYPE)==='Type'?'nonempty':'unresolved';
  };
  const roots=new Map(data.map(s=>[s.origin,state(s,(this.genericParameters.get(s.origin)??[]).map(()=>'unresolved'))]));
  // There are at most three states per argument position (non-Type arguments
  // use unresolved). Each state moves up the three-element information chain
  // at most twice. Discover finite dependencies lazily; no arbitrary unfolding
  // depth or source-order selection is involved.
  do {changed=false;for(const st of states.values()){
   const gs=this.genericParameters.get(st.symbol.origin)??[],env=new Map(gs.map((g,i)=>[g.origin,st.args[i]]));
   const result=join(groups.get(st.symbol)!.map(ps=>join(ps.map(p=>inhabited(p,env)),false)),true);
   if(rank[result]>rank[st.value]){st.value=result;changed=true;}
  }}while(changed);
  const inhabitation=new Map([...roots].map(([o,st])=>[o,st.value]));
  for(const component of stronglyConnected(data,edges)){
   if(component.length===1&&!edges(component[0]).includes(component[0]))continue;
   const occurrences:RecursiveTypeResult['occurrences']=[];let status:RecursiveTypeResult['status']='formed';
   for(const owner of component)for(const target of component)for(const t of fields.get(owner)!)for(const position of appearances(t,target.origin,'atom')){
    occurrences.push({owner:owner.origin,target:target.origin,position});
    if(position==='negative'){status='invalid';issue(owner,'E_RECURSIVE_POSITIVITY',`Recursive type ${target.name} occurs in a forbidden input position`);}
    else if(position==='unknown'){if(status!=='invalid')status='unresolved';issue(owner,'E_POSITIVITY_UNRESOLVED',`A constructor has no established positivity law for ${target.name}`,'unresolved');}
   }
   // The public report describes source declarations. Provider-only
   // components (including the standard List) have already been checked.
   if(!component.some(s=>s.node))continue;
   this.recursiveTypes.push({origins:component.map(s=>s.origin).sort(),status,occurrences,finiteInhabitants:Object.fromEntries(component.map(s=>[s.origin,status==='formed'?inhabitation.get(s.origin)!:'unresolved']))});
  }
 }
 private checkDependentDescriptors():void {
  const nu=this.environment.modules.find(m=>m.name==='Types')?.bindings.find(b=>b.name==='Nu')?.origin;
  const seen=new Set<string>();
  for(const [node,descriptor] of this.descriptorCache){const inspect=(term:TypeTerm)=>{
   term=this.expandAliases(term);
   if(term.tag==='apply'&&nominalHead(term)===nu){
    const key=this.scope(node).source+':'+node.span.start+':'+termKey(term);if(seen.has(key))return;seen.add(key);
    const functor=term.arguments[0],origin=functor&&nominalHead(functor),supplied=functor?typeArguments(functor).length:0,variance=origin?this.constructorVariance.get(origin)?.[supplied]:undefined;
    if(variance==='negative')this.report(node,'E_NU_POSITIVITY','type','The observation functor is not strictly positive');
    else if(variance!=='positive')this.report(node,'E_NU_POSITIVITY_UNRESOLVED','type','The observation functor needs an admitted positivity interface','unresolved');
    const obligation=this.require(node,'productive-carrier-formation','G.3',{functor,descriptor:this.normalise(term),observation:'finality or unique-observation construction required'});
    if(obligation&&variance==='positive'&&nu===standardOrigin('Types','Nu')){
     const source=this.sources.find(item=>item.source===obligation.source);
     if(source)productiveUses.set(obligation,{node,digest:canonicalInterfaceDigest(obligation),sourceDigest:source.sourceSha256,scopes:lexicalPath(this.scope(node))});
    }
   }
   if(term.tag==='apply')term.arguments.forEach(inspect);else if(term.tag==='callable'){term.parameters.forEach(inspect);inspect(term.result);}
  };inspect(descriptor);}
 }
 private callableValue(n:SyntaxNode,signature:Extract<TypeTerm,{tag:'callable'}>,value:ValueLink,explicit:SyntaxNode[],expected:TypeTerm|undefined,solver:TypeSolver):TypedValue{
  const inst=this.instantiate(signature,n,explicit,solver,value.origin);
  const branch=expected?.tag==='callable'&&!inst.invalid?this.constructorInference(n,inst.arguments,signature.parameters,expected.parameters,signature.result,expected.result):undefined;
  const formed=this.normalise(substitute(signature,inst.arguments));
  const status=expected?this.constrain(n,formed,expected,solver,explicit.length?'expected instantiated callable':'expected callable'):'solved';
  const incomplete=[...inst.arguments.values()].some(t=>freeMetas(solver.resolve(t)).length||hasUnknown(solver.resolve(t)));
  if(incomplete&&!branch)this.report(n,'E_GENERIC_UNRESOLVED','type','The generic suffix has no unique local instantiation','unresolved');
  const accepted=!inst.invalid&&!incomplete&&status==='solved'&&(!branch||branch.status==='solved');
  const bindings=accepted?[...inst.arguments].map(([key,t])=>[key,solver.resolve(t)] as const):[];
  return {type:solver.resolve(formed),value:{kind:'instantiate',children:[value],generics:Object.fromEntries(bindings.map(([k,t])=>[k,termKey(t)])),typeSubstitution:Object.fromEntries(bindings)}};
 }
 private finishConstraints():void {
  // Applications are recorded after their direct arguments. A recovered
  // result descriptor from a rejected argument is not a typing premise.
  const completed=new WeakMap<ValueLink,CallResolution>();
  const argumentOutcome=(v:ValueLink):EquationOutcome=>{
   const child=completed.get(v);
   if(child)return child.status==='ambiguous'?'unresolved':child.status;
   if(v.kind==='lambda'||v.kind==='reference')return 'solved';
   return v.children.reduce<EquationOutcome>((a,c)=>combine(a,argumentOutcome(c)),'solved');
  };
  for(const {node,call,solver,parameters,result,value,failure} of this.pendingCalls){
   const solution=solver.solve([], [...parameters.values()]);
   const substitution=Object.fromEntries([...parameters].map(([id,t])=>[id,solver.resolve(t)]));Object.assign(call.substitution,substitution);call.result=solver.resolve(result);call.status=solution.status;
   if(Object.values(substitution).some(t=>freeMetas(t).length||t.tag==='unknown')){
    const own=new Set([...parameters.values()].flatMap(freeMetas));
    const waiting=Object.values(substitution).some(t=>freeMetas(t).some(id=>!own.has(id)));
    const witnesses=failure||waiting||solution.status==='conflict'?[]:this.ambiguityWitnesses(parameters,solver,node);
    if(witnesses.length>=2){call.status='ambiguous';call.witnesses=witnesses;this.report(node,'E_GENERIC_AMBIGUOUS','type','Two distinct nominal generic substitutions satisfy the complete local constraint set','established-ambiguity');}
    else this.report(node,'E_GENERIC_UNRESOLVED','type','Immediate constraints do not determine every generic argument','unresolved');
   }
   if(failure){call.status=failure.status;if(failure.witnesses.length>=2)call.witnesses=failure.witnesses;else delete call.witnesses;}
   if(call.status==='solved'){
    for(const argument of value.children.slice(1))call.status=combine(call.status,argumentOutcome(argument));
   }
   completed.set(value,call);
   if(call.status!=='solved'){
    for(const key of Object.keys(call.substitution))delete call.substitution[key];
    value.generics={};value.typeSubstitution={};
   }
   const equations=solver.trace.slice();
   call.constraints=equations;
   if(parameters.size&&call.status==='conflict'&&equations.some(e=>e.result==='conflict')){
    const d=this.report(node,'E_GENERIC_CONTRADICTION','type','Incompatible local instantiation constraints','established-contradiction');
    if(d){
     d.obligations=[{classification:'static-required',role:'local-instantiation',equations}];
     d.evidence=equations.filter(e=>e.result==='conflict');
     for(const e of equations){
      const site=this.equationSites.get(e);
      if(site&&!d.related.some(r=>r.role===site.role&&r.source===site.source&&r.span.start===site.span.start&&r.span.end===site.span.end))d.related.push(site);
     }
    }
   }
   if(call.status==='ambiguous'||call.status==='unresolved'){
    const span=node.nameSpan??node.span;
    for(const d of this.diagnostics){
     if(d.primary.source!==call.source||d.primary.span.start!==span.start||d.primary.span.end!==span.end)continue;
     if(d.code==='E_GENERIC_AMBIGUOUS'&&call.witnesses)d.evidence=call.witnesses.map(substitution=>({substitution}));
     if(['E_GENERIC_AMBIGUOUS','E_GENERIC_UNRESOLVED','E_CONSTRUCTOR_UNIQUENESS'].includes(d.code))
      d.obligations=[{classification:'static-required',role:'local-instantiation',equations}];
    }
   }
  }

  for(const {node,actual,expected,solver,reason} of this.pendingEqualities){
   const result=solver.unify(actual,expected,reason);
   if(result==='unresolved')this.comparison(this.report(node,'E_TYPE_EQUALITY_UNRESOLVED','type',`Equality is not established: ${termKey(solver.resolve(actual))} and ${termKey(solver.resolve(expected))}`,'unresolved',[actual,expected]),node,solver,reason);
   else if(result==='conflict')this.comparison(this.report(node,'E_TYPE_CONFLICT','type',`${termKey(solver.resolve(actual))} does not meet ${termKey(solver.resolve(expected))} (${reason})`),node,solver,reason);
  }
  for(const [node,value] of this.expressionTypes){const solver=this.expressionSolvers.get(node);if(solver){value.type=solver.resolve(value.type);if(value.value.typeSubstitution){value.value.typeSubstitution=Object.fromEntries(Object.entries(value.value.typeSubstitution).map(([origin,type])=>[origin,solver.resolve(type)]));value.value.generics=Object.fromEntries(Object.entries(value.value.typeSubstitution).map(([origin,type])=>[origin,termKey(type)]));}}}
 }
 private publicInterfaces():void {
  const publiclyExposed=new Set<string>();for(const m of this.bindings.modules.values())for(const as of m.public.values())for(const a of as){publiclyExposed.add(a.symbol.origin);if(a.symbol.category==='alias')for(const o of termOrigins(this.alias(a.symbol)))publiclyExposed.add(o);}
  for(const m of this.bindings.modules.values()){
   if(m.external)continue;
   for(const entries of m.public.values())for(const a of entries){const s=a.symbol,n=s.node;if(!n)continue;
    const gs=this.genericParameters.get(s.origin)??[],allowed=new Set([...publiclyExposed,...gs.map(g=>g.origin)]);
    const types:TypeTerm[]=[];
    if(s.category==='alias')types.push(this.alias(s));else if(['record','variant'].includes(s.category)){if(a.representation)types.push(...this.dataFields(s));}
    else {const t=this.signatures.get(s.origin);if(t)types.push(t);}
    const contractOrigins=(t:TypeTerm):string[]=>t.tag==='callable'?[...t.contracts.filter(c=>c.role!=='applicability').flatMap(c=>c.bindings),...t.parameters.flatMap(contractOrigins),...contractOrigins(t.result)]:t.tag==='apply'?t.arguments.flatMap(contractOrigins):[];
    for(const t of types)for(const origin of [...termOrigins(t),...contractOrigins(t)]){
     const ref=this.bindings.symbols.get(origin);if(!ref||ref.external||['generic','parameter','quantified'].includes(ref.category)||allowed.has(origin))continue;
     this.report(n,'E_INTERFACE_PRIVATE','binding',`Public interface ${s.name} exposes inaccessible origin ${origin}`);
    }
    if(n.contract)for(const origin of this.referencesIn(n.contract)){
     const ref=this.bindings.symbols.get(origin);if(!ref||ref.external||['parameter','generic','quantified'].includes(ref.category)||allowed.has(origin))continue;
     this.report(n,'E_INTERFACE_PRIVATE','binding',`Public contract ${s.name} refers to inaccessible origin ${origin}`);
    }
    if(['proof','external-evidence'].includes(s.category)){
     const schema=[...(n.body?[n.body]:[]),...children(n,'proof-assumptions').flatMap(block=>(block.children??[]).flatMap(p=>p.body?[p.body]:[]))];
     for(const proposition of schema)for(const origin of this.referencesIn(proposition)){
      const ref=this.bindings.symbols.get(origin);if(!ref||ref.external||['parameter','generic','quantified'].includes(ref.category)||allowed.has(origin))continue;
      this.report(proposition,'E_INTERFACE_PRIVATE','binding',`Public proof ${s.name} refers to inaccessible origin ${origin}`);
     }
    }
    if(['fn','operation','predicate','operator-declaration','let','proof','external-evidence'].includes(s.category))this.require(n,'interface-contract-closure',['proof','external-evidence'].includes(s.category)?'F.5':'D.6.3',{origin:s.origin,type:this.signatures.get(s.origin),value:this.values.get(s.origin)?.value,publicOrigins:[...allowed].sort()});
   }
  }
 }
 private moduleInterfaces():StaticModuleInterface[] {
  const records=this.environment.modules.map(m=>({name:m.name,origin:m.origin,revision:m.revision,sha256:interfaceDigest(m),digestKind:'interface' as const}));
  return [...this.bindings.modules.values()].filter(m=>!m.external).map(m=>{
   const bindings=[...m.public].sort(([a],[b])=>a<b?-1:a>b?1:0).flatMap(([name,access])=>this.bindings.combinedPaths(access).map(a=>{
    const s=a.symbol,n=s.node;
    const type=s.category==='constructor'?this.mergedConstructor(s,a)??unknown('ambiguous constructor view'):this.signatures.get(s.origin)??
      (s.external?.category==='type'?atom(s.origin,s.external.kind??TYPE,s.external.positive):
       n&&['alias','type','record','variant','axis','structure'].includes(s.category)?this.describeSymbol(s,n):unknown('non-value interface binding'));
    const members=!a.representation?undefined:s.external?.representation==='record'?{...s.external.fields}:
      this.bindings.members.has(s.origin)?Object.fromEntries([...this.bindings.members.get(s.origin)!].map(([label,member])=>[label,this.normalise(this.signatures.get(member.origin)??this.signature(member))])):undefined;
    const dependencies=[...new Set([s.origin,...(n?this.referencesIn(n):[]),...termOrigins(type),...Object.values(members??{}).flatMap(termOrigins)])].sort();
    return {name,origin:s.origin,category:s.category,representation:a.representation,type:this.normalise(type),generics:type.tag==='callable'?type.generics:this.genericParameters.get(s.origin)??[],dependencies,...(members?{members}:{}),...(this.values.has(s.origin)?{value:this.values.get(s.origin)!.value}:{})};
   }));
   const reachable=new Set(bindings.flatMap(b=>b.dependencies));
   const pending=[...reachable];
   while(pending.length){
    const origin=pending.pop()!,s=this.bindings.symbols.get(origin);if(!s)continue;
    const t=this.signatures.get(origin);
    for(const o of [...(s.node?this.referencesIn(s.node):[]),...(t?termOrigins(t):[]),...(s.external?.contracts??[]).flatMap(c=>c.bindings)])if(!reachable.has(o)){reachable.add(o);pending.push(o);}
   }
   const dependencies:StaticModuleInterface['dependencies']=records.filter(d=>{
    const module=this.environment.modules.find(p=>p.name===d.name)!;
    return [...module.bindings,...module.opaqueTypes??[]].some(b=>reachable.has(b.origin));
   });
   for(const dependency of this.bindings.modules.values())if(!dependency.external&&dependency!==m&&(
    [...reachable].some(o=>this.bindings.symbols.get(o)?.scope.module===dependency.name)||reachable.has('namespace:'+dependency.name)
   )){
    const hash=this.sources.find(s=>s.source===dependency.scope.source)!.sourceSha256;
    dependencies.push({name:dependency.name,origin:'module:'+dependency.name,revision:hash,sha256:hash,digestKind:'source'});
   }
   dependencies.sort((a,b)=>a.origin<b.origin?-1:a.origin>b.origin?1:0);
   const revision=this.sources.find(s=>s.source===m.scope.source)!.sourceSha256;
   const payload={name:m.name,origin:`module:${m.name}`,revision,stage:'static-descriptors' as const,semanticAdmission:'not-checked' as const,bindings,dependencies};
   return {...payload,sha256:canonicalInterfaceDigest(payload)};
  }).sort((a,b)=>a.name<b.name?-1:a.name>b.name?1:0);
 }
 run():StaticResult {
  this.initialise();this.validateEnvironment();this.formDeclarations();this.checkConstructorPaths();this.checkRecursiveTypes();
  for(const source of this.sources)for(const item of source.items)if(item.kind!=='invalid')this.checkItem(item);
  // Check source schemas inside local/lambda bodies even when their containing function is unused.
  for(const s of this.bindings.symbols.values())if(s.node&&['let','fn','predicate','operation','operator-declaration','external-evidence','proof'].includes(s.category))this.checkItem(s.node);
  const proofApplications=new Set<SyntaxNode>();const checkProofs=(n:SyntaxNode)=>{if(proofApplications.has(n))return;proofApplications.add(n);if(n.kind==='proof-application')this.checkProofApplication(n);for(const c of n.children??[])checkProofs(c);};
  for(const source of this.sources)for(const item of source.items)checkProofs(item);
  for(const [node] of this.descriptorCache)if(node.kind==='callable-descriptor'&&node.contract)this.checkClause(node);
  this.checkDependentDescriptors();this.finishConstraints();this.publicInterfaces();
  const declarations:StaticDeclaration[]=[];
  for(const s of this.bindings.symbols.values())if(s.node&&s.category!=='namespace'){
   const type=this.signatures.get(s.origin)??(['record','variant','alias','type','axis','structure','generic'].includes(s.category)?this.describeSymbol(s,s.node):unknown(`no value type for ${s.category}`));
   declarations.push({origin:s.origin,name:s.name,category:s.category,source:s.source,span:s.node.nameSpan??s.node.span,type:this.normalise(type),generics:this.genericParameters.get(s.origin)??[],dependencies:this.referencesIn(s.node).filter(o=>o!==s.origin),...(this.values.has(s.origin)?{value:this.values.get(s.origin)!.value}:{})});
  }
  this.diagnostics.sort((a,b)=>a.primary.source.localeCompare(b.primary.source)||a.primary.span.start-b.primary.span.start||a.code.localeCompare(b.code));
  const status=this.diagnostics.some(d=>d.judgement.startsWith('established-'))?'invalid':this.diagnostics.some(d=>d.judgement==='engine-failure')?'engine-failure':this.diagnostics.length?'unresolved':'checked';
  return {profile:'0.32.1',status,semanticAdmission:'not-checked',interfaces:this.moduleInterfaces(),warnings:this.sources.flatMap(s=>s.confusableWarnings.map(notice=>({source:s.source,notice}))),dependencies:this.environment.modules.map(m=>({name:m.name,origin:m.origin,revision:m.revision,sha256:interfaceDigest(m)})),sources:this.sources.map(s=>({source:s.source,sha256:s.sourceSha256,profile:s.profile})),diagnostics:this.diagnostics,references:this.bindings.referenceRecords,declarations:declarations.sort((a,b)=>a.origin.localeCompare(b.origin)),expressions:[...this.expressionTypes].map(([n,v])=>({source:this.scope(n).source,span:n.span,...v})),calls:this.calls,obligations:this.obligations,recursiveTypes:this.recursiveTypes,kindEquations:this.kinds.trace,checkedLayers:['binding','signature-kind','nominal-type','local-generic-inference','recursive-data-formation'],pendingLayers:['contract-derivation-and-discharge','proof-and-evidence','recursive-value-interpretation','operator-applicability-and-equivalence','dimensional-correspondence','effects-and-execution']};
 }
}
export function checkProgramme(sources:SourceProcessingResult[],environment:InterfaceEnvironment={modules:[]},options:StaticOperatorOptions={}):StaticResult {
 try{const checker=new StaticChecker(sources,environment,options),result=checker.run();return {...result,operators:checker.operatorResolutions};}
 catch(error){return {profile:POLLYAXIS_PROFILE,status:'engine-failure',semanticAdmission:'not-checked',sources:sources.map(s=>({source:s.source,sha256:s.sourceSha256,profile:s.profile})),dependencies:[],interfaces:[],warnings:[],diagnostics:[...sources.flatMap(s=>s.diagnostics),diagnostic('static-engine',zero,'E_STATIC_ENGINE','engine','engine-failure',error instanceof Error?error.message:String(error))],references:[],declarations:[],expressions:[],calls:[],obligations:[],recursiveTypes:[],kindEquations:[],checkedLayers:[],pendingLayers:['static-analysis-interrupted']};}
}

/** Complete source input shares module syntax metadata while preserving each original source identity. */
export async function prepareProgrammeSources(inputs:{id:string;source:Uint8Array|string}[],tables:Unicode18Tables,environment:InterfaceEnvironment={modules:[]},options:SourceOptions={}):Promise<SourceProcessingResult[]> {
 const externalSyntax=options.externalSyntax??environment.modules.map(m=>m.syntax??{name:m.name,groups:[],operators:[],exports:Object.fromEntries(m.bindings.map(b=>[b.name,b.origin])),precedence:[]});
 const initial=await Promise.all(inputs.map(i=>processSource(i.id,i.source,tables,{...options,externalSyntax})));
 const sources=inputs.length<2?initial:await Promise.all(inputs.map((i,index)=>processSource(i.id,i.source,tables,{...options,externalSyntax,dependencyModules:initial.flatMap((s,j)=>j===index?[]:s.items.filter(n=>n.kind==='module').map(node=>({node,source:s.source})))})));
 return sources;
}
export async function processProgramme(inputs:{id:string;source:Uint8Array|string}[],tables:Unicode18Tables,environment:InterfaceEnvironment={modules:[]},options:SourceOptions&StructureEqualityOptions={}):Promise<StaticResult> {
 return checkProgramme(await prepareProgrammeSources(inputs,tables,environment,options),environment,options);
}
