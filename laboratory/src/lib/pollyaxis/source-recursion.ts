/** D.8: source-linked interpretation. This module never executes unchecked recursion. */
import {createHash} from 'node:crypto';
import {observeAffineApproximation,type CertifiedApproximationRequest,type CertifiedApproximation} from './recursion-approximation.ts';
import type {SyntaxNode} from './ast.ts';
import type {BindingGraph,BindingSymbol} from './bindings.ts';
import type {SourceSpan} from './source.ts';
import {checkedProductiveUse,type StaticObligation,type StaticResult} from './static-checker.ts';
import {kindKey,termKey,termOrigins,stronglyConnected,substitute,rigid,type TypeTerm,type Kind} from './types.ts';
import {interfaceDigest,standardInterfaces,standardOrigin,nativeInterfaceAuthority,parseNativeNumericLiteral,nativeValueType,nativeValueTerm,evaluateNativeTerm,evaluateNativeCallback,type NativeValue,type NativeEvaluation,type NativeReference,type InterfaceEnvironment} from './interfaces.ts';
import {verifyRationalRecursionCertificate,verifyRationalRecursionCasesCertificate,type RationalRecursionSystem,type RationalRecursionExpression,type RationalRecursionCertificate,type RationalCasesRecursionCertificate,type RationalRecursionSolution} from './recursion-polynomial.ts';
import {verifyFiniteProductRecursion,verifyNestedFiniteRecursion,type FiniteComponentCarrier,type FiniteComponentAssignment,type FiniteProductRecursion,type FiniteSelectorBlock,type NestedFiniteRecursionSolution} from './recursion-finite.ts';
import {verifyFunctionalSystem,evaluateFunctional,type FunctionalExpression,type FunctionalSystem,type FunctionalCallbackContract,type FunctionalCallbackResolver} from './recursion-functional.ts';
import {verifyRankedRecursion,type RecursionRanking} from './recursion-ranking.ts';
import {verifyCoalgebra,observeCoalgebra,type CoalgebraSystem,type CoalgebraStep} from './recursion-coalgebra.ts';
import {resolveDemandArgument,bindDemandCall,type DemandArgument,type DemandBindings} from './observation-demand.ts';
import {evaluate,truth,falsity,type Formula,type Term} from './propositions.ts';
import {retainedInvocationError,retainedInvocationFormation,dischargeRetainedInvocation,type RetainedInvocationInterpretation,type RetainedInvocationConsumer,type RetainedInvocationMechanism,type RetainedInvocationEvaluation} from './source-callback-contract.ts';
import {verifyProof,type ProofContext} from './proof-kernel.ts';
import {recursionContentKey,recursionContentEqual,recursionTargetDigest,recursionJson,recursionCertificate,verifyRecursionCertificate,recursionTheoremReference,recursionPremiseStatement,type RecursionTarget,type RecursionCertificate,type RecursionFamily,type RecursionProfile,type RecursionPremiseProof,type RecursionRequiredPremise,type RecursionCertificateResult} from './recursion-certificates.ts';
import {solveAffineRecursion,verifyFiniteRecursion,verifyStructuralRecursion,observeStructuralResult,verifyPartialRecursion,verifyProductiveRecursion,observeProductiveObservations,type Rational,type AffineForm,type AffineSystem,type FiniteRecursionModel,type ListRecursionSystem,type ListRecursionExpression,type FlatPartialSystem,type StreamRecursionSystem,type RecursionLimits,type RecursionResult,type AffineSolution,type FiniteRecursionSolution,type FlatPartialConclusion,type StructuralObservationArgument} from './recursion.ts';

export type SourceRecursionCarrier=
 |{kind:'rational-tuples';type:string}
 |{kind:'boolean-tuples';type:string}
 |{kind:'finite-product';components:readonly FiniteComponentCarrier[];selection?:readonly FiniteSelectorBlock[]}
 |{kind:'inductive-list';listType:string;elementType:string;constructors?:{empty:string;item:string}}
 |{kind:'flat-functions'}
 |{kind:'ranked-functions';ranking:RecursionRanking}
 |{kind:'continuous-functions'}
 |{kind:'stream-prefixes';streamType:string;elementType:string;constructor:string}
 |{kind:'coalgebra-prefixes';streamType:string;elementType:string;constructor:string};
/** An independent descriptor input is matched to its imported immutable binding.
 * Its mathematical contents are checked by the selected fixed interpretation procedure.
 */
export type SourceRecursionDescriptor={
 reference:NativeReference;consumerScopes:readonly string[];extent:readonly string[];
 profile:RecursionProfile;carrier:SourceRecursionCarrier;
 uniformGenerics?:readonly Kind[];
 callbackArguments?:Readonly<Record<string,Readonly<Record<string,readonly string[]>>>>;
 coinductiveFormation?:{context:string;proof:{nodes:RecursionPremiseProof['nodes'];target:string}};
 rationalCertificate?:RationalRecursionCertificate|RationalCasesRecursionCertificate;
 requiredPremises?:readonly {role:string;context:string}[];
};
export type SourceRecursionContract={reference:NativeReference;consumerScopes:readonly string[];family:RecursionFamily;descriptor:string};
export type SourceRecursionPrimitive={
 reference:NativeReference;consumerScopes:readonly string[];meaning:'stream-cons';
 signature:string;providerDigest:string;context:string;proof:{nodes:RecursionPremiseProof['nodes'];target:string};
};
/** The law includes the full strict observation relation: every parameter's
 * complete observation is necessary, and together they suffice for application.
 * A merely sufficient route on total values is not this mathematical premise. */
export type SourceRecursionFunctionLaw={reference:NativeReference;consumerScopes:readonly string[];parameterTypes:readonly string[];resultType:string;signature:string;providerDigest:string;law:'total'|'continuous';demand:'complete';invocation?:RetainedInvocationInterpretation;context:string;proof:{nodes:RecursionPremiseProof['nodes'];target:string}};
export type SourceRecursionOptions={
 descriptors?:readonly SourceRecursionDescriptor[];contracts?:readonly SourceRecursionContract[];
 certificates?:readonly RecursionCertificate[];premises?:readonly RecursionPremiseProof[];
 contexts?:Readonly<Record<string,ProofContext>>;primitives?:readonly SourceRecursionPrimitive[];
 functionLaws?:readonly SourceRecursionFunctionLaw[];
 limits?:RecursionLimits;
};
export type SourceRecursionSite={source:string;scope:string;span:SourceSpan;sha256:string};
export type SourceRecursionGroup={
 id:string;status:'established'|'invalid'|'refuted'|'ambiguous'|'unresolved'|'engine-failure';
 memberOrigins:string[];sites:SourceRecursionSite[];contractSites:SourceRecursionSite[];
 family?:RecursionFamily;profile?:RecursionProfile;descriptorOrigin?:string;
 target?:RecursionTarget;targetDigest?:string;certificate?:RecursionCertificate;
 theorem?:unknown;verification?:RecursionCertificateResult;reason?:string;capabilityGaps:string[];
 argumentObservations:Record<string,{argument:number;observation:string}[]>;
};
export type SourceRecursionReport={schema:'pollyaxis.source-recursion/1';status:SourceRecursionGroup['status'];groups:SourceRecursionGroup[];capabilityGaps:string[]};
export type SourceRecursionArgument=NativeValue|{tag:'list-spine';length:number;elementType:string;type?:string}|{tag:'list-observation';length:number;elementType:string;type?:string;read:(index:number)=>RecursionResult<NativeValue>}|{tag:'value-observation';type:string;read:()=>RecursionResult<NativeValue>}|{tag:'unavailable';type:string}|{tag:'inductive-list';type:string;elementType:string;items:readonly NativeValue[]};
export type SourceRecursionNativeConsumer=RetainedInvocationConsumer&{recordInvocationCondition?:(reference:NativeReference,args:readonly NativeValue[],mechanism:RetainedInvocationMechanism)=>void};
export type SourceRecursionObservationRequest={origin:string;arguments:readonly SourceRecursionArgument[];observation:'value'|'complete'|{kind:'prefix';length:number};scope?:string;typeArguments?:ReadonlyMap<string,TypeTerm>;callbackConsumer?:SourceRecursionNativeConsumer};
export type SourceRecursionObservation=NativeEvaluation&{conditionMechanisms?:RetainedInvocationMechanism[];completion?:'returned'|'partial-bottom'|'finite-prefix';targetDigest?:string;nominalList?:{type:string;constructors:{empty:string;item:string};length:number;elementType:string;read:(index:number)=>RecursionResult<NativeValue>}};
export type SourceRecursionDemand={relation:{revision:string;scope:string};requirement:Formula;arguments:readonly {argument:number;observation:string}[];completion:'total-finite'|'partial'|'finite-observations';carrier:SourceRecursionCarrier};
type Header={family:RecursionFamily;descriptor:string;sites:SourceRecursionSite[];identity:string};
type PrimitiveState={meanings:Map<string,SourceRecursionPrimitive>;failures:Map<string,string>};
type CheckedState={group:SourceRecursionGroup;descriptor:SourceRecursionDescriptor;model:AffineSystem|RationalRecursionSystem|FiniteRecursionModel|FiniteProductRecursion|ListRecursionSystem|FlatPartialSystem|StreamRecursionSystem|FunctionalSystem|CoalgebraSystem;result:RecursionResult<unknown>;types:Map<string,TypeTerm>;parameters:Map<string,readonly Term[]>;descriptorKinds:Map<string,Kind>;functionLaws:readonly SourceRecursionFunctionLaw[];callbackDeclarations:Map<string,{type:string;scope:string}>;scopes:Set<string>;limits?:RecursionLimits};
const checkedReports=new WeakMap<SourceRecursionReport,Map<string,CheckedState>>();
const formationContexts=new WeakMap<SourceRecursionReport,{graph:BindingGraph;stat:StaticResult;uses:Set<StaticObligation>;sources:string;dependencies:string;locks:string;syntax:string;status:SourceRecursionReport['status']}>();
// Source digests identify the original bytes. Also detect a change in the
// in-memory parse behind those digests. Record shared syntax once, since
// named AST accessors and the children list reference the same subtrees.
function formationSyntax(graph:BindingGraph):string{
 const seen=new Map<object,number>();
 const content=JSON.stringify(graph.sources.map(source=>source.items),(_key,item:unknown)=>{
  if(item===null||typeof item!=='object')return item;
  const index=seen.get(item);
  if(index!==undefined)return {sharedNode:index};
  seen.set(item,seen.size);
  return item;
 });
 return createHash('sha256').update(content).digest('hex');
}
const lexical=(a:string,b:string)=>a<b?-1:a>b?1:0;
const unique=(xs:readonly string[])=>[...new Set(xs)].sort(lexical);
const base=(n:SyntaxNode):SyntaxNode=>n.kind==='group'&&n.children?.[0]?base(n.children[0]):n;
const familyFor:Record<RecursionProfile,RecursionFamily>={'unique-affine':'unique','unique-rational':'unique','unique-finite':'unique','unique-finite-product':'unique','least-finite-product':'least','greatest-finite-product':'greatest','mixed-finite-product':'nested','well-founded-list':'wellFounded','well-founded-ranked':'wellFounded','least-finite':'least','greatest-finite':'greatest','partial-identity':'partial','partial-continuous':'partial','productive-stream':'productive','productive-coalgebra':'productive'};
const descriptorType:Record<RecursionFamily,string>={unique:'Domain',wellFounded:'Descent',least:'Lattice',greatest:'Lattice',partial:'PointedDomain',productive:'ObservationSystem',nested:'Lattice'};
class UnsupportedRecursion extends Error {}
class InvalidRecursion extends Error {}
function resolved(graph:BindingGraph,node:SyntaxNode):BindingSymbol|undefined {const r=graph.resolve(node);return r.status==='resolved'?r.access[0].symbol:undefined;}
function site(graph:BindingGraph,node:SyntaxNode):SourceRecursionSite {const scope=graph.nodeScopes.get(node),source=graph.sources.find(s=>s.source===scope?.source);return {source:scope?.source??'unknown',scope:scope?.id??'unknown',span:{...node.span},sha256:source?.sourceSha256??'unknown'};}
function primitiveBinding(graph:BindingGraph,origin:string):{revision:string;scope:string;digest:string;signature:string}|undefined {
 const matches=graph.environment.modules.flatMap(module=>module.bindings.filter(b=>b.origin===origin).map(binding=>({module,binding})));if(matches.length!==1)return;
 const {module,binding}=matches[0],lock=graph.environment.lock?.[module.name];
 if(!binding.type||!lock||lock.origin!==module.origin||lock.revision!==module.revision||lock.sha256!==interfaceDigest(module))return;
 return {revision:module.revision,scope:module.origin,digest:lock.sha256,signature:termKey(binding.type)};
}
export function recursionPrimitiveStatement(primitive:Omit<SourceRecursionPrimitive,'proof'|'context'>):Formula {
 const scope=primitive.reference.scope;return {tag:'predicate',origin:'pollyaxis.recursion::primitiveMeaning',revision:'1',scope,args:[{tag:'constant',origin:recursionContentKey(primitive),type:'pollyaxis.recursion::PrimitiveMeaning',scope}]};
}
function primitiveState(graph:BindingGraph,options:SourceRecursionOptions):PrimitiveState {
 const meanings=new Map<string,SourceRecursionPrimitive>(),failures=new Map<string,string>();
 for(const p of options.primitives??[]){
  const old=meanings.get(p.reference.origin);if(old&&!recursionContentEqual(old,p)){failures.set(p.reference.origin,'Conflicting primitive interpretation records');continue;}
  const binding=primitiveBinding(graph,p.reference.origin);
  if(!binding||p.reference.revision!==binding.revision||p.reference.scope!==binding.scope||p.providerDigest!==binding.digest||p.signature!==binding.signature){failures.set(p.reference.origin,'Primitive meaning differs from its exact locked source interface');continue;}
  const context=options.contexts?.[p.context],{proof,context:_context,...content}=p;void _context;
  if(!context||context.scope!==p.reference.scope){failures.set(p.reference.origin,'Primitive meaning has no independently admitted proof context');continue;}
  const checked=verifyProof(proof.nodes,proof.target,recursionPrimitiveStatement(content),context);
  if(checked.status!=='established'){failures.set(p.reference.origin,checked.reason??'Primitive meaning premise is not established');continue;}
  if(checked.usedAssumptions.length){failures.set(p.reference.origin,'Conditional primitive meaning assumptions require an independent actual discharge');continue;}
  meanings.set(p.reference.origin,p);
 }
 return {meanings,failures};
}

export function recursionFunctionLawStatement(law:Omit<SourceRecursionFunctionLaw,'proof'|'context'>):Formula {
 return {tag:'predicate',origin:'pollyaxis.recursion::functionalLaw',revision:'1',scope:law.reference.scope,args:[{tag:'constant',origin:recursionContentKey({law,observationRelation:'exact-strict-complete-demand-including-declared-invocation-conditions'}),type:'pollyaxis.recursion::FunctionalLaw',scope:law.reference.scope}]};
}
export function sourceRecursionCarrierFormation(graph:BindingGraph,stat:StaticResult,carrier:Extract<SourceRecursionCarrier,{kind:'coalgebra-prefixes'}>):unknown[] {
 const constructor=graph.symbols.get(carrier.constructor)?.external?.type,descriptors=[carrier.streamType,carrier.elementType,constructor?termKey(constructor):''],selected=new Map<string,BindingSymbol>();
 const visit=(symbol:BindingSymbol)=>{
  if(selected.has(symbol.origin)||!['record','variant','type','alias','axis','structure','type-alias'].includes(symbol.category))return;selected.set(symbol.origin,symbol);
  if(!symbol.node){const declaration=symbol.external;if(declaration){const types=[...(declaration.type?[declaration.type]:[]),...Object.values(declaration.fields??{}),...Object.values(declaration.constructors??{}).flat()];for(const origin of types.flatMap(termOrigins)){const dependency=graph.symbols.get(origin);if(dependency)visit(dependency);}}return;}
  const nodes=[symbol.node];while(nodes.length){const node=nodes.pop()!;nodes.push(...node.children??[]);if(node.kind==='reference'||node.kind==='identifier'){const dependency=resolved(graph,node);if(dependency)visit(dependency);}}
 };
 // A supplied functor can itself refer back into source, even through
 // several imported schemas. The provider-only part is bound separately
 // by recursionStreamFinalityStatement. At every return to source include
 // the actual declaration and resume its full formation closure.
 const imported=new Set<string>();
 function visitRoot(symbol:BindingSymbol):void{
  if(symbol.node){visit(symbol);return;}
  const binding=symbol.external;
  if(!binding||imported.has(symbol.origin))return;
  imported.add(symbol.origin);
  const components=[...(binding.type?[binding.type]:[]),...Object.values(binding.fields??{}),...Object.values(binding.constructors??{}).flat()];
  for(const origin of components.flatMap(termOrigins)){
   const dependency=graph.symbols.get(origin);
   if(dependency)visitRoot(dependency);
  }
 }
 for(const symbol of graph.symbols.values())if(descriptors.some(descriptor=>descriptor.includes(`@${symbol.origin}`)))visitRoot(symbol);
 return [...selected.values()].sort((a,b)=>lexical(a.origin,b.origin)).map(symbol=>{
  if(symbol.node)return {origin:symbol.origin,source:symbol.source,category:symbol.category,declaration:canonicalSource(graph,symbol.node),formation:recursionJson(stat.recursiveTypes.filter(record=>record.origins.includes(symbol.origin)))};
  const module=graph.environment.modules.find(module=>[...module.bindings,...module.opaqueTypes??[]].some(binding=>binding.origin===symbol.origin));
  return {origin:symbol.origin,category:symbol.category,external:recursionJson(symbol.external),authority:module?{origin:module.origin,revision:module.revision,digest:interfaceDigest(module)}:null};
 });
}
export function recursionStreamFinalityStatement(carrier:Extract<SourceRecursionCarrier,{kind:'coalgebra-prefixes'}>,scope:string,environment:InterfaceEnvironment,sourceFormation:unknown[]=[]):Formula {
 const bindings=new Map(environment.modules.flatMap(module=>[...module.bindings,...module.opaqueTypes??[]]).map(binding=>[binding.origin,binding])),constructor=bindings.get(carrier.constructor),descriptors=[carrier.streamType,carrier.elementType,constructor?.type?termKey(constructor.type):''],origins=new Set<string>();
 const visit=(origin:string)=>{if(origins.has(origin))return;origins.add(origin);const binding=bindings.get(origin);if(binding){const types=[...(binding.type?[binding.type]:[]),...Object.values(binding.fields??{}),...Object.values(binding.constructors??{}).flat()];types.flatMap(termOrigins).forEach(visit);}};
 for(const binding of bindings.values())if(binding.origin===carrier.constructor||descriptors.some(descriptor=>descriptor.includes(`@${binding.origin}`)))visit(binding.origin);
 const authorities=environment.modules.filter(module=>[...module.bindings,...module.opaqueTypes??[]].some(binding=>origins.has(binding.origin))).map(module=>({origin:module.origin,revision:module.revision,digest:interfaceDigest(module)})).sort((a,b)=>lexical(a.origin,b.origin));
 return {tag:'predicate',origin:'pollyaxis.recursion::streamFinality',revision:'1',scope,args:[{tag:'constant',origin:recursionContentKey({carrier,authorities,sourceFormation,functor:'element-times-state',observations:'all-natural-indexed-elements',equality:'all-finite-prefixes'}),type:'pollyaxis.recursion::FinalCoalgebra',scope}]};
}
function checkedFunctionLaws(graph:BindingGraph,options:SourceRecursionOptions):{laws:Map<string,SourceRecursionFunctionLaw>;failures:Map<string,string>} {
 const laws=new Map<string,SourceRecursionFunctionLaw>(),failures=new Map<string,string>();
 for(const law of options.functionLaws??[]){
  const old=laws.get(law.reference.origin);if(old&&!recursionContentEqual(old,law)){failures.set(law.reference.origin,'Conflicting mathematical callback contracts');continue;}
  const binding=primitiveBinding(graph,law.reference.origin),symbol=graph.symbols.get(law.reference.origin),signature=symbol?.external?.type;
  if(!binding||binding.revision!==law.reference.revision||binding.scope!==law.reference.scope||binding.digest!==law.providerDigest||binding.signature!==law.signature||symbol?.external?.category!=='fn'||signature?.tag!=='callable'||signature.category!=='fn'||signature.effects.length||signature.generics.length||!recursionContentEqual(signature.parameters.map(termKey),law.parameterTypes)||termKey(signature.result)!==law.resultType||law.demand!=='complete'||!['total','continuous'].includes(law.law)){failures.set(law.reference.origin,'Callback law differs from its exact immutable source interface');continue;}
  if(law.invocation){const invalid=retainedInvocationError(law.invocation,[...symbol.external.contracts??[],...signature.contracts],law.parameterTypes);if(invalid){failures.set(law.reference.origin,invalid);continue;}const formation=retainedInvocationFormation(law.invocation,graph.environment);if(formation){failures.set(law.reference.origin,formation.reason!);continue;}}
  const context=options.contexts?.[law.context],{proof,context:_context,...content}=law;void _context;
  if(!context||context.scope!==law.reference.scope){failures.set(law.reference.origin,'Callback law has no independently admitted proof context');continue;}
  const result=verifyProof(proof.nodes,proof.target,recursionFunctionLawStatement(content),context);
  if(result.status!=='established'||result.usedAssumptions.length){failures.set(law.reference.origin,result.reason??'Callback law requires its independent unconditional derivation');continue;}
  laws.set(law.reference.origin,law);
 }
 return {laws,failures};
}

// One private extent per joint extraction. It records actual source calls
// through aliases, returned closures and substituted higher-order arguments.
// Merely referencing a callable or declaring a helper is not an invocation.
class EquationExtent extends Set<string> { blockedInvocation=false; }

// Only reduce closed Boolean structure whose logical meaning has already been
// selected. Unknown observations, provider claims and arbitrary predicates need
// their own premises. This check never runs a source function or a provider.
function closedInvocationCondition(clause:SyntaxNode,bindings:DemandBindings,graph:BindingGraph):boolean|undefined {
 let remaining=2048;
 const inspect=(input:SyntaxNode,env:DemandBindings,depth:number):boolean|undefined=>{
  if(depth>150||--remaining<0)throw new UnsupportedRecursion('Source invocation condition exceeds the observation budget');
  const value=resolveDemandArgument(input,env,graph),node=graph.operatorApplications.get(base(value.node))??base(value.node);
  if(value.projection||value.application||value.type)return;
  if(node.kind==='literal'&&node.literalKind==='BOOLEAN')return node.value==='true';
  const args=(node.children??[]).filter(child=>child.kind!=='operator');
  const read=(index:number)=>inspect(args[index],value.bindings,depth+1);
  if(node.kind==='if'&&args.length===3){const test=read(0);return test===undefined?undefined:read(test?1:2);}
  if(node.kind!=='operator-chain')return;
  if(node.logicalOperator==='not'&&args.length===1){const arg=read(0);return arg===undefined?undefined:evaluate({tag:'not',arg:arg?truth:falsity},{});}
  if(args.length!==2)return;
  const left=read(0),right=read(1);
  if(left===undefined||right===undefined)return;
  const tag=node.logicalOperator;
  if(tag==='and'||tag==='or'||tag==='implies')return evaluate({tag,left:left?truth:falsity,right:right?truth:falsity},{});
 };
 return inspect(clause,bindings,0);
}

/** A controlled definitional reduction used only to extract equations. Complete source remains
 * in the target. Group references are held fixed, so this cannot unfold the claimed solution.
 */
function reduceSource(graph:BindingGraph,argument:DemandArgument,extent:ReadonlySet<string>,active=new Set<SyntaxNode>()):DemandArgument {
 const resolvedArgument=resolveDemandArgument(argument.node,argument.bindings,graph),bindings=resolvedArgument.bindings,node=graph.operatorApplications.get(base(resolvedArgument.node))??base(resolvedArgument.node);
 if(active.size>200)throw new UnsupportedRecursion('Source equation reduction budget exhausted');
 if(active.has(node))throw new UnsupportedRecursion('Cyclic source helper is outside the selected interpretation extent');
 const next=new Set(active).add(node),reduce=(n:SyntaxNode,b:DemandBindings=bindings)=>reduceSource(graph,{node:n,bindings:b},extent,next);
 if(resolvedArgument.type||resolvedArgument.projection||resolvedArgument.application)return resolvedArgument;
 if(node.kind==='reference'||node.kind==='identifier'){
  const symbol=resolved(graph,node);if(!symbol)throw new UnsupportedRecursion('Unresolved source equation reference');
  if(extent.has(symbol.origin))return {node,bindings};
  if(symbol.category==='let'&&symbol.node?.body)return reduce(symbol.node.body);
  if(['fn','predicate','operator-declaration'].includes(symbol.category)&&symbol.node?.body)return {node:symbol.node,bindings};
 }
 if(node.kind==='local'&&node.body)return reduce(node.body);
 if(node.kind==='generic'&&node.children?.[0])return reduce(node.children[0]);
 if(node.kind==='field'&&node.children?.[0]){
  const owner=reduce(node.children[0]);const field=owner.node.kind==='record-expression'?owner.node.children?.find(n=>n.kind==='field-initialisers')?.children?.find(n=>n.name===node.name):undefined;
  if(field?.body)return reduce(field.body,owner.bindings);
 }
 if(node.kind==='call'){
  const [target,...args]=node.children??[];if(!target)throw new InvalidRecursion('Source call has no target');
  const callable=reduce(target),origin=graph.declarations.get(callable.node)?.origin??(['reference','identifier'].includes(callable.node.kind)?resolved(graph,callable.node)?.origin:undefined);
  if(origin&&extent.has(origin))return {node,bindings};
  if(callable.node.body&&['fn','predicate','lambda','operator-declaration'].includes(callable.node.kind)){
   const bound=bindDemandCall(callable,args,bindings,graph,undefined,node);if(!bound)throw new InvalidRecursion('Source callable substitution does not match its parameter scope');
   if(extent instanceof EquationExtent&&callable.node.contract?.children?.some(clause=>closedInvocationCondition(clause,bound,graph)===false))extent.blockedInvocation=true;
   return reduce(callable.node.body,bound);
  }
 }
 if(node.kind==='if'){
  const [condition,yes,no]=node.children??[],test=condition&&reduce(condition);
  if(test?.node.kind==='literal'&&test.node.literalKind==='BOOLEAN'&&yes&&no)return reduce(test.node.value==='true'?yes:no);
 }
 return {node,bindings};
}

function header(graph:BindingGraph,node:SyntaxNode,options:SourceRecursionOptions):Header {
 if(!node.contract)throw new InvalidRecursion('Recursive group has no interpretation header');
 const sites:SourceRecursionSite[]=[];const seen=new Set<SyntaxNode>();
 const resolveHeader=(n:SyntaxNode):Header=>{
  n=base(n);if(seen.has(n))throw new InvalidRecursion('Recursive interpretation header attempts circular self-authorisation');seen.add(n);
  if(['reference','identifier'].includes(n.kind)){
   const symbol=resolved(graph,n);if(!symbol)throw new UnsupportedRecursion('Recursive interpretation header is unresolved');
   if(graph.recursiveGroups.has(symbol))throw new InvalidRecursion('Recursive interpretation obtains authority from its own unchecked group');
   if(symbol.category==='let'&&symbol.node?.body){sites.push(site(graph,symbol.node.body));return resolveHeader(symbol.node.body);}
   const matches=(options.contracts??[]).filter(c=>c.reference.origin===symbol.origin);
   if(!matches.length)throw new UnsupportedRecursion('Opaque Recursion::Contract has no admitted selected interpretation');
   if(matches.some(c=>!recursionContentEqual(c,matches[0])))throw new InvalidRecursion('Conflicting immutable recursion contract identities');
   const contract=matches[0],binding=primitiveBinding(graph,symbol.origin),scope=graph.nodeScopes.get(node)?.id??'';
   if(!binding||binding.revision!==contract.reference.revision||binding.scope!==contract.reference.scope)throw new InvalidRecursion('Imported recursion contract does not match its locked source origin');
   if(!contract.consumerScopes.includes(scope))throw new UnsupportedRecursion('Recursive contract is outside its admitted source scope');
   return {family:contract.family,descriptor:contract.descriptor,sites,identity:recursionContentKey([contract.reference,contract.descriptor,contract.family])};
  }
  if(n.kind==='call'){
   const [target,descriptor,...extra]=n.children??[];if(!target||!descriptor||extra.length)throw new InvalidRecursion('Recursion constructor requires exactly one descriptor');
   const callee=reduceSource(graph,{node:target,bindings:new Map()},new Set()),symbol=resolved(graph,callee.node),family=(Object.keys(descriptorType) as RecursionFamily[]).find(f=>f!=='nested'&&symbol?.origin===standardOrigin('Recursion',f));
   if(!family)throw new UnsupportedRecursion('Recursive source header does not select an admitted interpretation constructor');
   const supplied=graph.environment.modules.find(m=>m.name==='Recursion'),canonical=standardInterfaces().modules.find(m=>m.name==='Recursion');
   if(!supplied||!canonical||interfaceDigest(supplied)!==interfaceDigest(canonical)||!primitiveBinding(graph,symbol!.origin))throw new UnsupportedRecursion('Recursion constructor is not the independently locked standard interface');
   const value=reduceSource(graph,{node:descriptor,bindings:new Map()},new Set()),description=['reference','identifier'].includes(value.node.kind)?resolved(graph,value.node):undefined;
   if(!description)throw new UnsupportedRecursion('Recursion descriptor expression requires a separately checked immutable value interpretation');
   if(graph.recursiveGroups.has(description))throw new InvalidRecursion('A recursive group cannot supply its own interpretation descriptor');
   sites.push(site(graph,n));return {family,descriptor:description.origin,sites,identity:recursionContentKey([family,description.origin])};
  }
  throw new UnsupportedRecursion('Source recursion contract expression has no admitted identity interpretation');
 };
 const found=resolveHeader(node.contract);return {...found,sites:[site(graph,node.contract),...sites].filter((x,i,all)=>all.findIndex(y=>y.source===x.source&&y.span.start===x.span.start&&y.span.end===x.span.end)===i)};
}

/** Alpha-normalisation uses resolved binder positions, while nominal origins stay exact. */
function canonicalSource(graph:BindingGraph,node:SyntaxNode,bindings=new Map<string,string>(),path='root'):unknown {
 const n=base(node),environment=new Map(bindings);
 const bind=(items:SyntaxNode[]|undefined,role:string)=>{for(const [i,p] of (items??[]).entries()){const symbol=graph.declarations.get(p);if(symbol)environment.set(symbol.origin,`${path}/${role}:${i}`);}};
 bind(n.genericParameters,'generic');bind(n.parameters,'parameter');
 if(n.kind==='match-arm')bind(n.children?.find(c=>c.kind==='pattern-bindings')?.children,'payload');
 if(n.kind==='quantifier'){const p=n.children?.[0],symbol=p&&graph.declarations.get(p);if(symbol)environment.set(symbol.origin,`${path}/quantified:0`);}
 if(n.kind==='local'){
  const items=n.items??[],locals=new Map(items.flatMap(item=>{const symbol=graph.declarations.get(item);return symbol?[[symbol.origin,item] as const]:[]})),ordered:string[]=[],visited=new Set<SyntaxNode>();
  const discover=(current:SyntaxNode)=>{
   if(visited.has(current))return;visited.add(current);
   if(current.kind==='reference'||current.kind==='identifier'){const symbol=resolved(graph,current),declaration=symbol&&locals.get(symbol.origin);if(declaration&&!ordered.includes(symbol!.origin)){ordered.push(symbol!.origin);discover(declaration);}return;}
   for(const child of current.children??[])discover(child);
  };
  if(n.body)discover(n.body);
  const roughEnvironment=new Map([...environment,...[...locals.keys()].map(origin=>[origin,`${path}/unlabelled-local`] as const)]);
  const remaining=[...locals.keys()].filter(origin=>!ordered.includes(origin)).sort((a,b)=>lexical(recursionContentKey(canonicalSource(graph,locals.get(a)!,roughEnvironment,`${path}/local-shape`)),recursionContentKey(canonicalSource(graph,locals.get(b)!,roughEnvironment,`${path}/local-shape`)))||lexical(a,b));
  for(const origin of remaining)if(!ordered.includes(origin)){ordered.push(origin);discover(locals.get(origin)!);}
  ordered.forEach((origin,i)=>environment.set(origin,`${path}/local:${i}`));
  const declarations=ordered.map((origin,i)=>canonicalSource(graph,locals.get(origin)!,environment,`${path}/declaration:${i}`));
  const other=items.filter(item=>!graph.declarations.has(item)).map(item=>canonicalSource(graph,item,environment,`${path}/local-item`)).sort((a,b)=>lexical(recursionContentKey(a),recursionContentKey(b)));
  return {attributes:{kind:'local'},declarations,other,body:n.body?canonicalSource(graph,n.body,environment,`${path}/body`):null};
 }
 const own=graph.declarations.get(n),bound=own&&environment.get(own.origin);
 if(n.kind==='reference'||n.kind==='identifier'){
  const symbol=resolved(graph,n)??own;if(!symbol)throw new UnsupportedRecursion('Complete recursive target contains an unresolved reference');
  return environment.has(symbol.origin)?['bound',environment.get(symbol.origin)]:['origin',symbol.origin];
 }
 const attributes=Object.fromEntries(['kind','literalKind','value','category','mode','association','fixity','groupName','representation','activation'].filter(k=>n[k]!==undefined).map(k=>[k,n[k]]));
 if(bound)attributes.binder=bound;else if(n.name&&['field','field-initialiser','field-suffix','constructor'].includes(n.kind))attributes.name=n.name;
 let children=n.children??[];
 if(n.kind==='field-initialisers')children=[...children].sort((a,b)=>lexical(a.name??'',b.name??''));
 const operator=graph.operatorApplications.get(n),substitutions=graph.callSubstitutions.get(n);
 const instantiation=substitutions&&[...substitutions].map(([origin,type])=>{const parameter=graph.symbols.get(origin),owner=parameter?.owner?graph.symbols.get(parameter.owner):undefined,index=owner?.node?.genericParameters?.findIndex(p=>graph.declarations.get(p)?.origin===origin)??-1;return [owner&&index>=0?`${owner.origin}/generic:${index}`:environment.get(origin)??origin,canonicalType(type,environment)];}).sort((a,b)=>lexical(String(a[0]),String(b[0])));
 return {attributes,children:children.map((c,i)=>canonicalSource(graph,c,environment,`${path}/${c.kind}:${i}`)),...(operator?{checkedOperator:canonicalSource(graph,operator,environment,`${path}/checked-operator`)}:{}),...(instantiation?.length?{instantiation}:{})};
}
function canonicalType(type:TypeTerm,bindings:ReadonlyMap<string,string>):unknown {
 if(type.tag==='atom')return ['nominal',type.origin,kindKey(type.kind)];
 if(type.tag==='rigid')return ['bound-type',bindings.get(type.origin)??type.origin,kindKey(type.kind)];
 if(type.tag==='apply')return ['application',canonicalType(type.head,bindings),type.arguments.map(t=>canonicalType(t,bindings)),kindKey(type.kind)];
 if(type.tag==='callable')return ['callable',type.category,type.parameters.map(t=>canonicalType(t,bindings)),canonicalType(type.result,bindings),type.generics.map((p,i)=>[i,kindKey(p.kind)]),[...type.effects].sort(lexical)];
 if(type.tag==='proposition')return ['proposition'];
 throw new UnsupportedRecursion('Recursive source signature has an unresolved type or kind');
}
function sourceTarget(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],groups:SyntaxNode[],head:Header,descriptor:SourceRecursionDescriptor,primitives:PrimitiveState):RecursionTarget {
 const definitions:Record<string,unknown>={},captures:Record<string,unknown>={},dependencies=new Set<string>(),active=new Set<string>(),memberSet=new Set(members.map(m=>m.origin));
 const containers=members.flatMap(m=>m.node?[{source:m.source,node:m.node}]:[]);
 const internal=(symbol:BindingSymbol)=>symbol.node&&containers.some(c=>c.source===symbol.source&&symbol.node!.span.start>=c.node.span.start&&symbol.node!.span.end<=c.node.span.end);
 const binderToken=(symbol:BindingSymbol):string=>{
  const owner=symbol.scope.node,parameters=symbol.category==='generic'?owner?.genericParameters:symbol.category==='parameter'?owner?.parameters:symbol.category==='pattern'?owner?.children?.find(n=>n.kind==='pattern-bindings')?.children:symbol.category==='quantified'?owner?.children?.slice(0,1):undefined;
  const index=parameters?.findIndex(n=>graph.declarations.get(n)?.origin===symbol.origin)??-1;
  return `captured:${symbol.owner??symbol.scope.id}/${symbol.category}:${index}`;
 };
 const externalBinders=new Map([...graph.symbols.values()].filter(s=>['parameter','generic','pattern','quantified'].includes(s.category)&&!internal(s)).map(s=>[s.origin,binderToken(s)]));
 const collected=new Set<SyntaxNode>();
 const collect=(n:SyntaxNode)=>{if(collected.has(n))return;collected.add(n);for(const c of n.children??[])collect(c);const operator=graph.operatorApplications.get(n);if(operator)collect(operator);if(n.kind!=='reference'&&n.kind!=='identifier')return;const symbol=resolved(graph,n);if(!symbol)return;
  if(symbol.external||symbol.category==='constructor'&&symbol.source.startsWith('interface:')){dependencies.add(symbol.owner??symbol.origin);return;}
  if(!symbol.node||memberSet.has(symbol.origin)||active.has(symbol.origin)||internal(symbol)||['evidence','assumption'].includes(symbol.category))return;
  active.add(symbol.origin);const type=stat.declarations.find(d=>d.origin===symbol.origin)?.type;
  const key=externalBinders.get(symbol.origin)??symbol.origin;
  if(externalBinders.has(symbol.origin)){
   const owner=symbol.owner?graph.symbols.get(symbol.owner):undefined,ownerType=owner&&stat.declarations.find(d=>d.origin===owner.origin)?.type;
   captures[key]={origin:key,source:symbol.source,category:symbol.category,owner:symbol.owner??symbol.scope.id,type:type?canonicalType(type,externalBinders):null,ownerSignature:ownerType?canonicalType(ownerType,externalBinders):null,ownerContract:owner?.node?.contract?canonicalSource(graph,owner.node.contract,externalBinders):null};
   return;
  }
  containers.push({source:symbol.source,node:symbol.node});
  captures[key]={origin:key,source:symbol.source,category:symbol.category,type:symbol.category==='group-declaration'?['non-value-declaration','group-declaration']:type?canonicalType(type,externalBinders):null,definition:canonicalSource(graph,symbol.node,externalBinders)};collect(symbol.node);
 };
 for(const m of [...members].sort((a,b)=>lexical(a.origin,b.origin))){
  const declared=stat.declarations.find(d=>d.origin===m.origin);if(!m.node||!declared)throw new InvalidRecursion('Recursive member has no checked source signature');
  const binders=new Map([...externalBinders,...(m.node.genericParameters??[]).map((p,i)=>[graph.declarations.get(p)!.origin,`generic:${i}`] as const)]);
  definitions[m.origin]={origin:m.origin,module:m.scope.module,source:m.source,category:m.category,type:canonicalType(declared.type,binders),body:canonicalSource(graph,m.node,externalBinders),contracts:m.node.contract?canonicalSource(graph,m.node.contract,externalBinders):null};collect(m.node);
 }
 for(const group of groups){if(group.contract)collect(group.contract);for(const item of group.items??[])if(item.kind==='check')collect(item);}
 for(const parameters of Object.values(descriptor.callbackArguments??{}))for(const origins of Object.values(parameters))for(const origin of origins)dependencies.add(origin);
 const dependencyRecords=graph.environment.modules.filter(m=>[...m.bindings,...m.opaqueTypes??[]].some(b=>dependencies.has(b.origin))).map(m=>({origin:m.origin,revision:m.revision,digest:interfaceDigest(m),bindings:[...m.bindings,...m.opaqueTypes??[]].filter(b=>dependencies.has(b.origin)).map(b=>({origin:b.origin,definition:recursionJson(b)})).sort((a,b)=>lexical(a.origin,b.origin))})).sort((a,b)=>lexical(a.origin,b.origin));
 const {requiredPremises,...descriptorContent}=descriptor;
 return {schema:'pollyaxis.recursion-target/1',extent:[...memberSet].sort(lexical),family:head.family,profile:descriptor.profile,
  descriptor:recursionJson({...descriptorContent,consumerScopes:[...descriptor.consumerScopes].sort(lexical),extent:[...descriptor.extent].sort(lexical),requiredPremises:[...(requiredPremises??[])].sort((a,b)=>lexical(a.role,b.role))}),
  definitions,headers:groups.map(g=>canonicalSource(graph,g.contract!)).sort((a,b)=>lexical(recursionContentKey(a),recursionContentKey(b))),dependencies:dependencyRecords,captures,
  observations:{carrier:recursionJson(descriptor.carrier),primitiveMeanings:[...primitives.meanings.values()].filter(p=>descriptor.carrier.kind==='stream-prefixes'&&p.reference.origin===descriptor.carrier.constructor).map(({proof:_proof,context:_context,...p})=>{void _proof;void _context;return p;}).sort((a,b)=>lexical(a.reference.origin,b.reference.origin))},
  checks:groups.flatMap(g=>(g.items??[]).filter(i=>i.kind==='check').map(i=>canonicalSource(graph,i))).sort((a,b)=>lexical(recursionContentKey(a),recursionContentKey(b))),equations:{status:'not-extracted'}};
}

function expressionType(graph:BindingGraph,stat:StaticResult,node:SyntaxNode):TypeTerm|undefined {
 const source=graph.nodeScopes.get(node)?.source;return stat.expressions.find(e=>e.source===source&&e.span.start===node.span.start&&e.span.end===node.span.end)?.type??(graph.declarations.get(node)&&stat.declarations.find(d=>d.origin===graph.declarations.get(node)!.origin)?.type);
}
function literal(graph:BindingGraph,stat:StaticResult,node:SyntaxNode,type?:string):NativeValue|undefined {
 if(node.kind!=='literal')return;
 if(node.literalKind==='BOOLEAN')return {tag:'boolean',value:node.value==='true'};
 if(node.literalKind==='TEXT'||node.literalKind==='SCALAR')return {tag:node.literalKind==='TEXT'?'text':'scalar',value:node.value??''};
 if(node.literalKind==='NUMBER'){
  const descriptor=type??(expressionType(graph,stat,node)&&termKey(expressionType(graph,stat,node)!));if(!descriptor)throw new UnsupportedRecursion('Numeric recursive source literal has no formed descriptor');
  const evaluated=parseNativeNumericLiteral(node.value??'',descriptor,{environment:graph.environment,scope:graph.nodeScopes.get(node)?.id??'unknown'});
  if(evaluated.status!=='established'||!evaluated.value)throw new UnsupportedRecursion(evaluated.reason??'Numeric literal interpretation is unresolved');return evaluated.value;
 }
 return;
}
function callSource(graph:BindingGraph,argument:DemandArgument,extent:ReadonlySet<string>):{origin:string;node:SyntaxNode;definition?:SyntaxNode;arguments:DemandArgument[]}|undefined {
 if(argument.node.kind!=='call')return;const [target,...args]=argument.node.children??[];if(!target)return;
 const value=reduceSource(graph,{node:target,bindings:argument.bindings},extent),symbol=graph.declarations.get(value.node)??(['reference','identifier'].includes(value.node.kind)?resolved(graph,value.node):undefined);
 return symbol?{origin:symbol.origin,node:argument.node,definition:symbol.node,arguments:args.map(node=>({node,bindings:argument.bindings}))}:undefined;
}
const rational=(numerator:bigint,denominator=1n):Rational=>{if(denominator===0n)throw new InvalidRecursion('Zero denominator in source affine equation');if(denominator<0n){numerator=-numerator;denominator=-denominator;}let a=numerator<0n?-numerator:numerator,b=denominator;while(b){const r=a%b;a=b;b=r;}return {tag:'rational',numerator:numerator/a,denominator:denominator/a};};
const plus=(a:Rational,b:Rational)=>rational(a.numerator*b.denominator+b.numerator*a.denominator,a.denominator*b.denominator);
const times=(a:Rational,b:Rational)=>rational(a.numerator*b.numerator,a.denominator*b.denominator);
const zero=()=>rational(0n),one=()=>rational(1n);
function affineSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent):AffineSystem {
 if(descriptor.carrier.kind!=='rational-tuples'||descriptor.carrier.type!==`@${standardOrigin('Core','Rational')}`)throw new InvalidRecursion('Affine source carrier must be the exact admitted rational tuple domain');
 const equations:Record<string,AffineForm>={},type=descriptor.carrier.type;
 const scale=(a:AffineForm,f:Rational):AffineForm=>({constant:times(a.constant,f),coefficients:Object.fromEntries(Object.entries(a.coefficients).map(([k,x])=>[k,times(x,f)]))});
 const add=(a:AffineForm,b:AffineForm):AffineForm=>({constant:plus(a.constant,b.constant),coefficients:Object.fromEntries(unique([...Object.keys(a.coefficients),...Object.keys(b.coefficients)]).map(k=>[k,plus(a.coefficients[k]??zero(),b.coefficients[k]??zero())]))});
 const extract=(argument:DemandArgument,depth=0):AffineForm=>{
  if(depth>150)throw new UnsupportedRecursion('Affine source extraction budget exhausted');const a=reduceSource(graph,argument,extent),n=a.node,v=literal(graph,stat,n,type);
  if(v){if(v.tag!=='rational')throw new InvalidRecursion('Affine equation contains a nonrational literal');return {constant:v,coefficients:{}};}
  if(n.kind==='reference'||n.kind==='identifier'){const symbol=resolved(graph,n);if(symbol&&extent.has(symbol.origin))return {constant:zero(),coefficients:{[symbol.origin]:one()}};throw new UnsupportedRecursion('Affine equation contains a parameter or external value without its exact interpretation');}
  const call=callSource(graph,a,extent);if(!call)throw new UnsupportedRecursion(`Source construct ${n.kind} is outside the affine equation profile`);
  if(typeof nativeInterfaceAuthority(call.origin,graph.environment)==='string')throw new UnsupportedRecursion('Affine operation has no independently admitted exact rational meaning');
  const args=call.arguments.map(x=>extract(x,depth+1));
  if(call.origin===standardOrigin('Rational','add')&&args.length===2)return add(args[0],args[1]);
  if(call.origin===standardOrigin('Rational','subtract')&&args.length===2)return add(args[0],scale(args[1],rational(-1n)));
  if(call.origin===standardOrigin('Rational','multiply')&&args.length===2){const constant=(x:AffineForm)=>Object.values(x.coefficients).every(v=>v.numerator===0n);if(constant(args[0]))return scale(args[1],args[0].constant);if(constant(args[1]))return scale(args[0],args[1].constant);throw new UnsupportedRecursion('Nonlinear source multiplication is outside the affine theorem');}
  if(call.origin===standardOrigin('Rational','divide')&&args.length===2){if(Object.values(args[1].coefficients).some(v=>v.numerator!==0n))throw new UnsupportedRecursion('Variable source denominator is outside the affine theorem');return scale(args[0],rational(args[1].constant.denominator,args[1].constant.numerator));}
  throw new UnsupportedRecursion('Source rational call has no admitted affine extraction rule');
 };
 for(const m of members){const d=stat.declarations.find(d=>d.origin===m.origin);if(m.category!=='let'||!m.node?.body||!d||termKey(d.type)!==type)throw new InvalidRecursion('Affine certificate extent must contain precisely typed rational value equations');equations[m.origin]=extract({node:m.node.body,bindings:new Map()});}
 return {extent:[...extent].sort(lexical),equations};
}
/** Nonlinear arithmetic retains the exact complete source expression, including
 * original divisor occurrences. No candidate value is used during extraction. */
function rationalSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent):RationalRecursionSystem {
 if(descriptor.carrier.kind!=='rational-tuples'||descriptor.carrier.type!==`@${standardOrigin('Core','Rational')}`)throw new InvalidRecursion('Rational relation carrier must be the exact admitted rational tuple domain');
 const type=descriptor.carrier.type,equations:Record<string,RationalRecursionExpression>={};
 const extract=(argument:DemandArgument,depth=0,payloads:ReadonlyMap<string,RationalRecursionExpression>=new Map()):RationalRecursionExpression=>{
  if(depth>150)throw new UnsupportedRecursion('Rational source extraction budget exhausted');const a=reduceSource(graph,argument,extent),n=a.node,v=literal(graph,stat,n,type);
  if(v){if(v.tag!=='rational')throw new InvalidRecursion('Rational equation contains a nonrational literal');return {tag:'literal',value:v};}
  if(n.kind==='reference'||n.kind==='identifier'){const symbol=resolved(graph,n);if(symbol&&extent.has(symbol.origin))return {tag:'variable',origin:symbol.origin};if(symbol&&payloads.has(symbol.origin))return payloads.get(symbol.origin)!;throw new UnsupportedRecursion('Rational equation contains a parameter or external value without its exact interpretation');}
  if(n.kind==='match'){
   const [subject,...arms]=n.children??[];if(!subject)throw new InvalidRecursion('Rational Result elimination has no subject');const value=reduceSource(graph,{node:subject,bindings:a.bindings},extent),division=callSource(graph,value,extent);
   if(!division||division.origin!==standardOrigin('Rational','divide')||division.arguments.length!==2||typeof nativeInterfaceAuthority(division.origin,graph.environment)==='string')throw new UnsupportedRecursion('Rational match requires the independently admitted exact division Result meaning');
   const numerator=extract(division.arguments[0],depth+1,payloads),denominator=extract(division.arguments[1],depth+1,payloads),branches=new Map<string,RationalRecursionExpression>();
   for(const arm of arms){const reference=arm.children?.find(c=>c.kind==='reference'),constructor=reference&&resolved(graph,reference)?.origin,parameters=arm.children?.find(c=>c.kind==='pattern-bindings')?.children??[],body=arm.children?.at(-1);
    if(arm.kind!=='match-arm'||!constructor||![`${standardOrigin('Core','Result')}::Ok`,`${standardOrigin('Core','Result')}::Error`].includes(constructor)||branches.has(constructor)||parameters.length!==1||!body)throw new InvalidRecursion('Rational division must retain exactly its typed Ok and Error source arms');
    const bound=new Map(payloads),parameter=graph.declarations.get(parameters[0]);if(constructor===`${standardOrigin('Core','Result')}::Ok`&&parameter)bound.set(parameter.origin,{tag:'divide',left:numerator,right:denominator});
    branches.set(constructor,extract({node:body,bindings:a.bindings},depth+1,bound));
   }
   if(branches.size!==2)throw new InvalidRecursion('Rational division source elimination omits a Result constructor');
   return {tag:'if-zero',test:denominator,zero:branches.get(`${standardOrigin('Core','Result')}::Error`)!,nonzero:branches.get(`${standardOrigin('Core','Result')}::Ok`)!};
  }
  const call=callSource(graph,a,extent);if(!call)throw new UnsupportedRecursion(`Source construct ${n.kind} has no checked rational relation extraction rule`);
  if(typeof nativeInterfaceAuthority(call.origin,graph.environment)==='string')throw new UnsupportedRecursion('Rational operation has no independently admitted exact meaning');
  const tag=(['add','subtract','multiply'] as const).find(name=>call.origin===standardOrigin('Rational',name));
  if(!tag||call.arguments.length!==2)throw new UnsupportedRecursion('Rational call requires its exact typed arithmetic or Result elimination rule');
  return {tag,left:extract(call.arguments[0],depth+1,payloads),right:extract(call.arguments[1],depth+1,payloads)};
 };
 for(const m of members){const d=stat.declarations.find(d=>d.origin===m.origin);if(m.category!=='let'||!m.node?.body||!d||termKey(d.type)!==type)throw new InvalidRecursion('Rational relation extent must contain precisely typed rational value equations');equations[m.origin]=extract({node:m.node.body,bindings:new Map()});}
 return {extent:[...extent].sort(lexical),equations};
}
function booleanSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent,limit=4096):FiniteRecursionModel {
 if(descriptor.carrier.kind!=='boolean-tuples'||descriptor.carrier.type!==`@${standardOrigin('Core','Boolean')}`)throw new InvalidRecursion('Finite Boolean source interpretation requires the complete exact Boolean tuple carrier');
 const names=members.map(m=>m.origin).sort(lexical),count=2**names.length;
 if(count>limit||!Number.isSafeInteger(count))throw new UnsupportedRecursion('Complete finite source carrier exceeds the admitted checking budget');
 for(const m of members){const d=stat.declarations.find(d=>d.origin===m.origin);if(m.category!=='let'||!m.node?.body||!d||termKey(d.type)!==descriptor.carrier.type)throw new InvalidRecursion('Finite Boolean theorem extent contains an incompatible source equation');}
 const evaluate=(argument:DemandArgument,values:Record<string,NativeValue>,depth=0):boolean=>{
  if(depth>150)throw new UnsupportedRecursion('Finite source expression checking budget exhausted');const a=reduceSource(graph,argument,extent),n=a.node;
  if(n.kind==='literal'&&n.literalKind==='BOOLEAN')return n.value==='true';
  if(n.kind==='reference'||n.kind==='identifier'){const origin=resolved(graph,n)?.origin,v=origin?values[origin]:undefined;if(v?.tag==='boolean')return v.value;throw new UnsupportedRecursion('Finite source reference has no admitted Boolean value');}
  if(n.kind==='if'){const [c,y,z]=n.children??[];if(!c||!y||!z)throw new InvalidRecursion('Malformed source conditional');return evaluate({node:evaluate({node:c,bindings:a.bindings},values,depth+1)?y:z,bindings:a.bindings},values,depth+1);}
  if(n.kind==='operator-chain'){
   const parts=n.children??[],operators=parts.filter(x=>x.kind==='operator').map(x=>x.value),args=parts.filter(x=>x.kind!=='operator');
   if(operators.length===1&&operators[0]==='not'&&args.length===1)return !evaluate({node:args[0],bindings:a.bindings},values,depth+1);
   if(operators.length===1&&args.length===2){const left=evaluate({node:args[0],bindings:a.bindings},values,depth+1),right=evaluate({node:args[1],bindings:a.bindings},values,depth+1);if(operators[0]==='and')return left&&right;if(operators[0]==='or')return left||right;if(operators[0]==='implies')return !left||right;}
  }
  throw new UnsupportedRecursion(`Source construct ${n.kind} has no checked finite Boolean equation rule`);
 };
 const carrier=Array.from({length:count},(_,i)=>({key:names.length?i.toString(2).padStart(names.length,'0'):'unit',values:Object.fromEntries(names.map((name,j)=>[name,{tag:'boolean' as const,value:!!(i&(2**(names.length-1-j)))}]))}));
 const table=carrier.map(element=>[element.key,names.length?names.map(name=>evaluate({node:members.find(m=>m.origin===name)!.node!.body!,bindings:new Map()},element.values)?'1':'0').join(''):'unit'] as [string,string]);
 const order=carrier.flatMap(a=>carrier.filter(b=>names.every(name=>!(a.values[name] as Extract<NativeValue,{tag:'boolean'}>).value||(b.values[name] as Extract<NativeValue,{tag:'boolean'}>).value)).map(b=>[a.key,b.key] as [string,string]));
 return {extent:names,carrier,table,order};
}
/** Evaluates every complete joint input using only existing checked native
 * meanings and source definitional substitution. Descriptor tables cannot
 * assert the meaning of an unchecked source operation. */
function finiteProductSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent,limits?:RecursionLimits):FiniteProductRecursion {
 const carrier=descriptor.carrier;if(carrier.kind!=='finite-product')throw new InvalidRecursion('General finite source interpretation requires explicit typed component carriers');
 const names=members.map(m=>m.origin).sort(lexical),components=new Map(carrier.components.map(c=>[c.origin,c]));
 if(components.size!==carrier.components.length||components.size!==names.length||names.some(o=>!components.has(o)))throw new InvalidRecursion('Finite components differ from the exact joint source extent');
 let remaining=limits?.maxSteps??1000000;const spend=(amount=1)=>{remaining-=amount;if(remaining<0)throw new UnsupportedRecursion('Complete finite source interpretation exceeds its checking budget');};
 const valueBudget=(value:NativeValue,depth=0):void=>{spend();if(depth>(limits?.maxSyntaxDepth??512))throw new UnsupportedRecursion('Finite source value exceeds its checking depth');for(const field of Object.values(value)){if(typeof field==='bigint'&&(field<0n?-field:field).toString(2).length>(limits?.maxIntegerBits??1000000))throw new UnsupportedRecursion('Finite source value exceeds its exact integer budget');if(typeof field==='string')spend(field.length);if(Array.isArray(field))for(const item of field){if(item&&typeof item==='object'&&'tag' in item)valueBudget(item as NativeValue,depth+1);else spend();}else if(field&&typeof field==='object'&&'tag' in field)valueBudget(field as NativeValue,depth+1);}};
 for(const member of members){const d=stat.declarations.find(d=>d.origin===member.origin),component=components.get(member.origin)!;if(member.category!=='let'||!member.node?.body||!d||termKey(d.type)!==component.type||!Array.isArray(component.values))throw new InvalidRecursion('Finite component descriptor differs from its exact source value signature');for(const v of component.values)valueBudget(v.value);}
 let inputs:FiniteComponentAssignment[]=[{}];for(const name of names){const next:FiniteComponentAssignment[]=[];for(const row of inputs)for(const v of components.get(name)!.values){spend();next.push(Object.fromEntries([...Object.entries(row),[name,v.key]]));}inputs=next;}
 const evaluate=(argument:DemandArgument,values:ReadonlyMap<string,NativeValue>,depth=0):NativeValue=>{
  spend();if(depth>(limits?.maxSyntaxDepth??150))throw new UnsupportedRecursion('Finite source expression exceeds its checking depth');const a=reduceSource(graph,argument,extent),n=a.node,v=literal(graph,stat,n);
  if(v){valueBudget(v);return v;}
  if(n.kind==='reference'||n.kind==='identifier'){
   const symbol=resolved(graph,n),known=symbol&&values.get(symbol.origin);if(known)return known;
   const binding=symbol&&primitiveBinding(graph,symbol.origin),type=expressionType(graph,stat,n);
   if(symbol?.external&&binding&&type){const result=evaluateNativeTerm({tag:'constant',origin:symbol.origin,type:termKey(type),scope:binding.scope},{environment:graph.environment,scope:graph.nodeScopes.get(n)?.id??'unknown',maxSteps:Math.max(1,remaining)});if(result?.status==='established'&&result.value){valueBudget(result.value);return result.value;}}
   throw new UnsupportedRecursion('Finite source reference has no independently admitted exact value interpretation');
  }
  if(n.kind==='if'){const [condition,yes,no]=n.children??[];if(!condition||!yes||!no)throw new InvalidRecursion('Malformed finite source conditional');const test=evaluate({node:condition,bindings:a.bindings},values,depth+1);if(test.tag!=='boolean')throw new InvalidRecursion('Finite source condition is not Boolean');return evaluate({node:test.value?yes:no,bindings:a.bindings},values,depth+1);}
  if(n.kind==='operator-chain'){
   const operators=(n.children??[]).filter(c=>c.kind==='operator'),args=(n.children??[]).filter(c=>c.kind!=='operator');
   const booleanAt=(index:number)=>{const value=evaluate({node:args[index],bindings:a.bindings},values,depth+1);if(value.tag!=='boolean')throw new InvalidRecursion('Logical finite source operand is not Boolean');return value.value;};
   if(operators.length===1&&operators[0].value==='not'&&args.length===1)return {tag:'boolean',value:!booleanAt(0)};
   if(operators.length===1&&args.length===2){const op=operators[0].value;if(['and','or','implies'].includes(op??'')){const left=booleanAt(0),right=booleanAt(1);return {tag:'boolean',value:op==='and'?left&&right:op==='or'?left||right:!left||right};}}
  }
  if(n.kind==='match'){
   const [subject,...arms]=n.children??[];if(!subject)throw new InvalidRecursion('Finite source match has no subject');const value=evaluate({node:subject,bindings:a.bindings},values,depth+1);
   let constructor:string,payload:NativeValue[];
   if(value.tag==='ordering'){constructor=`${standardOrigin('Core','Ordering')}::${value.value}`;payload=[];}
   else if(value.tag==='result'){constructor=`${standardOrigin('Core','Result')}::${value.variant}`;payload=[value.value];}
   else if(value.tag==='option'){constructor=`${standardOrigin('Core','Option')}::${value.value===null?'None':'Some'}`;payload=value.value===null?[]:[value.value];}
   else if(value.tag==='list'){constructor=`${standardOrigin('Collections','List')}::${value.items.length?'Item':'Empty'}`;payload=value.items.length?[value.items[0],{...value,items:value.items.slice(1)}]:[];}
   else throw new UnsupportedRecursion('Finite source match requires an admitted exact constructor observation');
   const selected=arms.filter(arm=>{const reference=arm.children?.find(c=>c.kind==='reference');return reference&&resolved(graph,reference)?.origin===constructor;});
   if(selected.length!==1)throw new InvalidRecursion('Finite source match does not identify one checked constructor arm');const arm=selected[0],parameters=arm.children?.find(c=>c.kind==='pattern-bindings')?.children??[],body=arm.children?.at(-1);
   if(!body||parameters.length!==payload.length)throw new InvalidRecursion('Finite source constructor payload differs from its matched arm');const bound=new Map(values);parameters.forEach((p,i)=>{const symbol=graph.declarations.get(p);if(symbol)bound.set(symbol.origin,payload[i]);});return evaluate({node:body,bindings:a.bindings},bound,depth+1);
  }
  const call=callSource(graph,a,extent);
  if(call){const type=expressionType(graph,stat,n),binding=graph.symbols.get(call.origin),owner=graph.environment.modules.find(m=>m.bindings.some(b=>b.origin===call.origin||Object.keys(b.constructors??{}).some(c=>`${b.origin}::${c}`===call.origin)));
   if(!type||!binding||!binding.external&&!(binding.category==='constructor'&&binding.source.startsWith('interface:'))||!owner)throw new UnsupportedRecursion('Finite source callable has no checked native type and immutable provider');
   const args=call.arguments.map(x=>evaluate(x,values,depth+1));const result=evaluateNativeTerm({tag:'application',origin:call.origin,revision:owner.revision,scope:owner.origin,type:termKey(type),args:args.map(nativeValueTerm)},{environment:graph.environment,scope:graph.nodeScopes.get(n)?.id??'unknown',maxSteps:Math.max(1,remaining)});
   if(result?.status!=='established'||!result.value||result.obligations.some(o=>o.status!=='established'))throw new UnsupportedRecursion(result?.reason??'Finite source operation has no admitted total native meaning');valueBudget(result.value);return result.value;
  }
  throw new UnsupportedRecursion(`Source construct ${n.kind} has no checked general finite interpretation rule`);
 };
 const table=inputs.map(from=>{const values=new Map(names.map(o=>[o,components.get(o)!.values.find(v=>v.key===from[o])!.value]));const to=Object.fromEntries(names.map(origin=>{const member=members.find(m=>m.origin===origin)!,value=evaluate({node:member.node!.body!,bindings:new Map()},values),component=components.get(origin)!,matches=component.values.filter(v=>recursionContentEqual(v.value,value));if(matches.length!==1)throw new InvalidRecursion('The complete source equation is not closed over its exact finite component carrier, or the carrier repeats one mathematical value');return [origin,matches[0].key];}));return {from,to};});
 return {extent:names,components:structuredClone(carrier.components),table};
}
const uniformOrigin=(index:number)=>`pollyaxis.recursion::generic:${index}`;
function uniformSignature(type:Extract<TypeTerm,{tag:'callable'}>,descriptor:SourceRecursionDescriptor):Extract<TypeTerm,{tag:'callable'}> {
 if(!type.generics.length){if(descriptor.uniformGenerics?.length)throw new InvalidRecursion('Uniform recursion schema does not match the member generic binders');return type;}
 if(!descriptor.uniformGenerics)throw new UnsupportedRecursion('This source recursion profile needs a uniform generic theorem for the declared binder family');
 if(type.generics.length!==descriptor.uniformGenerics.length||type.generics.some((g,i)=>kindKey(g.kind)!==kindKey(descriptor.uniformGenerics![i])))throw new InvalidRecursion('Uniform recursion schema differs from the complete generic binder kinds');
 return substitute(type,new Map(type.generics.map((g,i)=>[g.origin,rigid(uniformOrigin(i),g.kind)]))) as Extract<TypeTerm,{tag:'callable'}>;
}
function callableSignature(stat:StaticResult,member:BindingSymbol,descriptor?:SourceRecursionDescriptor):Extract<TypeTerm,{tag:'callable'}> {
 const type=stat.declarations.find(d=>d.origin===member.origin)?.type;if(!type||type.tag!=='callable'||type.effects.length||!member.node?.body)throw new InvalidRecursion('Recursive function has no complete pure callable signature');
 if(descriptor)return uniformSignature(type,descriptor);
 if(type.generics.length)throw new UnsupportedRecursion('This source recursion profile needs a uniform generic theorem for the declared binder family');return type;
}
function uniformCall(graph:BindingGraph,stat:StaticResult,caller:BindingSymbol,callee:BindingSymbol,node:SyntaxNode,descriptor:SourceRecursionDescriptor):void {
 if(!descriptor.uniformGenerics?.length)return;
 const from=stat.declarations.find(d=>d.origin===caller.origin)?.type,to=stat.declarations.find(d=>d.origin===callee.origin)?.type;
 if(from?.tag!=='callable'||to?.tag!=='callable')throw new InvalidRecursion('Uniform recursive call has no complete checked signature');
 uniformSignature(from,descriptor);uniformSignature(to,descriptor);
 const source=graph.nodeScopes.get(node)?.source,record=stat.expressions.find(expression=>expression.source===source&&expression.span.start===node.span.start&&expression.span.end===node.span.end),recorded=record?.value.typeSubstitution;
 const normal=new Map(from.generics.map((g,i)=>[g.origin,rigid(uniformOrigin(i),g.kind)])),actual=graph.callSubstitutions.get(node)??(recorded?new Map(Object.entries(recorded)):undefined);
 for(const [i,generic] of to.generics.entries()){
  const value=actual?.get(generic.origin);
  if(!value||termKey(substitute(value,normal))!==`$${uniformOrigin(i)}`)throw new UnsupportedRecursion('A changed generic recursive call instance requires its own uniform substitution theorem');
 }
}
function listSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent):ListRecursionSystem {
 const carrier=descriptor.carrier;if(carrier.kind!=='inductive-list')throw new InvalidRecursion('Structural recursion descriptor is not an inductive list carrier');
 const standardList=`@${standardOrigin('Collections','List')}<${carrier.elementType}>`,constructors=carrier.constructors??{empty:`${standardOrigin('Collections','List')}::Empty`,item:`${standardOrigin('Collections','List')}::Item`};
 if(carrier.listType!==standardList){
  const empty=graph.symbols.get(constructors.empty),item=graph.symbols.get(constructors.item),owner=empty?.owner;
  if(!owner||item?.owner!==owner||carrier.listType!==`@${owner}`)throw new InvalidRecursion('Nominal list constructor origins do not describe the supplied list type');
  const record=stat.recursiveTypes.find(r=>r.origins.includes(owner)),type=graph.symbols.get(owner);
  if(record?.status!=='formed'||type?.category!=='variant')throw new UnsupportedRecursion('Nominal list carrier has no checked inductive formation');
  const e=stat.declarations.find(d=>d.origin===empty!.origin)?.type,t=stat.declarations.find(d=>d.origin===item!.origin)?.type;
  if(e?.tag!=='callable'||e.parameters.length||t?.tag!=='callable'||t.parameters.length!==2||termKey(t.parameters[0])!==carrier.elementType||termKey(t.parameters[1])!==carrier.listType||(graph.members.get(owner)?.size??0)!==2)throw new InvalidRecursion('Nominal list constructor signature or complete constructor coverage differs');
 }else if(typeof nativeInterfaceAuthority(standardOrigin('List','first'),graph.environment)==='string')throw new UnsupportedRecursion('Standard inductive list interface is not independently admitted');
 const functions:Record<string,ListRecursionSystem['functions'][string]>={};
 for(const member of members){
  const signature=callableSignature(stat,member,descriptor),node=member.node!,types=signature.parameters.map(termKey),listParameter=types.indexOf(carrier.listType);
  if(listParameter<0||types.filter(t=>t===carrier.listType).length!==1)throw new UnsupportedRecursion('Structural profile requires one identified list argument per function');
  const parameters=new Map((node.parameters??[]).map((p,i)=>[graph.declarations.get(p)!.origin,i]));
  const root=reduceSource(graph,{node:node.body!,bindings:new Map()},extent);
  if(root.node.kind!=='match')throw new UnsupportedRecursion('Structural source equation is not a complete inductive constructor match');
  const [subject,...arms]=root.node.children??[];if(!subject)throw new InvalidRecursion('Structural match has no subject');
  const actual=reduceSource(graph,{node:subject,bindings:root.bindings},extent),argument=resolved(graph,actual.node)?.origin;
  if(!argument||parameters.get(argument)!==listParameter)throw new InvalidRecursion('Structural match does not inspect the declared descent argument');
  const branches=new Map<string,ListRecursionExpression>();
  for(const arm of arms){
   if(arm.kind!=='match-arm')throw new InvalidRecursion('Unknown structural source match item');
   const reference=arm.children?.find(n=>n.kind==='reference'),constructor=reference&&resolved(graph,reference)?.origin;
   if(!constructor||![constructors.empty,constructors.item].includes(constructor)||branches.has(constructor))throw new InvalidRecursion('Structural match has duplicate, unknown or default constructor coverage');
   const payload=arm.children?.find(n=>n.kind==='pattern-bindings')?.children??[],bindings=new Map<string,'head'|'tail'>();
   if(constructor===constructors.empty&&payload.length||constructor===constructors.item&&payload.length!==2)throw new InvalidRecursion('Structural constructor payload differs from its declared list');
   payload.forEach((p,i)=>{const symbol=graph.declarations.get(p);if(symbol)bindings.set(symbol.origin,i===0?'head':'tail');});
   const extract=(input:DemandArgument,depth=0):ListRecursionExpression=>{
    if(depth>150)throw new UnsupportedRecursion('Structural source extraction budget exhausted');const value=reduceSource(graph,input,extent),n=value.node,v=literal(graph,stat,n);
    if(v)return {tag:'literal',value:v};
    if(n.kind==='reference'||n.kind==='identifier'){
     const symbol=resolved(graph,n),index=symbol&&parameters.get(symbol.origin),part=symbol&&bindings.get(symbol.origin);
     if(index!==undefined)return {tag:'argument',index};if(part)return {tag:part};throw new UnsupportedRecursion('Structural body depends on an unproved external observation');
    }
    const call=callSource(graph,value,extent);
    if(call?.origin===constructors.empty&&call.arguments.length===0)return {tag:'empty'};
    if(call?.origin===constructors.item&&call.arguments.length===2)return {tag:'item',head:extract(call.arguments[0],depth+1),tail:extract(call.arguments[1],depth+1)};
    if(call&&extent.has(call.origin)){uniformCall(graph,stat,member,members.find(m=>m.origin===call.origin)!,call.node,descriptor);return {tag:'call',origin:call.origin,arguments:call.arguments.map(x=>extract(x,depth+1))};}
    throw new UnsupportedRecursion(`Structural body construct ${n.kind} needs its own totality and descent theorem`);
   };
   const body=arm.children?.at(-1);if(!body)throw new InvalidRecursion('Structural match arm has no body');branches.set(constructor,extract({node:body,bindings:root.bindings}));
  }
  if(branches.size!==2)throw new InvalidRecursion('Structural source match omits an inductive constructor');
  // The kernel's list representation is private. The nominal source carrier remains in the target.
  functions[member.origin]={parameterTypes:types.map(t=>t===carrier.listType?standardList:t),listParameter,elementType:carrier.elementType,resultType:termKey(signature.result)===carrier.listType?standardList:termKey(signature.result),empty:branches.get(constructors.empty)!,nonempty:branches.get(constructors.item)!};
 }
 return {extent:[...extent].sort(lexical),functions};
}

function partialSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent):FlatPartialSystem {
 if(descriptor.carrier.kind!=='flat-functions')throw new InvalidRecursion('Partial source descriptor is not the precise flat function domain');
 const resultTypes:Record<string,string>={},equations:Record<string,FlatPartialSystem['equations'][string]>={};
 for(const m of members){const signature=callableSignature(stat,m,descriptor),node=m.node!,args=(node.parameters??[]).map(p=>graph.declarations.get(p)!.origin),value=reduceSource(graph,{node:node.body!,bindings:new Map()},extent),call=callSource(graph,value,extent);
  resultTypes[m.origin]=termKey(signature.result);
  const returned=literal(graph,stat,value.node,resultTypes[m.origin]);
  if(returned){if(nativeValueType(returned)!==resultTypes[m.origin])throw new InvalidRecursion('Partial constant equation does not inhabit its declared result domain');equations[m.origin]={tag:'value',value:returned};continue;}
  if(!call||!extent.has(call.origin)||call.arguments.length!==args.length)throw new UnsupportedRecursion('Partial identity profile requires a complete same-instance recursive projection');
  const callee=members.find(x=>x.origin===call.origin)!,calleeType=callableSignature(stat,callee,descriptor);uniformCall(graph,stat,m,callee,call.node,descriptor);
  if(!recursionContentEqual(signature.parameters.map(termKey),calleeType.parameters.map(termKey))||termKey(signature.result)!==termKey(calleeType.result))throw new InvalidRecursion('Partial projection changes the complete typed call instance');
  for(const [i,a] of call.arguments.entries()){const actual=reduceSource(graph,a,extent),origin=resolved(graph,actual.node)?.origin;if(origin!==args[i])throw new UnsupportedRecursion('Partial source projection changes an actual argument');}
  equations[m.origin]={tag:'projection',origin:call.origin};
 }
 return {extent:[...extent].sort(lexical),resultTypes,equations};
}
function productiveSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent,primitives:PrimitiveState):StreamRecursionSystem {
 const carrier=descriptor.carrier;if(carrier.kind!=='stream-prefixes')throw new InvalidRecursion('Productive source descriptor has no typed coherent prefix system');
 const primitive=primitives.meanings.get(carrier.constructor);if(!primitive||primitive.meaning!=='stream-cons'||primitives.failures.has(carrier.constructor))throw new UnsupportedRecursion(primitives.failures.get(carrier.constructor)??'Stream constructor has no independently checked observation meaning');
 const streams:Record<string,StreamRecursionSystem['streams'][string]>={};
 for(const m of members){const signature=callableSignature(stat,m,descriptor),node=m.node!,scope=graph.nodeScopes.get(node)?.id??m.scope.id;
  if(!primitive.consumerScopes.includes(scope)&&!primitive.consumerScopes.includes(m.scope.id))throw new UnsupportedRecursion('Stream observation primitive is outside the admitted source scope');
  if(termKey(signature.result)!==carrier.streamType)throw new InvalidRecursion('Productive result descriptor differs from its coherent observation domain');
  const parameters=new Map((node.parameters??[]).map((p,i)=>[graph.declarations.get(p)!.origin,i])),root=reduceSource(graph,{node:node.body!,bindings:new Map()},extent),call=callSource(graph,root,extent);
  if(!call||call.origin!==carrier.constructor||call.arguments.length!==2)throw new UnsupportedRecursion('Productive source body does not supply the admitted head and delayed tail construction');
  const finite=(input:DemandArgument):{tag:'literal';value:NativeValue}|{tag:'argument';index:number}=>{const a=reduceSource(graph,input,extent),v=literal(graph,stat,a.node);if(v)return {tag:'literal',value:v};const origin=resolved(graph,a.node)?.origin,index=origin?parameters.get(origin):undefined;if(index!==undefined)return {tag:'argument',index};throw new UnsupportedRecursion('Productive finite observation needs its own completion theorem');};
  const head=finite(call.arguments[0]),tail=reduceSource(graph,call.arguments[1],extent);
  if(tail.node.kind!=='lambda'||tail.node.parameters?.length||!tail.node.body)throw new InvalidRecursion('Productive tail is not the matched zero-argument delayed observation');
  const tailType=expressionType(graph,stat,tail.node);if(tailType?.tag!=='callable'||termKey(tailType.result)!==carrier.streamType)throw new InvalidRecursion('Productive delayed tail changes its declared observation carrier');
  const next=reduceSource(graph,{node:tail.node.body,bindings:tail.bindings},extent),nextCall=callSource(graph,next,extent);
  if(!nextCall||!extent.has(nextCall.origin))throw new UnsupportedRecursion('Productive delayed tail has no checked smaller-prefix recursive equation');
  uniformCall(graph,stat,m,members.find(member=>member.origin===nextCall.origin)!,nextCall.node,descriptor);
  streams[m.origin]={parameterTypes:signature.parameters.map(termKey),elementType:carrier.elementType,head,tail:{origin:nextCall.origin,arguments:nextCall.arguments.map(finite)}};
 }
 return {extent:[...extent].sort(lexical),streams};
}

function orderingBranches(graph:BindingGraph,value:DemandArgument):{subject:DemandArgument;less:DemandArgument;equal:DemandArgument;greater:DemandArgument}|undefined {
 if(value.node.kind!=='match')return;
 const [subject,...arms]=value.node.children??[],cases=new Map<string,DemandArgument>();if(!subject)throw new InvalidRecursion('A finite ordering case has no subject');
 for(const arm of arms){const reference=arm.children?.find(child=>child.kind==='reference'),constructor=reference&&resolved(graph,reference),payload=arm.children?.find(child=>child.kind==='pattern-bindings')?.children??[],body=arm.children?.at(-1);if(!constructor||constructor.owner!==standardOrigin('Core','Ordering')||payload.length||!body||cases.has(constructor.name))throw new UnsupportedRecursion('Compositional recursion requires exact complete Ordering constructor cases');cases.set(constructor.name,{node:body,bindings:value.bindings});}
 if(cases.size!==3||!['Less','Equal','Greater'].every(name=>cases.has(name)))throw new InvalidRecursion('Ordering recursion case omits a constructor');
 return {subject:{node:subject,bindings:value.bindings},less:cases.get('Less')!,equal:cases.get('Equal')!,greater:cases.get('Greater')!};
}
function functionalExtraction(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent,lawState:ReturnType<typeof checkedFunctionLaws>){
 const callbacks:Record<string,FunctionalCallbackContract>={},usedLaws=new Map<string,SourceRecursionFunctionLaw>();
 const law=(origin:string,scope:string):SourceRecursionFunctionLaw=>{
  const value=lawState.laws.get(origin);if(!value||lawState.failures.has(origin))throw new UnsupportedRecursion(lawState.failures.get(origin)??'A demanded callback has no independent mathematical law');
  if(!value.consumerScopes.includes(scope))throw new UnsupportedRecursion('Callback law is outside its admitted consumer scope');
  if(descriptor.profile!=='partial-continuous'&&value.law!=='total')throw new UnsupportedRecursion('Well-founded and productive observations require callback totality, not only continuity');
  callbacks[origin]={reference:{...value.reference},parameterTypes:[...value.parameterTypes],resultType:value.resultType,demand:value.demand,law:value.law};usedLaws.set(origin,value);return value;
 };
 const extractor=(member:BindingSymbol)=>{
  const signature=callableSignature(stat,member,descriptor),parameters=new Map((member.node?.parameters??[]).map((parameter,index)=>[graph.declarations.get(parameter)!.origin,index]));
  const extract=(input:DemandArgument,depth=0):FunctionalExpression=>{
   if(depth>180)throw new UnsupportedRecursion('Compositional source extraction exhausted its finite syntax budget');
   const value=reduceSource(graph,input,extent),node=value.node,returned=literal(graph,stat,node);
   if(returned)return {tag:'literal',value:returned};
   if(node.kind==='reference'||node.kind==='identifier'){const index=parameters.get(resolved(graph,node)?.origin??'');if(index!==undefined)return {tag:'argument',index};throw new UnsupportedRecursion('Compositional source body has an unbound external value dependency');}
   if(node.kind==='if'){const [condition,yes,no]=node.children??[];if(!condition||!yes||!no)throw new InvalidRecursion('Incomplete source conditional');return {tag:'if',condition:extract({node:condition,bindings:value.bindings},depth+1),yes:extract({node:yes,bindings:value.bindings},depth+1),no:extract({node:no,bindings:value.bindings},depth+1)};}
   const cases=orderingBranches(graph,value);if(cases)return {tag:'ordering',subject:extract(cases.subject,depth+1),less:extract(cases.less,depth+1),equal:extract(cases.equal,depth+1),greater:extract(cases.greater,depth+1)};
   const call=callSource(graph,value,extent);if(call){
    const arguments_=call.arguments.map(argument=>extract(argument,depth+1));
    if(extent.has(call.origin)){uniformCall(graph,stat,member,members.find(callee=>callee.origin===call.origin)!,call.node,descriptor);return {tag:'call',origin:call.origin,arguments:arguments_};}
    const parameter=parameters.get(call.origin);
    if(parameter!==undefined){
     const type=signature.parameters[parameter],admitted=descriptor.callbackArguments?.[member.origin]?.[String(parameter)];
     if(type.tag!=='callable'||type.category!=='fn'||type.effects.length||type.generics.length||!admitted?.length)throw new UnsupportedRecursion('Unknown callback requires its exact independently proved admissible argument domain');
     const parameterTypes=type.parameters.map(termKey),resultType=termKey(type.result);
     for(const origin of admitted){const contract=law(origin,member.scope.id);if(!recursionContentEqual(contract.parameterTypes,parameterTypes)||contract.resultType!==resultType)throw new InvalidRecursion('Admitted callback domain changes the actual callable parameter signature');}
     return {tag:'callback-argument',index:parameter,arguments:arguments_,parameterTypes,resultType,admittedOrigins:[...admitted].sort(lexical)};
    }
    if(lawState.laws.has(call.origin)||lawState.failures.has(call.origin)){const contract=law(call.origin,member.scope.id);return {tag:'callback',reference:{...contract.reference},arguments:arguments_};}
    if(typeof nativeInterfaceAuthority(call.origin,graph.environment)!=='string')return {tag:'primitive',origin:call.origin,arguments:arguments_};
    throw new UnsupportedRecursion('A demanded source operation has no checked totality or continuity law');
   }
   throw new UnsupportedRecursion(`Source construct ${node.kind} has no checked compositional functional rule`);
  };
  return {signature,extract};
 };
 return {extent,callbacks,usedLaws,extractor};
}
function functionalSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent,lawState:ReturnType<typeof checkedFunctionLaws>):{model:FunctionalSystem;laws:SourceRecursionFunctionLaw[]} {
 if(descriptor.carrier.kind!=='ranked-functions'&&descriptor.carrier.kind!=='continuous-functions')throw new InvalidRecursion('Compositional function recursion requires its exact function-domain descriptor');
 const extraction=functionalExtraction(graph,stat,members,descriptor,extent,lawState),functions:Record<string,FunctionalSystem['functions'][string]>={};
 for(const member of members){const {signature,extract}=extraction.extractor(member);functions[member.origin]={parameterTypes:signature.parameters.map(termKey),resultType:termKey(signature.result),body:extract({node:member.node!.body!,bindings:new Map()}),genericKinds:(descriptor.uniformGenerics??[]).map(kindKey),typeArguments:(descriptor.uniformGenerics??[]).map((_,index)=>`$${uniformOrigin(index)}`)};}
 return {model:{extent:[...extraction.extent].sort(lexical),functions,callbacks:extraction.callbacks},laws:[...extraction.usedLaws.values()]};
}
function coalgebraSource(graph:BindingGraph,stat:StaticResult,members:BindingSymbol[],descriptor:SourceRecursionDescriptor,extent:EquationExtent,primitives:PrimitiveState,lawState:ReturnType<typeof checkedFunctionLaws>):{model:CoalgebraSystem;laws:SourceRecursionFunctionLaw[]} {
 const carrier=descriptor.carrier;if(carrier.kind!=='coalgebra-prefixes')throw new InvalidRecursion('Compositional productive recursion requires its exact final stream carrier');
 const primitive=primitives.meanings.get(carrier.constructor);if(!primitive||primitive.meaning!=='stream-cons'||primitives.failures.has(carrier.constructor))throw new UnsupportedRecursion(primitives.failures.get(carrier.constructor)??'The source stream constructor has no independently proved observation law');
 const extraction=functionalExtraction(graph,stat,members,descriptor,extent,lawState),streams:Record<string,CoalgebraSystem['streams'][string]>={};
 for(const member of members){
  if(!primitive.consumerScopes.includes(member.scope.id))throw new UnsupportedRecursion('The stream constructor law is outside its source consumer scope');
  const {signature,extract}=extraction.extractor(member);if(termKey(signature.result)!==carrier.streamType)throw new InvalidRecursion('The productive result changes its exact admitted final carrier');
  const step=(input:DemandArgument,depth=0):CoalgebraStep=>{
   if(depth>180)throw new UnsupportedRecursion('Coalgebra source extraction exhausted its syntax budget');const value=reduceSource(graph,input,extraction.extent),node=value.node;
   if(node.kind==='if'){const [condition,yes,no]=node.children??[];if(!condition||!yes||!no)throw new InvalidRecursion('Incomplete productive conditional');return {tag:'if',condition:extract({node:condition,bindings:value.bindings}),yes:step({node:yes,bindings:value.bindings},depth+1),no:step({node:no,bindings:value.bindings},depth+1)};}
   const cases=orderingBranches(graph,value);if(cases)return {tag:'ordering',subject:extract(cases.subject),less:step(cases.less,depth+1),equal:step(cases.equal,depth+1),greater:step(cases.greater,depth+1)};
   const call=callSource(graph,value,extraction.extent);if(!call||call.origin!==carrier.constructor||call.arguments.length!==2)throw new UnsupportedRecursion('A productive source branch must emit its admitted element and delayed successor');
   const tail=reduceSource(graph,call.arguments[1],extraction.extent);if(tail.node.kind!=='lambda'||tail.node.parameters?.length||!tail.node.body)throw new InvalidRecursion('A coalgebra tail is not the checked zero-argument delayed observation');
   const tailType=expressionType(graph,stat,tail.node);if(tailType?.tag!=='callable'||termKey(tailType.result)!==carrier.streamType)throw new InvalidRecursion('A coalgebra delayed successor changes its final carrier');
   const next=callSource(graph,reduceSource(graph,{node:tail.node.body,bindings:tail.bindings},extraction.extent),extraction.extent);if(!next||!extraction.extent.has(next.origin))throw new UnsupportedRecursion('A productive successor exits the exact complete recursion extent');
   uniformCall(graph,stat,member,members.find(callee=>callee.origin===next.origin)!,next.node,descriptor);
   return {tag:'emit',head:extract(call.arguments[0]),tail:{origin:next.origin,arguments:next.arguments.map(argument=>extract(argument))}};
  };
  streams[member.origin]={parameterTypes:signature.parameters.map(termKey),body:step({node:member.node!.body!,bindings:new Map()}),genericKinds:(descriptor.uniformGenerics??[]).map(kindKey),typeArguments:(descriptor.uniformGenerics??[]).map((_,index)=>`$${uniformOrigin(index)}`)};
 }
 return {model:{extent:[...extraction.extent].sort(lexical),streamType:carrier.streamType,elementType:carrier.elementType,streams,callbacks:extraction.callbacks},laws:[...extraction.usedLaws.values()]};
}

function directDependencies(graph:BindingGraph,symbol:BindingSymbol,universe:ReadonlySet<string>):string[] {
 const found=new Set<string>(),seen=new Set<SyntaxNode>();
 const visit=(node:SyntaxNode)=>{
  if(seen.has(node))return;seen.add(node);
  // The selected source operator is a callable dependency even though the
  // original operator-chain syntax contains no ordinary reference to it.
  if(node.kind==='operator-chain'){
   const application=graph.operatorApplications.get(node);
   if(application){visit(application);return;}
  }
  if(node.kind==='reference'||node.kind==='identifier'){const target=resolved(graph,node);if(target&&universe.has(target.origin))found.add(target.origin);return;}
  // Nested declarations have their own equations; an unused local declaration is not a call.
  if(node.kind==='local'){if(node.body)visit(node.body);return;}
  for(const c of node.children??[])visit(c);
 };
 if(symbol.node?.body)visit(symbol.node.body);return [...found];
}
/** D.8.1 and E.8: checks executed by a recursive source body require their
 * own source-proposition admission. A certificate premise about the recursive
 * equation (even one trusted in the supplied context) does not establish them.
 * Unresolved checks must stay unresolved until the source proof interface
 * produces independent evidence for the exact proposition and its execution.
 */
function sourceConditions(graph:BindingGraph,members:BindingSymbol[],independentCheck?:(node:SyntaxNode)=>'established'|'invalid'|'unresolved'):boolean {
 const seen=new Set<SyntaxNode>();let preconditions=false;
 const booleanLiteral=(n:SyntaxNode):boolean|undefined=>{const value=base(n);return value.kind==='literal'&&value.literalKind==='BOOLEAN'?value.value==='true':undefined;};
 const visit=(n:SyntaxNode)=>{
  if(seen.has(n))return;seen.add(n);
  if(n.kind==='operator-chain'){
   const application=graph.operatorApplications.get(n);
   if(application){visit(application);return;}
  }
  // D.4.4.2: only a proved literal selector can remove the inactive arm.
  // Ordinary logical operands still carry their formation obligations.
  if(n.kind==='if'&&n.children?.length===3){
   const [guard,yes,no]=n.children,selected=booleanLiteral(guard);
   if(selected!==undefined){visit(guard);visit(selected?yes:no);return;}
  }
  if(n.kind==='local'){
   for(const item of n.children??[])if(item.kind==='check')visit(item);
   if(n.body)visit(n.body);
   return;
  }
  if(n.kind==='check'){
   const proposition=n.body??n.children?.find(child=>child.kind!=='reference');
   if(!proposition)throw new UnsupportedRecursion('Active source check has no formed source proposition');
   const constant=booleanLiteral(proposition);
   if(constant===false)throw new InvalidRecursion('An active source check is false; a recursion theorem cannot establish it');
   if(constant!==true){
    const proof=independentCheck?.(n);
    if(proof==='invalid')throw new InvalidRecursion('An active source check is mathematically refuted; a recursion theorem cannot establish it');
    if(proof!=='established')throw new UnsupportedRecursion('Active source check requires its independently established source proposition and proof; an interpretation certificate premise cannot replace that check');
   }
   return;
  }
  if(n.kind==='obligation-clause'&&(n.children??[]).some(child=>booleanLiteral(child)!==true))preconditions=true;
  if(n.kind==='reference'||n.kind==='identifier'){
   const symbol=resolved(graph,n);
   if(symbol?.node&&['fn','predicate','let','operator-declaration'].includes(symbol.category))visit(symbol.node);
  }
  for(const child of n.children??[])visit(child);
 };
 for(const member of members)if(member.node)visit(member.node);
 // Group-level checks are independently assessed source contributions.
 // The selected equation certificate need not prove them and cannot discharge them.
 return preconditions;
}
function argumentObservations(model:CheckedState['model'],profile:RecursionProfile):Record<string,{argument:number;observation:string}[]> {
 const result:Record<string,{argument:number;observation:string}[]>={};
 if(profile==='well-founded-list'){
  const system=model as ListRecursionSystem;
  for(const origin of system.extent){const fn=system.functions[origin];
   result[origin]=[{argument:fn.listParameter,observation:'native-list-spine'}];
  }
 }else if(profile==='productive-stream'){
  const system=model as StreamRecursionSystem;for(const origin of system.extent)result[origin]=[];
 }else for(const origin of model.extent)result[origin]=[];
 return result;
}
function freeze<T>(value:T):T {if(value&&typeof value==='object'&&!Object.isFrozen(value)){for(const v of Object.values(value))freeze(v);Object.freeze(value);}return value;}

/** Inspect every explicit group and every actual pure dependency component, including unused
 * functions. No certificate or check in a group can give that group its own authority.
 */
/** The optional independent source check callback is supplied only by the
 * mathematical source checker's proof stage, after it has checked exact
 * source propositions without using this recursive interpretation. Direct
 * source inspection remains conservative when that proof stage is absent.
 */
export function inspectSourceRecursion(graph:BindingGraph,stat:StaticResult,options:SourceRecursionOptions={},independentCheck?:(node:SyntaxNode)=>'established'|'invalid'|'unresolved'):SourceRecursionReport {
 const report:SourceRecursionReport={schema:'pollyaxis.source-recursion/1',status:'established',groups:[],capabilityGaps:[]},states=new Map<string,CheckedState>();checkedReports.set(report,states);
 const explicit=[...graph.nodeScopes.keys()].filter(n=>n.kind==='recursive'),membersFor=new Map<SyntaxNode,BindingSymbol[]>();
 for(const group of explicit)membersFor.set(group,(group.items??[]).flatMap(n=>{const s=graph.declarations.get(n);return s&&['let','fn','predicate'].includes(s.category)?[s]:[];}));
 const sourceGroup=new Map<BindingSymbol,SourceRecursionGroup>(),bundles=new Map<string,{nodes:SyntaxNode[];head?:Header;error?:Error}>();
 for(const node of explicit){
  try{const head=header(graph,node,options),key=recursionContentKey([head.descriptor,head.family]),bundle=bundles.get(key)??{nodes:[],head};bundle.nodes.push(node);bundles.set(key,bundle);}
  catch(error){bundles.set(`unmatched:${site(graph,node).source}:${node.span.start}`,{nodes:[node],error:error as Error});}
 }
 const primitives=primitiveState(graph,options),functionLawState=checkedFunctionLaws(graph,options);
 for(const bundle of bundles.values()){
  const members=bundle.nodes.flatMap(n=>membersFor.get(n)??[]),sites=bundle.nodes.map(n=>site(graph,n)),memberOrigins=members.map(m=>m.origin).sort(lexical);
  const group:SourceRecursionGroup={id:`recursive:${createHash('sha256').update(recursionContentKey([memberOrigins,sites.map(s=>[s.source,s.scope])])).digest('hex')}`,status:'unresolved',memberOrigins,sites,contractSites:[],capabilityGaps:[],argumentObservations:{}};report.groups.push(group);members.forEach(m=>sourceGroup.set(m,group));
  try{
   if(bundle.error)throw bundle.error;
   const head=bundle.head!;group.family=head.family;group.descriptorOrigin=head.descriptor;group.contractSites=bundle.nodes.flatMap(n=>header(graph,n,options).sites);
   const matches=(options.descriptors??[]).filter(d=>d.reference?.origin===head.descriptor);
   if(!matches.length)throw new UnsupportedRecursion('Selected recursion descriptor has no independently supplied mathematical contents');
   if(matches.some(d=>!recursionContentEqual(d,matches[0])))throw new InvalidRecursion('Conflicting records for the same recursion descriptor origin');
   const descriptor=structuredClone(matches[0]);group.profile=descriptor.profile;
   if(!(descriptor.profile in familyFor)||familyFor[descriptor.profile]!==head.family)throw new InvalidRecursion('Source selector differs from its descriptor interpretation family');
   if(!Array.isArray(descriptor.extent)||new Set(descriptor.extent).size!==descriptor.extent.length||!recursionContentEqual([...descriptor.extent].sort(lexical),memberOrigins))throw new InvalidRecursion('Descriptor does not match the complete explicit joint declaration extent');
   if(bundle.nodes.some(n=>header(graph,n,options).identity!==head.identity))throw new InvalidRecursion('Separately declared source groups do not identify one joint contract');
   if(!sites.every(s=>descriptor.consumerScopes.includes(s.scope)))throw new UnsupportedRecursion('Recursive descriptor is outside its exact admitted source scope');
   const binding=primitiveBinding(graph,head.descriptor);
   if(!binding||binding.revision!==descriptor.reference.revision||binding.scope!==descriptor.reference.scope||binding.signature!==`@${standardOrigin('Recursion',descriptorType[head.family])}`)throw new InvalidRecursion('Recursive descriptor origin, revision, provider or category differs from its source interface');
   if(stat.status==='engine-failure')throw new Error('Recursive source static checking failed');
   if(stat.status==='invalid')throw new InvalidRecursion('Recursive interpretation cannot admit an invalid source programme');
   const target=sourceTarget(graph,stat,members,bundle.nodes,head,descriptor,primitives);group.target=target;group.targetDigest=recursionTargetDigest(target);
   let model:CheckedState['model'],theorem:RecursionResult<unknown>;let selectedLaws:SourceRecursionFunctionLaw[]=[];
   const extent=new EquationExtent(members.map(m=>m.origin));
   switch(descriptor.profile){
    case 'unique-affine':model=affineSource(graph,stat,members,descriptor,extent);theorem=solveAffineRecursion(model,options.limits);break;
    case 'unique-rational':model=rationalSource(graph,stat,members,descriptor,extent);theorem=descriptor.rationalCertificate?.schema==='pollyaxis.rational-cases-uniqueness/1'?verifyRationalRecursionCasesCertificate(model,descriptor.rationalCertificate,options.limits):verifyRationalRecursionCertificate(model,descriptor.rationalCertificate,options.limits);break;
    case 'unique-finite':case 'least-finite':case 'greatest-finite':model=booleanSource(graph,stat,members,descriptor,extent);theorem=verifyFiniteRecursion(model,head.family as 'unique'|'least'|'greatest',options.limits);break;
    case 'unique-finite-product':case 'least-finite-product':case 'greatest-finite-product':model=finiteProductSource(graph,stat,members,descriptor,extent,options.limits);if(descriptor.carrier.kind==='finite-product'&&descriptor.carrier.selection!==undefined)throw new InvalidRecursion('An ordinary finite selector cannot silently consume a nested joint contract');theorem=verifyFiniteProductRecursion(model,head.family as 'unique'|'least'|'greatest',options.limits);break;
    case 'mixed-finite-product':model=finiteProductSource(graph,stat,members,descriptor,extent,options.limits);if(descriptor.carrier.kind!=='finite-product'||!descriptor.carrier.selection)throw new InvalidRecursion('A mixed finite interpretation requires its explicit nested joint selector contract');theorem=verifyNestedFiniteRecursion(model,descriptor.carrier.selection,options.limits);break;
    case 'well-founded-list':model=listSource(graph,stat,members,descriptor,extent);theorem=verifyStructuralRecursion(model,options.limits);break;
    case 'well-founded-ranked':{
     const extracted=functionalSource(graph,stat,members,descriptor,extent,functionLawState);model=extracted.model;selectedLaws=extracted.laws;
     const total=verifyFunctionalSystem(model,'total-body',options.limits);if(total.status!=='established'){theorem=total;break;}
     if(descriptor.carrier.kind!=='ranked-functions')throw new InvalidRecursion('Ranked source recursion has no exact well-founded relation');
     const ranked=verifyRankedRecursion(model,descriptor.carrier.ranking,options.limits);theorem=ranked.status==='established'?{status:'established',value:{functional:total.value,ranking:ranked.value}}:ranked;break;
    }
    case 'partial-identity':model=partialSource(graph,stat,members,descriptor,extent);theorem=verifyPartialRecursion(model,options.limits);break;
    case 'partial-continuous':{const extracted=functionalSource(graph,stat,members,descriptor,extent,functionLawState);model=extracted.model;selectedLaws=extracted.laws;theorem=verifyFunctionalSystem(model,'continuous',options.limits);break;}
    case 'productive-stream':model=productiveSource(graph,stat,members,descriptor,extent,primitives);theorem=verifyProductiveRecursion(model,options.limits);break;
    case 'productive-coalgebra':{const extracted=coalgebraSource(graph,stat,members,descriptor,extent,primitives,functionLawState);model=extracted.model;selectedLaws=extracted.laws;theorem=verifyCoalgebra(model,options.limits);break;}
   }
   const invocationInterpretations=selectedLaws.filter(law=>law.invocation).map(law=>({reference:law.reference,providerDigest:law.providerDigest,invocation:law.invocation}));
   target.equations=recursionJson({constructor:'source-equations',profile:descriptor.profile,model,...(invocationInterpretations.length?{invocationInterpretations}:{})});group.targetDigest=recursionTargetDigest(target);
   group.theorem=recursionJson(theorem);group.status=theorem.status;
   if(theorem.status!=='established'||theorem.value===undefined){group.reason=theorem.reason??'Selected recursion theorem has no established conclusion';if(theorem.status==='unresolved')group.capabilityGaps.push(group.reason);continue;}
   const required:RecursionRequiredPremise[]=(descriptor.requiredPremises??[]).map(p=>({role:p.role,context:p.context,statement:recursionPremiseStatement(target,p.role,sites[0].scope)}));
   if(descriptor.carrier.kind==='ranked-functions'&&descriptor.carrier.ranking.kind==='proved-relation'&&!required.some(p=>p.role==='well-founded-relation-and-call-decrease'))required.push({role:'well-founded-relation-and-call-decrease',context:sites[0].scope,statement:recursionPremiseStatement(target,'well-founded-relation-and-call-decrease',sites[0].scope)});
   const hasSourcePreconditions=sourceConditions(graph,members,independentCheck);
   if(hasSourcePreconditions&&!required.some(p=>p.role==='source-preconditions'))required.push({role:'source-preconditions',context:sites[0].scope,statement:recursionPremiseStatement(target,'source-preconditions',sites[0].scope)});
   const primitivePremises:RecursionPremiseProof[]=[],producerScopes:string[]=[];
   if(descriptor.carrier.kind==='stream-prefixes'||descriptor.carrier.kind==='coalgebra-prefixes'){
    const primitive=primitives.meanings.get(descriptor.carrier.constructor)!;const {proof,context,...content}=primitive,role=`primitive-meaning:${primitive.reference.origin}`,statement=recursionPrimitiveStatement(content);
    required.push({role,context,statement});primitivePremises.push({role,context,statement,nodes:proof.nodes,target:proof.target});producerScopes.push(primitive.reference.scope);
   }
   for(const law of selectedLaws){const {proof,context,...content}=law,role=`callback-law:${law.reference.origin}`,statement=recursionFunctionLawStatement(content);required.push({role,context,statement});primitivePremises.push({role,context,statement,nodes:proof.nodes,target:proof.target});producerScopes.push(law.reference.scope);}
   if(descriptor.carrier.kind==='coalgebra-prefixes'){
    const formation=descriptor.coinductiveFormation,role='coinductive-carrier-and-finality',context=formation?.context??descriptor.reference.scope,statement=recursionStreamFinalityStatement(descriptor.carrier,descriptor.reference.scope,graph.environment,sourceRecursionCarrierFormation(graph,stat,descriptor.carrier));
    required.push({role,context,statement});if(formation)primitivePremises.push({role,context,statement,nodes:formation.proof.nodes,target:formation.proof.target});producerScopes.push(descriptor.reference.scope);
   }
   const provided=(options.certificates??[]).filter(c=>c.target?.extent?.some(o=>memberOrigins.includes(o))||c.target?.descriptor&&typeof c.target.descriptor==='object'&&'reference' in c.target.descriptor&&(c.target.descriptor as {reference?:{origin?:string}}).reference?.origin===descriptor.reference.origin);
   const certificate=provided[0]??recursionCertificate(target,theorem.value,[...(options.premises??[]),...primitivePremises]);group.certificate=certificate;
   for(const candidate of provided.length?provided:[certificate]){
    const checked=verifyRecursionCertificate(target,theorem.value,candidate,{theorem:recursionTheoremReference(descriptor.profile),requiredPremises:required,contexts:options.contexts??{},consumerScopes:[...descriptor.consumerScopes,...producerScopes]});group.verification=checked;
    if(checked.status!=='established'){group.status=checked.status;group.reason=checked.reason;break;}
    if(checked.usedAssumptions.length){group.status='unresolved';group.reason='Conditional recursion theorem assumptions require their exact actual discharge before observations';break;}
   }
   if(group.status!=='established'){if(group.status==='unresolved'&&group.reason)group.capabilityGaps.push(group.reason);continue;}
   // A premise about the group cannot make a false invocation clause true.
   // Keep uncertain activation unresolved and withhold observation authority.
   if(extent.blockedInvocation)throw new UnsupportedRecursion('The source-preconditions premise cannot discharge a false invocation condition');
   group.argumentObservations=argumentObservations(model,descriptor.profile);
   const scopes=new Set(sites.map(s=>s.scope));
   const parameters=new Map(members.map(member=>{const type=stat.declarations.find(d=>d.origin===member.origin)!.type;return [member.origin,(member.node?.parameters??[]).map((parameter,index):Term=>{const symbol=graph.declarations.get(parameter)!;return {tag:'variable',origin:symbol.origin,type:type.tag==='callable'?termKey(type.parameters[index]):'unresolved',scope:symbol.scope.id};})] as const;}));
   const descriptorKinds=new Map<string,Kind>();
   const collectDescriptor=(type:TypeTerm)=>{if(type.tag==='atom')descriptorKinds.set(type.origin,structuredClone(type.kind));else if(type.tag==='apply'){collectDescriptor(type.head);type.arguments.forEach(collectDescriptor);}else if(type.tag==='callable'){type.parameters.forEach(collectDescriptor);collectDescriptor(type.result);}};
   for(const module of graph.environment.modules)for(const binding of [...module.bindings,...module.opaqueTypes??[]]){if(binding.kind&&['type','axis','structure'].includes(binding.category))descriptorKinds.set(binding.origin,structuredClone(binding.kind));if(binding.type)collectDescriptor(binding.type);}
   stat.declarations.forEach(declaration=>collectDescriptor(declaration.type));
   const callbackDeclarations=new Map(selectedLaws.map(law=>[law.reference.origin,{type:law.signature,scope:graph.symbols.get(law.reference.origin)!.scope.id}]));
   const state:CheckedState={group:freeze(structuredClone(group)),descriptor:freeze(descriptor),model:freeze(structuredClone(model)),result:freeze(structuredClone(theorem)),types:new Map(members.map(m=>[m.origin,structuredClone(stat.declarations.find(d=>d.origin===m.origin)!.type)])),parameters,descriptorKinds,functionLaws:freeze(structuredClone(selectedLaws)),callbackDeclarations,scopes,limits:options.limits&&{...options.limits}};
   for(const origin of memberOrigins)states.set(origin,state);
  }catch(error){group.status=error instanceof InvalidRecursion?'invalid':error instanceof UnsupportedRecursion?'unresolved':'engine-failure';group.reason=(error as Error).message;if(group.status==='unresolved')group.capabilityGaps.push(group.reason);}
 }
 const pure=[...graph.symbols.values()].filter(s=>s.node?.body&&['let','fn','predicate','operator-declaration'].includes(s.category)),universe=new Set(pure.map(s=>s.origin)),byOrigin=new Map(pure.map(s=>[s.origin,s])),edges=new Map(pure.map(s=>[s.origin,directDependencies(graph,s,universe)]));
 for(const component of stronglyConnected(universe,origin=>edges.get(origin)??[])){
  if(component.length===1&&!(edges.get(component[0])??[]).includes(component[0]))continue;
  const groups=component.map(o=>sourceGroup.get(byOrigin.get(o)!)),matched=groups[0];
  if(matched&&groups.every(g=>g===matched))continue;
  const reason=groups.every(Boolean)?'A cycle across separate recursive groups requires one exact joint contract extent':'A pure dependency cycle has no admitted explicit recursive interpretation';
  for(const group of groups)if(group){group.status='invalid';group.reason=reason;group.memberOrigins.forEach(o=>states.delete(o));}
  if(groups.some(g=>!g))report.groups.push({id:`unwrapped:${component.sort(lexical).join('|')}`,status:'invalid',memberOrigins:[...component].sort(lexical),sites:component.map(o=>site(graph,byOrigin.get(o)!.node!)),contractSites:[],reason,capabilityGaps:[],argumentObservations:{}});
 }
 const priority:SourceRecursionGroup['status'][]=['engine-failure','invalid','refuted','ambiguous','unresolved','established'];report.status=priority.find(s=>report.groups.some(g=>g.status===s))??'established';report.capabilityGaps=unique(report.groups.flatMap(g=>g.capabilityGaps));
 if(stat.status==='checked'&&[...states.values()].some(state=>state.descriptor.profile==='productive-coalgebra')){
  const uses=stat.obligations.filter(obligation=>obligation.role==='productive-carrier-formation');
  if(uses.length)formationContexts.set(report,{graph,stat,uses:new Set(uses),sources:recursionContentKey(stat.sources),dependencies:recursionContentKey(stat.dependencies),
   locks:recursionContentKey(graph.environment.lock??{}),syntax:formationSyntax(graph),status:report.status});
 }
 return report;
}

/** G.3 reuses the finality premise of a checked D.8.7 coalgebra. A
 * productive prefix theorem without this exact premise is insufficient.
 * Resolve the protected use in its actual lexical ancestry, never by a
 * string prefix or by the scope of a different declaration in the group. */
export function sourceRecursionCarrierFinality(report:SourceRecursionReport,graph:BindingGraph,stat:StaticResult,obligation:StaticObligation){
 const checked=formationContexts.get(report),states=checkedReports.get(report);
 if(!checked||!states||checked.graph!==graph||checked.stat!==stat||stat.status!=='checked'||!checked.uses.has(obligation)||!stat.obligations.includes(obligation))return;
 try{
  const use=checkedProductiveUse(graph,obligation);
  if(checked.status!==report.status||report.schema!=='pollyaxis.source-recursion/1'||checked.syntax!==formationSyntax(graph)||checked.locks!==recursionContentKey(graph.environment.lock??{}))return;
  if(!use||checked.sources!==recursionContentKey(stat.sources)||checked.dependencies!==recursionContentKey(stat.dependencies))return;
  if(checked.sources!==recursionContentKey(graph.sources.map(s=>({source:s.source,sha256:s.sourceSha256,profile:s.profile}))))return;
  if(checked.dependencies!==recursionContentKey(graph.environment.modules.map(m=>({name:m.name,origin:m.origin,revision:m.revision,sha256:interfaceDigest(m)}))))return;
  for(const {group,descriptor} of new Set(states.values())){
   const {carrier}=descriptor,{certificate,verification,targetDigest}=group;
   if(descriptor.profile!=='productive-coalgebra'||carrier.kind!=='coalgebra-prefixes'||carrier.streamType!==termKey(use.descriptor))continue;
   if(!use.scopes.some(scope=>descriptor.consumerScopes.includes(scope)))continue;
   if(!report.groups.some(g=>recursionContentEqual(g,group))||group.status!=='established'||!targetDigest||!certificate||verification?.status!=='established'||verification.usedAssumptions.length)continue;
   if(targetDigest!==verification.targetDigest||targetDigest!==certificate.targetDigest||!primitiveBinding(graph,carrier.constructor)||!primitiveBinding(graph,descriptor.reference.origin))continue;
   const role='coinductive-carrier-and-finality';
   const statement=recursionStreamFinalityStatement(carrier,descriptor.reference.scope,graph.environment,sourceRecursionCarrierFormation(graph,stat,carrier));
   if(!certificate.premises.some(p=>p.role===role&&recursionContentEqual(p.statement,statement)))continue;
   if(!verification.premises.some(p=>p.role===role&&p.result.status==='established'&&!p.result.usedAssumptions.length))continue;
   return {statement,targetDigest,sourceDigest:use.sourceDigest,scope:use.scopes[0],usedTrust:[...verification.usedTrust]};
  }
 }catch{
  // A malformed or changed public input cannot stand in for the checked use.
  return;
 }
}

/** Only the live independently verified report has an observation authority. A JSON copy,
 * fabricated status, replaced public target or provider flag cannot manufacture one.
 */
export function sourceRecursionDemand(report:SourceRecursionReport,origin:string,observation:string,actualArguments?:readonly (Term|undefined)[]):SourceRecursionDemand|undefined {
 const state=checkedReports.get(report)?.get(origin);if(!state||!report.groups.some(g=>recursionContentEqual(g,state.group)))return;
 const {descriptor,group}=state;
 let represented=false;
 if(descriptor.carrier.kind==='inductive-list'){
  const constructors=descriptor.carrier.constructors??{empty:`${standardOrigin('Collections','List')}::Empty`,item:`${standardOrigin('Collections','List')}::Item`};
  represented=observation==='constructor-tag';
  if(observation.startsWith('payload:'))try{const payload=JSON.parse(observation.slice(8));represented=payload.constructor===constructors.item&&[0,1].includes(payload.index)&&typeof payload.observation==='string';}catch{/* malformed selector has no observation rule */}
 }
 const callableCoordinate=observation==='callable'&&state.types.get(origin)?.tag==='callable'&&['unique-finite','least-finite','greatest-finite','unique-finite-product','least-finite-product','greatest-finite-product','mixed-finite-product'].includes(descriptor.profile);
 // The admitted closed affine tuple has no resource-bearing cells. A
 // lexical capture retains that exact dependency without invoking the alias.
 const capturedAffine=observation==='capture-validity'&&descriptor.profile==='unique-affine';
 const supported=capturedAffine||represented||callableCoordinate||['value','complete','boolean','Boolean','proposition','native-list-spine','descriptor'].includes(observation)||observation.startsWith('prefix:');if(!supported)return;
 const actual=actualArguments??state.parameters.get(origin)??[];
 const hasCallbackDomain=Object.keys(descriptor.callbackArguments?.[origin]??{}).length>0;
 const requirement:Formula=hasCallbackDomain?{tag:'predicate',origin:'pollyaxis.recursion::callbackDomain',revision:group.targetDigest!,scope:group.sites[0].scope,args:[{tag:'constant',origin,type:'pollyaxis.recursion::Declaration',scope:group.sites[0].scope},...actual.map((term,index)=>term??state.parameters.get(origin)![index])]}:truth;
 return {relation:{revision:group.targetDigest!,scope:group.sites[0].scope},requirement,arguments:structuredClone(group.argumentObservations[origin]??[]),completion:['partial-identity','partial-continuous'].includes(descriptor.profile)?'partial':['productive-stream','productive-coalgebra'].includes(descriptor.profile)?'finite-observations':'total-finite',carrier:structuredClone(descriptor.carrier)};
}
/** The private source callable bridge may use this only after authenticating a
 * retained imported-declaration wrapper. Source closure environments never enter
 * this immutable declaration table. */
export function sourceRecursionImportedCallable(report:SourceRecursionReport,member:string,declaration:{origin:string;scope:string},type:string):Extract<NativeValue,{tag:'callable'}>|undefined {
 const state=checkedReports.get(report)?.get(member);if(!state||!report.groups.some(group=>recursionContentEqual(group,state.group)))return;
 const bound=state.callbackDeclarations.get(declaration.origin),law=state.functionLaws.find(law=>law.reference.origin===declaration.origin);
 if(!bound||!law||bound.scope!==declaration.scope||bound.type!==type)return;
 return {tag:'callable',reference:{...law.reference},parameterTypes:[...law.parameterTypes],resultType:law.resultType};
}
function callbackResolver(state:CheckedState,consumer:SourceRecursionNativeConsumer|undefined,record?:(result:NativeEvaluation)=>void):FunctionalCallbackResolver {
 const admitted=(contract:FunctionalCallbackContract)=>state.functionLaws.find(law=>recursionContentEqual({reference:law.reference,parameterTypes:law.parameterTypes,resultType:law.resultType,demand:law.demand,law:law.law},contract));
 return {admit:contract=>({status:'established',value:!!admitted(contract)}),invoke:(contract,args)=>{
  const law=admitted(contract),module=consumer?.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===contract.reference.origin)),locked=module&&consumer?.environment.lock?.[module.name];
  if(!law||!consumer||!module||!locked||locked.origin!==module.origin||locked.revision!==module.revision||locked.sha256!==interfaceDigest(module)||locked.sha256!==law.providerDigest)return {status:'unresolved',category:'unsupported',reason:'The callback observation lacks its independently registered exact immutable native interface'};
  const declaration=module.bindings.find(binding=>binding.origin===contract.reference.origin)!;
  const retained=[...declaration.contracts??[],...declaration.type?.tag==='callable'?declaration.type.contracts:[]];
  if(retained.length||law.invocation){
   if(!law.invocation)return {status:'unresolved',category:'unsupported',reason:'The demanded callback has retained source invocation conditions without an independently interpreted executable condition interface'};
   const invalid=retainedInvocationError(law.invocation,retained,contract.parameterTypes);if(invalid)return {status:'unresolved',category:'unsupported',reason:invalid};
   const discharged=dischargeRetainedInvocation(law.invocation,args,consumer);record?.(discharged);discharged.conditionMechanisms.forEach(mechanism=>consumer.recordInvocationCondition?.(contract.reference,args,mechanism));
   if(discharged.status!=='established')return {status:discharged.category==='invalidity'?'invalid':discharged.status,category:discharged.category??'unsupported',reason:discharged.reason};
  }
  const result=evaluateNativeCallback({tag:'callable',reference:contract.reference,parameterTypes:contract.parameterTypes,resultType:contract.resultType},args,consumer);record?.(result);
  return result.status==='established'&&result.value?{status:'established',value:result.value}:{status:result.status==='refuted'?'refuted':result.status==='engine-failure'?'engine-failure':'unresolved',category:result.status==='refuted'?'refutation':result.status==='engine-failure'?'engine-failure':'unsupported',reason:result.reason??'The independently admitted callback observation is unavailable'};
 }};
}
/** The condition denotes the complete lazy call's callback admissibility,
 * including recursive dependencies. A finite established derivation or exact
 * repeated-call cycle settles it; resource exhaustion and unavailable data do
 * not. It is never replaced by a bounded source-unfolding approximation. */
export function sourceRecursionCondition(report:SourceRecursionReport,formula:Formula,consumer?:SourceRecursionNativeConsumer):Formula|undefined {
 if(formula.tag!=='predicate'||formula.origin!=='pollyaxis.recursion::callbackDomain'||!formula.args.length)return;
 const [member,...arguments_]=formula.args;if(member.tag!=='constant')return;
 const state=checkedReports.get(report)?.get(member.origin);if(!state||!report.groups.some(group=>recursionContentEqual(group,state.group))||formula.revision!==state.group.targetDigest||formula.scope!==state.group.sites[0].scope||member.type!=='pollyaxis.recursion::Declaration')return;
 if(!['well-founded-ranked','partial-continuous'].includes(state.descriptor.profile))return;
 const signature=state.types.get(member.origin);if(signature?.tag!=='callable'||signature.generics.length||arguments_.length!==signature.parameters.length||arguments_.some((term,index)=>term.type!==termKey(signature.parameters[index])))return;
 const actuals:StructuralObservationArgument[]=arguments_.map(term=>{
  let cached:RecursionResult<NativeValue>|undefined;
  return {tag:'value-observation',type:term.type,read:()=>{
   if(cached)return cached;
   if(term.tag==='constant'){
    const direct=state.functionLaws.find(law=>law.reference.origin===term.origin&&law.reference.scope===term.scope&&law.signature===term.type),value=direct?{tag:'callable' as const,reference:direct.reference,parameterTypes:direct.parameterTypes,resultType:direct.resultType}:sourceRecursionImportedCallable(report,member.origin,{origin:term.origin,scope:term.scope},term.type),registered=value&&consumer?.callbacks?.[value.reference.origin];
    if(value&&registered&&recursionContentEqual(registered.reference,value.reference)&&recursionContentEqual(registered.parameterTypes,value.parameterTypes)&&registered.resultType===value.resultType)return cached={status:'established',value};
   }
   const result=evaluateNativeTerm(term,consumer??{environment:standardInterfaces(),scope:state.group.sites[0].scope});
   return cached=result?.status==='established'&&result.value?{status:'established',value:result.value}:result?.status==='refuted'?{status:'refuted',category:'refutation',reason:result.reason}:result?.status==='engine-failure'?{status:'engine-failure',category:'engine-failure',reason:result.reason}:{status:'unresolved',category:'unsupported',reason:result?.reason??'The callback-domain derivation needs an unavailable actual argument observation'};
  }};
 });
 const result=evaluateFunctional(state.model as FunctionalSystem,member.origin,actuals,state.limits,callbackResolver(state,consumer));
 if(result.status==='established'||result.category==='noncompletion')return truth;
 // A rejected exact callback reference is a refuted domain condition. Unknown
 // observations and provider mechanism failures retain the original condition.
 if(result.status==='invalid'||result.status==='refuted')return falsity;
}
/** Resolve a callable value's identity without executing its body or selecting
 * a different observation. The private checked state remains the authority. */
export function sourceRecursionEntryOrigin(graph:BindingGraph,report:SourceRecursionReport,origin:string):string|undefined {
 const states=checkedReports.get(report);if(!states)return;
 const extent=new Set([...states].filter(([,state])=>report.groups.some(group=>recursionContentEqual(group,state.group))).map(([member])=>member));
 if(extent.has(origin))return origin;
 const symbol=graph.symbols.get(origin);if(symbol?.category!=='let'||!symbol.node?.body)return;
 try {
  const value=reduceSource(graph,{node:symbol.node.body,bindings:new Map()},extent),target=graph.declarations.get(value.node)??(['reference','identifier'].includes(value.node.kind)?resolved(graph,value.node):undefined);
  return target&&extent.has(target.origin)?target.origin:undefined;
 }catch{return;}
}
function instantiateUniformObservation(state:CheckedState,request:SourceRecursionObservationRequest):{model:CheckedState['model'];carrier:SourceRecursionCarrier;type:TypeTerm|undefined} {
 const type=state.types.get(request.origin);if(type?.tag!=='callable'||!type.generics.length)return {model:state.model,carrier:state.descriptor.carrier,type};
 if(!state.descriptor.uniformGenerics)throw new UnsupportedRecursion('Generic observation has no independently checked uniform schema');
 const closed=(term:TypeTerm):boolean=>{
  if(!term||typeof term!=='object'||!term.kind)return false;
  if(term.tag==='atom'){const known=state.descriptorKinds.get(term.origin);return !!known&&kindKey(known)===kindKey(term.kind);}
  if(term.tag==='proposition')return kindKey(term.kind)==='Type';
  if(term.tag==='apply'){if(!closed(term.head)||!Array.isArray(term.arguments)||!term.arguments.length)return false;let kind=term.head.kind;for(const argument of term.arguments){if(!closed(argument)||kind.tag!=='arrow'||kindKey(kind.from)!==kindKey(argument.kind))return false;kind=kind.to;}return kindKey(kind)===kindKey(term.kind);}
  return term.tag==='callable'&&!term.generics.length&&kindKey(term.kind)==='Type'&&term.parameters.every(parameter=>closed(parameter)&&kindKey(parameter.kind)==='Type')&&closed(term.result)&&kindKey(term.result.kind)==='Type';
 };
 const supplied=request.typeArguments??new Map<string,TypeTerm>(),canonical=new Map<string,TypeTerm>();
 for(const [index,generic] of type.generics.entries()){
  const actual=supplied.get(generic.origin);if(!actual||!closed(actual))throw new UnsupportedRecursion('Uniform observation needs the actual complete generic instantiation');
  if(kindKey(actual.kind)!==kindKey(generic.kind))throw new InvalidRecursion('Uniform observation changes a declared generic kind');canonical.set(uniformOrigin(index),actual);
 }
 const templates=new Map<string,TypeTerm>();
 const collect=(term:TypeTerm)=>{templates.set(termKey(term),term);if(term.tag==='apply'){collect(term.head);term.arguments.forEach(collect);}if(term.tag==='callable'){term.parameters.forEach(collect);collect(term.result);}};
 for(const signature of state.types.values())if(signature.tag==='callable')collect(uniformSignature(signature,state.descriptor));
 const descriptor=(value:string):string=>{const template=templates.get(value);if(template)return termKey(substitute(template,canonical));if(value.includes('$pollyaxis.recursion::generic:'))throw new UnsupportedRecursion('A generic model descriptor has no source substitution derivation');return value;};
 let model:CheckedState['model'];const profile=state.descriptor.profile;
 if(profile==='well-founded-list'){
  const original=state.model as ListRecursionSystem;model={...original,functions:Object.fromEntries(Object.entries(original.functions).map(([origin,fn])=>[origin,{...fn,parameterTypes:fn.parameterTypes.map(descriptor),elementType:descriptor(fn.elementType),resultType:descriptor(fn.resultType)}]))};
 }else if(profile==='partial-identity'){
  const original=state.model as FlatPartialSystem;model={...original,resultTypes:Object.fromEntries(Object.entries(original.resultTypes).map(([origin,value])=>[origin,descriptor(value)]))};
 }else if(profile==='productive-stream'){
  const original=state.model as StreamRecursionSystem;model={...original,streams:Object.fromEntries(Object.entries(original.streams).map(([origin,stream])=>[origin,{...stream,parameterTypes:stream.parameterTypes.map(descriptor),elementType:descriptor(stream.elementType)}]))};
 }else if(profile==='well-founded-ranked'||profile==='partial-continuous'){
  const original=state.model as FunctionalSystem;model={...original,functions:Object.fromEntries(Object.entries(original.functions).map(([origin,fn])=>[origin,{...fn,parameterTypes:fn.parameterTypes.map(descriptor),resultType:descriptor(fn.resultType),typeArguments:[...canonical.values()].map(termKey)}]))};
 }else if(profile==='productive-coalgebra'){
  const original=state.model as CoalgebraSystem;model={...original,streamType:descriptor(original.streamType),elementType:descriptor(original.elementType),streams:Object.fromEntries(Object.entries(original.streams).map(([origin,stream])=>[origin,{...stream,parameterTypes:stream.parameterTypes.map(descriptor),typeArguments:[...canonical.values()].map(termKey)}]))};
 }else throw new UnsupportedRecursion('Selected profile has no uniform observation substitution proof');
 const original=state.descriptor.carrier,carrier:SourceRecursionCarrier=original.kind==='inductive-list'?{...original,listType:descriptor(original.listType),elementType:descriptor(original.elementType)}:original.kind==='stream-prefixes'||original.kind==='coalgebra-prefixes'?{...original,streamType:descriptor(original.streamType),elementType:descriptor(original.elementType)}:original;
 return {model,carrier,type:substitute(type,supplied)};
}
export function observeSourceRecursion(report:SourceRecursionReport,request:SourceRecursionObservationRequest):SourceRecursionObservation {
 const fail=(status:NativeEvaluation['status'],reason:string,category:NativeEvaluation['category']='unsupported'):SourceRecursionObservation=>({status,reason,category,obligations:[],usedInterfaces:[]});
 const state=checkedReports.get(report)?.get(request.origin);if(!state||!report.groups.some(g=>recursionContentEqual(g,state.group)))return fail('unresolved','The requested recursive observation has no unchanged independently verified source interpretation');
 const {descriptor,group}=state,targetDigest=group.targetDigest!,callbackResults:NativeEvaluation[]=[];
 const decorate=(r:SourceRecursionObservation)=>({...r,targetDigest,conditionMechanisms:callbackResults.flatMap(result=>(result as RetainedInvocationEvaluation).conditionMechanisms??[]),obligations:[...r.obligations,...callbackResults.flatMap(result=>result.obligations)],usedInterfaces:[...r.usedInterfaces,...callbackResults.flatMap(result=>result.usedInterfaces),{origin:`pollyaxis.recursion::${descriptor.profile}`,revision:'1',scope:group.sites[0].scope}]});
 const argumentType=(a:SourceRecursionArgument):string=>a.tag==='unavailable'||a.tag==='value-observation'||a.tag==='inductive-list'?a.type:a.tag==='list-spine'||a.tag==='list-observation'?a.type??`@${standardOrigin('Collections','List')}<${a.elementType}>`:nativeValueType(a);
 let instance:{model:CheckedState['model'];carrier:SourceRecursionCarrier;type:TypeTerm|undefined};
 try{instance=instantiateUniformObservation(state,request);}catch(error){return decorate(fail(error instanceof InvalidRecursion?'refuted':'unresolved',(error as Error).message,error instanceof InvalidRecursion?'invalidity':'unsupported'));}
 // Value profiles observe a joint coordinate even when that value is callable.
 // Function-space profiles instead observe the function at its actual arguments.
 const functionObservation=['well-founded-list','well-founded-ranked','partial-identity','partial-continuous','productive-stream','productive-coalgebra'].includes(descriptor.profile);
 const parameters=functionObservation&&instance.type?.tag==='callable'?instance.type.parameters.map(termKey):[];
 if(typeof request.observation==='string'&&!['value','complete'].includes(request.observation)||typeof request.observation!=='string'&&(!request.observation||request.observation.kind!=='prefix'||!['productive-stream','productive-coalgebra'].includes(descriptor.profile)))return decorate(fail('unresolved','Requested observation has no rule in the selected recursive interpretation'));
 if(request.arguments.length!==parameters.length||request.arguments.some((a,i)=>argumentType(a)!==parameters[i]))return decorate(fail('refuted','Recursive observation arguments differ from their exact checked source descriptors','invalidity'));
 if(request.scope&&!descriptor.consumerScopes.includes(request.scope)&&!state.scopes.has(request.scope))return decorate(fail('unresolved','Recursive observation is outside the descriptor consumer scope'));
 const good=(value:NativeValue,completion:SourceRecursionObservation['completion']='returned'):SourceRecursionObservation=>decorate({status:'established',value,completion,obligations:[],usedInterfaces:[]});
 const fromKernel=(result:RecursionResult<NativeValue>):SourceRecursionObservation=>result.status==='established'&&result.value?good(result.value):decorate(fail(result.status==='invalid'||result.status==='refuted'||result.status==='ambiguous'?'refuted':result.status==='engine-failure'?'engine-failure':'unresolved',result.reason??'Recursive observation is unavailable',result.category==='invalidity'?'invalidity':result.category==='refutation'?'refutation':result.category==='engine-failure'?'engine-failure':'unsupported'));
 try {
  const callbacks=callbackResolver(state,request.callbackConsumer,result=>callbackResults.push(result));
  if(descriptor.profile==='unique-affine')return good(structuredClone((state.result.value as AffineSolution).solution[request.origin]));
  if(descriptor.profile==='unique-rational')return good(structuredClone((state.result.value as RationalRecursionSolution).solution[request.origin]));
  if(['unique-finite','least-finite','greatest-finite','unique-finite-product','least-finite-product','greatest-finite-product'].includes(descriptor.profile))return good(structuredClone((state.result.value as FiniteRecursionSolution).values[request.origin]));
  if(descriptor.profile==='mixed-finite-product')return good(structuredClone((state.result.value as NestedFiniteRecursionSolution).values[request.origin]));
  if(descriptor.profile==='partial-identity'){
   const denotation=(state.result.value as FlatPartialConclusion).denotations[request.origin];if(!denotation)return decorate(fail('unresolved','Partial denotation has no member observation'));
   if(denotation.tag==='returned')return good(structuredClone(denotation.value));
   return decorate({...fail('unresolved','The checked least partial interpretation is bottom; no returned value is established'),completion:'partial-bottom'});
  }
  if(descriptor.profile==='well-founded-ranked'||descriptor.profile==='partial-continuous'){
   if(request.arguments.some(argument=>argument.tag==='inductive-list'))return decorate(fail('unresolved','This function-space observation requires its exact native argument representations'));
   const result=evaluateFunctional(instance.model as FunctionalSystem,request.origin,request.arguments as StructuralObservationArgument[],state.limits,callbacks);
   if(descriptor.profile==='partial-continuous'&&result.category==='noncompletion')return decorate({...fail('unresolved',result.reason??'The least partial interpretation has no returned value at this exact call instance'),completion:'partial-bottom'});
   return fromKernel(result);
  }
  if(descriptor.profile==='well-founded-list'){
   const carrier=instance.carrier;if(carrier.kind!=='inductive-list')return decorate(fail('engine-failure','Structural interpretation lost its typed carrier','engine-failure'));
   const normalised:StructuralObservationArgument[]=request.arguments.map(a=>a.tag==='list-spine'?{tag:'list-spine',length:a.length,elementType:a.elementType}:a.tag==='list-observation'?{tag:'list-observation',length:a.length,elementType:a.elementType,read:a.read}:a.tag==='inductive-list'?{tag:'list',elementType:a.elementType,items:a.items}:a.tag==='unavailable'&&a.type===carrier.listType?{tag:'unavailable',type:`@${standardOrigin('Collections','List')}<${carrier.elementType}>`}:a);
   const nominal=!!carrier.constructors&&instance.type?.tag==='callable'&&termKey(instance.type.result)===carrier.listType,result=observeStructuralResult(instance.model as ListRecursionSystem,request.origin,normalised,nominal,state.limits);
   if(result.status==='established'&&result.value?.tag==='list-observation'&&nominal)return decorate({...fail('unresolved','The exact nominal result requires its checked source constructor realization'),nominalList:{type:carrier.listType,constructors:{...carrier.constructors!},length:result.value.length,elementType:result.value.elementType,read:result.value.read}});
   return fromKernel(result as RecursionResult<NativeValue>);
  }
  if(descriptor.profile==='productive-stream'){
   if(typeof request.observation==='string')return decorate(fail('unresolved','A productive object is observed through its requested finite prefix, not complete emission of the infinite object'));
   if(request.arguments.some(a=>a.tag==='inductive-list'))return decorate(fail('unresolved','Nominal inductive productive argument needs its exact value observation interface'));
   const observed=observeProductiveObservations(instance.model as StreamRecursionSystem,request.origin,request.arguments as StructuralObservationArgument[],request.observation.length,state.limits);
   if(observed.status!=='established'||!observed.value)return decorate(fail(observed.status==='engine-failure'?'engine-failure':observed.status==='invalid'||observed.status==='refuted'?'refuted':'unresolved',observed.reason??'Finite productive observation is unavailable'));
   return good({tag:'list',elementType:observed.value.elementType,items:observed.value.values},'finite-prefix');
  }
  if(descriptor.profile==='productive-coalgebra'){
   if(typeof request.observation==='string')return decorate(fail('unresolved','The final stream is observed by a requested finite prefix'));
   if(request.arguments.some(argument=>argument.tag==='inductive-list'))return decorate(fail('unresolved','Productive nominal argument requires its exact native observation representation'));
   const result=observeCoalgebra(instance.model as CoalgebraSystem,request.origin,request.arguments as StructuralObservationArgument[],request.observation.length,state.limits,callbacks);
   return result.status==='established'&&result.value?good({tag:'list',elementType:result.value.elementType,items:result.value.values},'finite-prefix'):decorate(fail(result.status==='invalid'||result.status==='refuted'?'refuted':result.status==='engine-failure'?'engine-failure':'unresolved',result.reason??'The requested finite coalgebra observation is unavailable'));
  }
  return decorate(fail('unresolved','Selected recursion profile has no observation procedure'));
 }catch(error){return decorate(fail('engine-failure',(error as Error).message,'engine-failure'));}
}

/** An approximation of an entry is available only when its pure result reduces
 * to an exact member of an authenticated source interpretation. This is a source
 * identity check; an arbitrary equal-looking numerical answer is insufficient.
 */
export function sourceRecursionApproximationTarget(graph:BindingGraph,report:SourceRecursionReport,origin:string):string|undefined {
 const states=checkedReports.get(report);if(!states)return;
 const extent=new Set([...states].filter(([,state])=>state.descriptor.profile==='unique-affine'&&report.groups.some(group=>recursionContentEqual(group,state.group))).map(([member])=>member));
 if(extent.has(origin))return origin;
 const symbol=graph.symbols.get(origin),node=symbol?.node;
 if(!node?.body||!['fn','let'].includes(node.kind)||node.parameters?.length||node.genericParameters?.length)return;
 try {
  const value=reduceSource(graph,{node:node.body,bindings:new Map()},extent),target=graph.declarations.get(value.node)??(['reference','identifier'].includes(value.node.kind)?resolved(graph,value.node):undefined);
  if(target&&extent.has(target.origin))return target.origin;
  if(value.node.kind==='fn'&&!value.node.parameters?.length&&!value.node.genericParameters?.length&&value.node.body){
   const body=reduceSource(graph,{node:value.node.body,bindings:value.bindings},extent),selected=graph.declarations.get(body.node)??(['reference','identifier'].includes(body.node.kind)?resolved(graph,body.node):undefined);
   if(selected&&extent.has(selected.origin))return selected.origin;
  }
 }catch{return;}
 return;
}
export type SourceApproximationEvaluation=SourceRecursionObservation&{approximation?:{schema:'pollyaxis.source-approximation/1';origin:string;sourceTargetDigest:string;certificate:CertifiedApproximation}};
export function observeSourceRecursionApproximation(report:SourceRecursionReport,origin:string,request:CertifiedApproximationRequest,scope?:string):SourceApproximationEvaluation {
 const fail=(status:NativeEvaluation['status'],reason:string,category:NativeEvaluation['category']='unsupported'):SourceApproximationEvaluation=>({status,reason,category,obligations:[],usedInterfaces:[]});
 const state=checkedReports.get(report)?.get(origin);
 if(!state||state.descriptor.profile!=='unique-affine'||!report.groups.some(group=>recursionContentEqual(group,state.group)))return fail('unresolved','Requested approximation has no unchanged checked affine source interpretation');
 if(scope&&!state.descriptor.consumerScopes.includes(scope)&&!state.scopes.has(scope))return fail('unresolved','Approximation is outside the admitted source observation scope');
 const result=observeAffineApproximation(state.model as AffineSystem,request,state.limits);
 if(result.status!=='established'||!result.value)return fail(result.status==='engine-failure'?'engine-failure':result.status==='invalid'||result.status==='refuted'?'refuted':'unresolved',result.reason??'Requested source approximation is not established',result.status==='invalid'?'invalidity':result.status==='engine-failure'?'engine-failure':'unsupported');
 return {status:'established',value:structuredClone(result.value.candidate[origin]),completion:'returned',targetDigest:state.group.targetDigest,obligations:[],usedInterfaces:[{origin:'pollyaxis.recursion::affine-approximation',revision:'1',scope:state.group.sites[0].scope}],approximation:{schema:'pollyaxis.source-approximation/1',origin,sourceTargetDigest:state.group.targetDigest!,certificate:result.value}};
}
