/** Native source admission and execution. The private IR retains checked syntax,
 * origins, descriptors and obligations; evaluation stays in the native checker. */

import {randomUUID} from 'node:crypto';
import type {SyntaxNode} from './ast.ts';
import type {Unicode18Tables} from './unicode18-profile.ts';
import {POLLYAXIS_PROFILE,type SourceSpan} from './source.ts';
import type {SourceOptions} from './source-pipeline.ts';
import {prepareProgrammeSources} from './static-checker.ts';
import {conditionDiagnostic,analyseMathematics,createCheckedSourceEvaluator,type MathematicalOptions,type MathematicalResult,type ObligationResolution,type CheckedSourceEvaluator,type CheckedSourceRuntimeCall,type CheckedSourceRuntime,type CheckedMechanismFailure,type RuntimeCheckingContract,type CheckedRuntimeDecision} from './mathematics.ts';
import {interfaceDigest,nativeValueType,nativeInterfaceAuthority,standardInterfaces,standardOrigin,type NativeConsumer,type NativeValue,type NativeEvaluation,type NativeCondition,type NativeCallback,type NativeObligation,type NativeReference,type InterfaceEnvironment} from './interfaces.ts';
import {EXECUTION_REVISION,executionInterfaces,executionInterfaceAuthority,executionOrigin} from './execution-interfaces.ts';
import {type DemandProvider} from './observation-demand.ts';
import {inspectSourceRelations,type SourceRelationOptions,type SourceRelationReport} from './source-relations.ts';
import {invokeRelationCreation,invokeRelationInterface,readRelationResult,readRelationObservation,relationRuntimeHandle,type RelationRuntime} from './relation-runtime.ts';
import {formulaKey,type Formula} from './propositions.ts';
import {verifyProof,type ProofNode,type ProofContext} from './proof-kernel.ts';
import {isExecutionRuntime} from './source-execution.ts';
import {NativeExecutionMachine,emptyConfiguration,executionDigest,validateExecutionValue} from './execution.ts';
import {atom,application,callable,PROPOSITION,kindKey,TypeSolver,substitute,termKey,freeMetas,TYPE,type TypeTerm,type Kind} from './types.ts';
import {diagnostic,linkCause,type Diagnostic} from './diagnostics.ts';
import {WireCodecError,assertScalarText,exactObject,decodeWireValue,encodeWireValue,createStandardValueCodec,type WireValue,type ValueCodecAuthority} from './value-codec.ts';

import {sourceRecursionEntryOrigin,sourceRecursionApproximationTarget,observeSourceRecursionApproximation} from './source-recursion.ts';
import type {CertifiedApproximationRequest} from './recursion-approximation.ts';
import type {Rational} from './recursion.ts';

type WireRational=Extract<WireValue,{type:'Rational'}>;
export type SourceApproximationObservation=Omit<CertifiedApproximationRequest,'initial'|'tolerance'>&{initial:Record<string,WireRational>;tolerance:WireRational};
export type SourceObservation=SourceApproximationObservation|'complete'|'value'|{kind:'prefix';length:number};
export type ExecutionTrustProfile={origin:string;revision:string;sha256:string};
export type SourceExecutionRequest={id:string;profile:string;normativeSpecification:string;sourceDigests:Record<string,string>;interfaceDigests:Record<string,string>;entry?:string;arguments:unknown[];typeArguments?:Record<string,string>;observation?:SourceObservation;providerProfiles?:Record<string,string>;trustProfile?:ExecutionTrustProfile;providerTrust?:string[]};
export type SourceExecutionStatus='completed'|'continuing'|'invalid'|'unresolved'|'application-failure'|'cancelled'|'engine-failure';
export type SourceArgumentObservation=WireValue|{schema:'pollyaxis.unavailable-observation/1';status:'unresolved';type:string;reason:string};
export type SourceNativeObligation=Omit<NativeObligation,'arguments'>&{arguments:readonly SourceArgumentObservation[]};
export type ConfigurationObservation={schema:'pollyaxis.configuration-observation/1';reference:NativeReference;digest:string;representation:'complete'|'unavailable';data?:unknown;reason?:string};
export type SourceExecutionOutcome={schema:'pollyaxis.source-execution/1';id:string;status:SourceExecutionStatus;exitCode?:0|2|3|4|5;semanticAdmission:'admitted'|'invalid'|'unresolved'|'engine-failure';value?:WireValue;runtimeObligations?:readonly RuntimeDecisionRecord[];completion?:'returned'|'partial-bottom'|'finite-prefix'|'library';diagnostics:Diagnostic[];reason?:string;obligations:readonly SourceNativeObligation[];provenance:{profile:string;normativeSpecification:string;sourceDigests:Readonly<Record<string,string>>;interfaceDigests:Readonly<Record<string,string>>;entry?:string;typeArguments?:Readonly<Record<string,string>>;providerProfiles:Readonly<Record<string,string>>;trustProfile?:ExecutionTrustProfile;providerTrust:readonly string[];observation:SourceObservation;request:string;irDigest?:string;usedInterfaces:readonly NativeReference[]};configuration?:ConfigurationObservation;observations?:unknown;cancellation?:{requested:boolean;reason?:string;externalOutcome:'none'|'resolved'|'unresolved'}};
export type PreparedSourceEntry={origin:string;name:string;source:string;span:SourceSpan;scope:string;type:TypeTerm;declared:boolean};
export type PreparedSourceExecution={schema:'pollyaxis.prepared-source/1';status:'prepared'|'invalid'|'unresolved'|'engine-failure';profile:typeof POLLYAXIS_PROFILE;normativeSpecification:typeof EXECUTION_REVISION;sourceDigests:Readonly<Record<string,string>>;interfaceDigests:Readonly<Record<string,string>>;entries:readonly PreparedSourceEntry[];diagnostics:readonly Diagnostic[];capabilityGaps:readonly string[];mathematics:MathematicalResult;relations:SourceRelationReport;admissionObligations:readonly ObligationResolution[];irDigest:string};
export type RuntimeProcedureArgument={kind:'argument';index:number}|{kind:'binding';origin:string};
export type SourceRuntimeProcedure={reference:NativeReference;arguments:readonly RuntimeProcedureArgument[];correspondence?:{nodes:ProofNode[];target:string;context:ProofContext}};
export type RuntimeDecisionRecord={ids:readonly string[];contract:{origin:string;revision:string};procedure:{origin:string;revision:string};source:{id:string;sha256:string;span:SourceSpan};scope:string;proposition:string;guard:string;status:NativeEvaluation['status'];result?:boolean;arguments:readonly SourceArgumentObservation[];reason?:string};
export type ExecutionPreparationOptions=SourceOptions&MathematicalOptions&{relations?:Omit<SourceRelationOptions,'evaluate'>;runtimeProcedures?:readonly SourceRuntimeProcedure[]};
export type SourceRuntimeCall=CheckedSourceRuntimeCall&{occurrence:string};
export type SourceExecutionRuntime={scope:string;identity:string;dimensions?:CheckedSourceRuntime['dimensions'];machine?:NativeExecutionMachine;invoke?(origin:string,args:readonly NativeValue[],context:SourceRuntimeCall):NativeEvaluation|undefined;invokeAsync?(origin:string,args:readonly NativeValue[],context:SourceRuntimeCall):Promise<NativeEvaluation|undefined>;observeAsync?(origin:string,args:readonly NativeValue[],context:SourceRuntimeCall):Promise<NativeEvaluation|undefined>;observeValue?(value:NativeValue,observation:string):NativeCondition|undefined;cancel?(id:string,reason?:string):unknown;observations?():unknown;valueCodec?:ValueCodecAuthority;providerProfiles?:Readonly<Record<string,string>>;trustProfile?:ExecutionTrustProfile;allowedTrust?:ReadonlySet<string>};
export type SourceExecutionOptions={runtime?:SourceExecutionRuntime;relations?:RelationRuntime;valueCodec?:ValueCodecAuthority;providerProfiles?:Readonly<Record<string,string>>;trustProfile?:ExecutionTrustProfile;allowedTrust?:ReadonlySet<string>;maxContinuations?:number};
export interface SourceExecutionSession {run(request:SourceExecutionRequest):Promise<SourceExecutionOutcome>;cancel(id:string,reason?:string):{status:'accepted'|'absent'|'completed';id:string;reason?:string};observe(id?:string):readonly SourceExecutionOutcome[];requestObservation(id:string,observation:SourceObservation):Promise<SourceExecutionOutcome>;close():{status:'closed';pending:readonly string[]};}

type IR={evaluator:CheckedSourceEvaluator;procedures:readonly SourceRuntimeProcedure[];callbacks:Readonly<Record<string,NativeCallback>>;entries:readonly PreparedSourceEntry[];sites:Map<PreparedSourceEntry,SyntaxNode>;handles:Map<string,{value:NativeValue;runtime?:SourceExecutionRuntime}>;collections:Pick<NativeConsumer,'equalities'|'maxSteps'>;fingerprint:string;admission:PreparedSourceExecution['status'];diagnostics:readonly Diagnostic[];relations:SourceRelationReport;resolve:CheckedSourceEvaluator['graph']['resolve']};
const intermediateRepresentations=new WeakMap<PreparedSourceExecution,IR>();
// A checker fault can prevent IR construction. Only this exact frozen
// preparation can report that failure, and it conveys no execution authority.
const failedPreparations=new WeakSet<PreparedSourceExecution>();
const zero:SourceSpan={start:0,end:0,line:1,column:0};
const own=(value:unknown):value is Record<string,unknown>=>!!value&&typeof value==='object'&&!Array.isArray(value);
const frozen=<T>(value:T,seen=new Set<object>()):T=>{if(value&&typeof value==='object'&&!seen.has(value as object)){seen.add(value as object);for(const child of Object.values(value as object))frozen(child,seen);Object.freeze(value);}return value;};
const same=(a:unknown,b:unknown)=>executionDigest(a)===executionDigest(b);
const nativeFailure=(status:'refuted'|'unresolved'|'engine-failure',reason:string,category?:NativeEvaluation['category']):NativeEvaluation=>({status,reason,category,obligations:[],usedInterfaces:[]});
function resolvedNative(result:NativeEvaluation):NativeEvaluation {
 if(!result||!['established','refuted','unresolved','engine-failure'].includes(result.status)||!Array.isArray(result.obligations)||!Array.isArray(result.usedInterfaces))return nativeFailure('engine-failure','Native evaluator returned a malformed judgement');
 for(const [index,obligation] of result.obligations.entries()){
  if(!obligation||!Array.isArray(obligation.arguments))return nativeFailure('engine-failure',`Native evaluator returned a malformed obligation at index ${index}`);
  for(const [argument,value] of obligation.arguments.entries()){
   const invalid=validateExecutionValue(value);
   if(invalid)return nativeFailure('engine-failure',`Native evaluator returned an invalid obligation argument ${index}:${argument}: ${invalid}`);
  }
 }
 if(result.status==='established'&&result.value){const invalid=validateExecutionValue(result.value);if(invalid)return {...nativeFailure('engine-failure',`Native evaluator returned an invalid mathematical value: ${invalid}`),obligations:result.obligations,usedInterfaces:result.usedInterfaces};}
 const failed=result.obligations.filter(obligation=>obligation.status!=='established'),engine=failed.find(obligation=>obligation.status==='engine-failure'),refuted=failed.find(obligation=>obligation.status==='refuted'),pending=failed.find(obligation=>obligation.status==='unresolved');
 if(engine||result.status==='engine-failure')return {...result,status:'engine-failure',value:undefined,category:'engine-failure',reason:engine?.reason??result.reason};
 if(refuted||result.status==='established'&&failed.length){const selected=refuted??pending;return {...result,status:refuted?'refuted':'unresolved',value:undefined,category:refuted?'refutation':'unsupported',reason:selected?.reason??'A returned native obligation is not established'};}return result;
}
const plainStrings=(input:unknown,path:string,digests=false):Record<string,string>=>{if(!own(input))throw new WireCodecError('Expected an object mapping exact identities to strings',path);for(const [key,value] of Object.entries(input)){assertScalarText(key,path);if(!key||typeof value!=='string'||!value||digests&&!/^[0-9a-f]{64}$/u.test(value))throw new WireCodecError(digests?'Expected lowercase SHA-256 digests':'Expected nonempty string values',path);assertScalarText(value,path);}return {...input} as Record<string,string>;};
function rationalInput(value:unknown,path:string):Rational {
 const decoded=decodeWireValue(value,undefined,undefined,path);
 if(decoded.tag!=='rational')throw new WireCodecError('An exact Rational is required',path);
 return decoded;
}
function approximationInput(input:SourceApproximationObservation):CertifiedApproximationRequest {
 return {...input,initial:Object.fromEntries(Object.entries(input.initial).map(([id,value])=>[id,rationalInput(value,'$.observation.initial.'+id)])),tolerance:rationalInput(input.tolerance,'$.observation.tolerance')};
}
export function observation(input:unknown):SourceObservation {
 if(own(input)&&input.kind==='approximation'){
  const path='$.observation',v=exactObject(input,['kind','metric','initial','tolerance','maxIterations','arithmetic'],path);
  if(v.metric!=='maximum-absolute-coordinate-distance'||!own(v.initial)||typeof v.maxIterations!=='number'||!Number.isSafeInteger(v.maxIterations)||v.maxIterations<0)throw new WireCodecError('Invalid metric, initial tuple or iteration limit',path);
  for(const [key,value] of Object.entries(v.initial)){
   assertScalarText(key,path+'.initial');if(!key)throw new WireCodecError('Missing initial coordinate origin',path);
   rationalInput(value,path+'.initial.'+key);
  }
  if(rationalInput(v.tolerance,path+'.tolerance').numerator<0n)throw new WireCodecError('Negative tolerance',path);
  const ar=v.arithmetic;
  if(own(ar)&&ar.kind==='exact-rational')exactObject(ar,['kind'],path+'.arithmetic');
  else{
   const grid=exactObject(ar,['kind','fractionBits','stage','rounding','exceptionalValues'],path+'.arithmetic');
   if(grid.kind!=='fixed-binary-grid'||typeof grid.fractionBits!=='number'||!Number.isSafeInteger(grid.fractionBits)||grid.fractionBits<0||grid.stage!=='after-complete-coordinate'||grid.exceptionalValues!=='none'||typeof grid.rounding!=='string'||!['nearest-even','toward-zero','down','up'].includes(grid.rounding))throw new WireCodecError('Invalid fixed binary grid contract',path+'.arithmetic');
  }
  return structuredClone(v) as SourceApproximationObservation;
 }
 if(input==='complete'||input==='value')return input;const value=exactObject(input,['kind','length'],'$.observation');if(value.kind!=='prefix'||typeof value.length!=='number'||!Number.isSafeInteger(value.length)||value.length<0)throw new WireCodecError('Prefix observation requires a nonnegative safe length','$.observation');return {kind:'prefix',length:value.length};}
export function parseSourceExecutionRequest(input:unknown):SourceExecutionRequest {
 if(!own(input))throw new WireCodecError('Execution request must be an object');
 const required=['id','profile','normativeSpecification','sourceDigests','interfaceDigests','arguments'],optional=['entry','typeArguments','observation','providerProfiles','trustProfile','providerTrust'];
 if(required.some(key=>!Object.hasOwn(input,key))||Object.keys(input).some(key=>![...required,...optional].includes(key)))throw new WireCodecError('Request has missing or unknown members');
 for(const key of ['id','profile','normativeSpecification']){if(typeof input[key]!=='string'||!input[key])throw new WireCodecError(`${key} must be a nonempty string`);assertScalarText(input[key] as string);}
 if(!Array.isArray(input.arguments))throw new WireCodecError('arguments must be an array');
 const result:SourceExecutionRequest={id:input.id as string,profile:input.profile as string,normativeSpecification:input.normativeSpecification as string,sourceDigests:plainStrings(input.sourceDigests,'$.sourceDigests',true),interfaceDigests:plainStrings(input.interfaceDigests,'$.interfaceDigests',true),arguments:[...input.arguments]};
 if(Object.hasOwn(input,'entry')){if(typeof input.entry!=='string'||!input.entry)throw new WireCodecError('entry must be a checked name or exact origin');assertScalarText(input.entry);result.entry=input.entry;}
 if(Object.hasOwn(input,'typeArguments'))result.typeArguments=plainStrings(input.typeArguments,'$.typeArguments');
 if(Object.hasOwn(input,'observation'))result.observation=observation(input.observation);
 if(Object.hasOwn(input,'providerProfiles'))result.providerProfiles=plainStrings(input.providerProfiles,'$.providerProfiles',true);
 if(Object.hasOwn(input,'trustProfile')){const trust=exactObject(input.trustProfile,['origin','revision','sha256'],'$.trustProfile');for(const key of ['origin','revision','sha256'])if(typeof trust[key]!=='string'||!trust[key])throw new WireCodecError('Trust profile requires exact origin, revision and digest');if(!/^[0-9a-f]{64}$/u.test(trust.sha256 as string))throw new WireCodecError('Trust digest must be lowercase SHA-256');result.trustProfile=trust as ExecutionTrustProfile;}
 if(Object.hasOwn(input,'providerTrust')){if(!Array.isArray(input.providerTrust)||input.providerTrust.some(root=>typeof root!=='string'||!root)||new Set(input.providerTrust).size!==input.providerTrust.length)throw new WireCodecError('providerTrust must list distinct exact root references');result.providerTrust=[...input.providerTrust];}
 return result;
}
/** Native J.6/J.7 observation routes are bound to exact standard signatures.
 * They describe arguments required for invocation, never provider authority. */
export function executionDemandProviders(environment:InterfaceEnvironment):DemandProvider[] {
 const result:DemandProvider[]=[];
 for(const module of environment.modules)for(const binding of module.bindings){if(!['Relations','Changes','Files','Network','Console','Errors'].includes(module.name)||!['fn','operation'].includes(binding.category))continue;const authority=executionInterfaceAuthority(binding.origin,environment);if(typeof authority==='string'||binding.type?.tag!=='callable')continue;const requires=binding.type.parameters.map((_,argument)=>({argument,observation:'complete'}));result.push(frozen({origin:binding.origin,revision:module.revision,routes:['complete','value','descriptor','shape','constructor-tag'].map(resultObservation=>({sourceOrigin:binding.origin,resultObservation,requires}))}));}
 const dimensional=environment.modules.find(module=>module.name==='Dimensions'),canonical=standardInterfaces().modules.find(module=>module.name==='Dimensions'),fresh=dimensional?.bindings.find(binding=>binding.origin===standardOrigin('Dimensions','freshAxis'));
 if(dimensional&&canonical&&fresh?.category==='operation'&&fresh.type?.tag==='callable'&&interfaceDigest(dimensional)===interfaceDigest(canonical)&&typeof nativeInterfaceAuthority(standardOrigin('Dimensions','scalarSpace'),environment)!=='string'){const origin=fresh.origin;result.push(frozen({origin,revision:dimensional.revision,routes:['complete','value','descriptor'].map(resultObservation=>({sourceOrigin:origin,resultObservation,requires:fresh.type!.tag==='callable'?fresh.type!.parameters.map((_,argument)=>({argument,observation:'complete'})):[]}))}));}
 return result;
}
/** A runtime argument mapping, including an empty one, is a checked application of
 * the certified procedure, including its exact protected source position. */
export function runtimeProcedureApplicationGoal(contract:RuntimeCheckingContract,procedure:SourceRuntimeProcedure):Formula {
 return {tag:'predicate',origin:'pollyaxis.execution::runtimeProcedureApplication',revision:'1',scope:contract.scope,args:[{tag:'constant',origin:executionDigest([contract,procedure.reference,procedure.arguments]),type:'pollyaxis.execution::RuntimeProcedureApplication',scope:contract.scope}]};
}
function fingerprint(evaluator:CheckedSourceEvaluator):string {
 const graph=evaluator.graph,access=(value:{symbol:{origin:string};representation:boolean})=>[value.symbol.origin,value.representation],node=(value:SyntaxNode)=>[graph.nodeScopes.get(value)?.source,value.span,value];
 return executionDigest({sources:graph.sources.map(source=>({source:source.source,sha256:source.sourceSha256,items:source.items})),static:evaluator.staticResult,environment:evaluator.environment,
  symbols:[...graph.symbols].map(([key,s])=>[key,s.origin,s.name,s.category,s.owner,s.source,s.scope.id,s.external,s.node]),
  nodes:[...graph.nodeScopes].map(([key,scope])=>[node(key),scope.id,[...(graph.callSubstitutions.get(key)??[])],graph.operatorApplications.get(key)]),
  references:[...graph.references].map(([key,value])=>[node(key),value.status,value.access.map(access)]),declarations:[...graph.declarations].map(([key,value])=>[node(key),value.origin]),
  scopes:graph.scopes.map(scope=>[scope.id,scope.module,scope.source,scope.parent?.id,scope.items,[...scope.bindings].map(([key,cell])=>[key,cell.name,cell.direct.map(access),[...cell.values].map(([origin,value])=>[origin,access(value)]),cell.imports])]),
  members:[...graph.members].map(([origin,members])=>[origin,[...members].map(([name,s])=>[name,s.origin])]),modules:[...graph.modules].map(([name,module])=>[name,module.scope.id,module.exports,[...module.public].map(([name,values])=>[name,values.map(access)])])});
}
export async function prepareSourceExecution(inputs:{id:string;source:string|Uint8Array}[],tables:Unicode18Tables,environment:InterfaceEnvironment=executionInterfaces(),options:ExecutionPreparationOptions={}):Promise<PreparedSourceExecution> {
 // The evaluator, wire codec and runtime proof adapter must all see the
 // same admitted host implementations and detached authority metadata.
 const callbacks=frozen(Object.fromEntries(Object.entries(options.native?.callbacks??{}).map(([origin,c])=>[origin,{
  reference:{...c.reference},consumerScopes:[...c.consumerScopes],parameterTypes:[...c.parameterTypes],resultType:c.resultType,requires:c.requires,invoke:c.invoke
 }])));
 const equalities=frozen(Object.fromEntries(Object.entries(options.native?.equalities??{}).map(([origin,e])=>[origin,{
  laws:structuredClone(e.laws),consumerScopes:[...e.consumerScopes],compare:e.compare
 }])));
 if(options.native)options={...options,native:{...options.native,callbacks,equalities}};
 const fixed=structuredClone(environment),parsed=await prepareProgrammeSources(inputs,tables,fixed,options),mathematics=analyseMathematics(parsed,fixed,{...options,providers:[...executionDemandProviders(fixed),...(options.providers??[])]}),evaluator=createCheckedSourceEvaluator(mathematics);
 // A directive is a checked view, not merely a destination origin. Preserve
 // distinct alias specialisations even when the underlying constructor is shared.
 const entries:PreparedSourceEntry[]=[],sites=new Map<PreparedSourceEntry,SyntaxNode>();
 if(evaluator){
  const directives=parsed.flatMap(source=>source.items.filter(node=>node.kind==='entry').flatMap(node=>{
   const reference=node.children?.find(child=>child.kind==='reference'),resolved=reference&&evaluator.graph.resolve(reference);
   return reference&&resolved?.status==='resolved'?[{node,reference,origin:resolved.access[0].symbol.origin}]:[];
  }));
  for(const symbol of evaluator.graph.symbols.values()){
   const views=directives.filter(view=>view.origin===symbol.origin);
   if(!views.length&&(!symbol.node||symbol.scope.parent||!(['fn','predicate','operation','operator-declaration','let'].includes(symbol.node.kind)||
    symbol.node.kind==='external'&&['fn','predicate','operation'].includes(symbol.category))))continue;
   for(const view of views.length?views:[undefined]){
    const type=evaluator.entryType(symbol.origin,view?.reference),node=symbol.node??view?.node;
    if(!node||type?.tag!=='callable')continue;
    const entry={origin:symbol.origin,name:view?.reference.name??symbol.name,source:symbol.node?symbol.source:evaluator.graph.nodeScopes.get(node)?.source??symbol.source,
     span:{...node.span},scope:evaluator.graph.callableScopes.get(node)?.id??evaluator.graph.nodeScopes.get(node)?.id??symbol.scope.id,type,declared:!!view};
    entries.push(entry);if(view)sites.set(entry,view.node);
   }
  }
 }
 const relations=evaluator?inspectSourceRelations(evaluator.graph,mathematics.static,{...options.relations,evaluate:evaluator.evaluateCheckedExpression}):{schema:'pollyaxis.source-relations/1' as const,status:'engine-failure' as const,relations:[],capabilityGaps:['No authenticated checked evaluator']};
 const admissionObligations:ObligationResolution[]=mathematics.obligations.map(obligation=>{if(obligation.role!=='relationship-formation')return obligation;const original=mathematics.static.obligations.find(candidate=>candidate.id===obligation.id),origin=(original?.target as {origin?:string}|undefined)?.origin,record=relations.relations.find(candidate=>candidate.origin===origin&&candidate.source===obligation.source&&candidate.span.start===obligation.span.start&&candidate.span.end===obligation.span.end);return {...obligation,status:record?.status==='established'?'established':record?.status==='invalid'||record?.status==='refuted'?'invalid':'unresolved',mechanism:'exact-native-source-relation-schema',reason:record?.reason??(record?.status==='established'?undefined:'No exact source relationship formation is admitted'),task:undefined};});
 const relationStatus=relations.relations.some(r=>r.status==='invalid'||r.status==='refuted')?'invalid':relations.relations.some(r=>r.status==='engine-failure')?'engine-failure':relations.relations.some(r=>r.status==='unresolved')?'unresolved':undefined;
 const pending=admissionObligations.some(obligation=>['unresolved','later-task'].includes(obligation.status)),invalid=admissionObligations.some(obligation=>obligation.status==='invalid');
 const status:PreparedSourceExecution['status']=mathematics.status==='checked'?(invalid?'invalid':relationStatus??(pending?'unresolved':'prepared')):mathematics.status;
 frozen(parsed);frozen(mathematics.static);frozen(mathematics.recursion);frozen(fixed);
 const irDigest=evaluator?fingerprint(evaluator):executionDigest([mathematics.static.sources,mathematics.status]);
 const prepared:PreparedSourceExecution=Object.freeze({schema:'pollyaxis.prepared-source/1',status,profile:POLLYAXIS_PROFILE,normativeSpecification:EXECUTION_REVISION,sourceDigests:frozen(Object.fromEntries(mathematics.static.sources.map(source=>[source.source,source.sha256]))),interfaceDigests:frozen(Object.fromEntries(fixed.modules.map(module=>[module.name,interfaceDigest(module)]))),entries:frozen(entries),diagnostics:frozen([...mathematics.diagnostics]),capabilityGaps:frozen([...mathematics.capabilityGaps,...relations.capabilityGaps]),mathematics,relations,admissionObligations:frozen(admissionObligations),irDigest});
 const procedures=(options.runtimeProcedures??[]).map(procedure=>frozen({...procedure,reference:{...procedure.reference},arguments:procedure.arguments.map(argument=>({...argument})),...(procedure.correspondence?{correspondence:{nodes:structuredClone(procedure.correspondence.nodes),target:procedure.correspondence.target,context:{...procedure.correspondence.context,assumptions:structuredClone(procedure.correspondence.context.assumptions),trusted:structuredClone(procedure.correspondence.context.trusted),allowedRoots:new Set(procedure.correspondence.context.allowedRoots)}}}:{})}));
 if(evaluator)intermediateRepresentations.set(prepared,{evaluator,procedures,callbacks,entries,sites,handles:new Map(),collections:{equalities,maxSteps:options.native?.maxSteps},fingerprint:irDigest,admission:status,diagnostics:prepared.diagnostics,relations,resolve:evaluator.graph.resolve});
 else if(status!=='prepared')failedPreparations.add(prepared);
 return prepared;
}
/** Private-IR preflight for a laboratory source witness. An exact entry match
 * grants no admission. The runner still enforces all execution obligations. */
export function matchesCheckedEntry(prepared:PreparedSourceExecution,entry:string|undefined,origin:string):boolean{
 const ir=intermediateRepresentations.get(prepared);
 if(!ir||ir.admission!=='prepared'||ir.evaluator.graph.resolve!==ir.resolve||
    fingerprint(ir.evaluator)!==ir.fingerprint)return false;
 const matches=ir.entries.filter(e=>entry?e.origin===entry||e.name===entry||ir.evaluator.graph.symbols.get(e.origin)?.name===entry:e.declared);
 if(entry&&!matches.length)return dependencyEntry(entry,ir.evaluator)?.origin===origin;
 return matches.length===1&&matches[0].origin===origin;
}
// Direct dependency selection requires the original interface, exact lock and
// reference. A published constructor can also be selected by its full origin.
function dependencyEntry(origin:string,evaluator:CheckedSourceEvaluator):PreparedSourceEntry|undefined {
 const symbol=evaluator.graph.symbols.get(origin);
 if(!symbol||symbol.node||(!symbol.external&&!(symbol.category==='constructor'&&symbol.owner&&evaluator.graph.symbols.get(symbol.owner)?.external)))return;
 const type=evaluator.entryType(origin);if(type?.tag!=='callable')return;
 const owner=symbol.category==='constructor'?symbol.owner:origin;
 const module=evaluator.environment.modules.find(m=>m.bindings.some(binding=>binding.origin===owner&&
  (owner===origin||binding.representation==='variant'&&Object.hasOwn(binding.constructors??{},symbol.name))));
 const lock=module&&evaluator.environment.lock?.[module.name];
 if(!module||!lock||lock.origin!==module.origin||lock.revision!==module.revision||lock.sha256!==interfaceDigest(module))return;
 return {origin,name:symbol.name,source:module.origin,span:zero,scope:symbol.scope.id,type,declared:false};
}
/** Resolve complete descriptor spellings against admitted atoms. Punctuation in
 * an origin need not be a delimiter. Keep every structural parse until the end. */
function descriptorType(descriptor:string,evaluator:CheckedSourceEvaluator):TypeTerm {
 const atoms=new Map<string,Kind>(),effects=new Set<string>();
 for(const symbol of evaluator.graph.symbols.values()){
  if(symbol.category==='effect')effects.add(symbol.origin);
  if(!['record','variant','type','alias','axis','structure'].includes(symbol.category))continue;
  const kind=symbol.external?.kind??evaluator.staticResult.declarations.find(d=>d.origin===symbol.origin)?.type.kind??TYPE;
  atoms.set(symbol.origin,kind);
 }
 for(const module of evaluator.environment.modules)for(const binding of module.opaqueTypes??[])atoms.set(binding.origin,binding.kind??TYPE);
 type Parse={type:TypeTerm;end:number};
 const parsed=new Map<number,Parse[]>();
 let remaining=100000;
 const spend=()=>{if(--remaining<0)throw new WireCodecError('Descriptor interpretation exceeded checking resources','$','unsupported');};
 function parse(start:number):Parse[]{
  const known=parsed.get(start);if(known)return known;
  const out:Parse[]=[];parsed.set(start,out);spend();
  if(descriptor.startsWith('Proposition',start))out.push({type:PROPOSITION,end:start+11});
  if(descriptor[start]==='@')for(const [origin,kind] of atoms){
   if(!descriptor.startsWith(origin,start+1))continue;
   const end=start+1+origin.length,head=atom(origin,kind);out.push({type:head,end});
   function argumentsAt(at:number,kind:Kind,args:TypeTerm[]){
    if(kind.tag!=='arrow')return;
    for(const child of parse(at)){
     spend();if(kindKey(child.type.kind)!==kindKey(kind.from))continue;
     const next=[...args,child.type];
     if(descriptor[child.end]==='>')out.push({type:application(head,next,kind.to),end:child.end+1});
     if(descriptor[child.end]===',')argumentsAt(child.end+1,kind.to,next);
    }
   }
   if(descriptor[end]==='<')argumentsAt(end+1,kind,[]);
  }
  for(const category of ['fn','operation','predicate'] as const){
   const prefix=category+'[](';if(!descriptor.startsWith(prefix,start))continue;
   function parametersAt(at:number,parameters:TypeTerm[]){
    spend();
    if(descriptor.startsWith(')->',at))for(const result of parse(at+3)){
     if(kindKey(result.type.kind)!=='Type'||!descriptor.startsWith(' effects(',result.end))continue;
     function effectsAt(pos:number,vector:string[]){
      spend();
      if(descriptor[pos]===')')out.push({type:callable(parameters,result.type,category,[],vector),end:pos+1});
      if(category!=='operation')return;
      const next=pos+(vector.length?1:0);
      if(vector.length&&descriptor[pos]!==',')return;
      for(const origin of effects)if(origin&&descriptor.startsWith(origin,next))effectsAt(next+origin.length,[...vector,origin]);
     }
     effectsAt(result.end+9,[]);
    }
    if(parameters.length&&descriptor[at]!==',')return;
    for(const p of parse(at+(parameters.length?1:0)))if(kindKey(p.type.kind)==='Type')parametersAt(p.end,[...parameters,p.type]);
   }
   parametersAt(start+prefix.length,[]);
  }
  return out;
 }
 let all:Parse[];
 try{all=parse(0);}catch(error){if(error instanceof RangeError)throw new WireCodecError('Descriptor nesting exceeds checking resources','$','unsupported');throw error;}
 const complete=all.filter(p=>p.end===descriptor.length&&termKey(p.type)===descriptor);
 if(complete.length>1)throw new WireCodecError('Ambiguous complete descriptor has several admitted interpretations');
 if(!complete.length)throw new WireCodecError('Descriptor has no complete checked type and kind authority');
 return complete[0].type;
}
function sourceValueCodec(ir:IR,options:SourceExecutionOptions,entry?:PreparedSourceEntry):ValueCodecAuthority {
 const provided=options.valueCodec??options.runtime?.valueCodec,evaluator=ir.evaluator;
 const authority:ValueCodecAuthority=createStandardValueCodec({decode:(wire,path)=>source.decode(wire,path),encode:(value,path)=>source.encode(value,path)},
  {...ir.collections,scope:options.runtime?.scope??entry?.scope??'source-library'});
 const sourceRepresentation=(type:TypeTerm)=>{
  const head=type.tag==='apply'?type.head:type;if(head.tag!=='atom'||kindKey(type.kind)!=='Type')return false;
  const representation=evaluator.graph.symbols.get(head.origin)?.external?.representation;
  return representation==='record'||representation==='variant'||evaluator.staticResult.interfaces.some(module=>module.bindings.some(binding=>binding.origin===head.origin&&binding.representation&&['record','variant'].includes(binding.category)));
 };
 const decodeSupplied=(wire:Parameters<ValueCodecAuthority['decode']>[0],path:string):NativeValue=>{
  if(!provided)throw new WireCodecError('Opaque input requires an independently admitted exact handle',path,'unsupported');
  const value=provided.decode(wire,path);
  if(evaluator.describeCallable(value)||value.tag==='opaque'&&/^(?:fn|operation|predicate)\[/.test(value.type))throw new WireCodecError('Supplied codec cannot mint source callable authority',path);
  return value;
 };
 const source:ValueCodecAuthority={decode:(wire,path)=>{
  if(wire.kind==='handle'&&wire.observation==='source-callable'){
   const retained=ir.handles.get(wire.handle),value=retained?.value,reference=value?.tag==='callable'?value.reference:value?.tag==='opaque'?value:undefined;
   if(!value||retained?.runtime!==options.runtime||!reference||wire.origin!==reference.origin||wire.scope!==reference.scope||wire.type!==nativeValueType(value)||!evaluator.describeCallable(value))
    throw new WireCodecError('Source callable handle differs from the retained evaluator, instance, scope or descriptor',path);
   return value;
  }
  if(wire.kind==='record'||wire.kind==='variant'){
   const type=descriptorType(wire.type,evaluator);
   if(!sourceRepresentation(type)){if(provided)return decodeSupplied(wire,path);throw new WireCodecError('Source type has no published record or variant representation',path,'unsupported');}
   const representation:Parameters<CheckedSourceEvaluator['construct']>[1]=wire.kind==='record'?{kind:'record' as const,fields:new Map(Object.entries(wire.fields).map(([name,value])=>[name,decodeWireValue(value,authority,undefined,`${path}.${name}`)]))}:{kind:'variant' as const,constructor:wire.constructor,payload:wire.payload.map((value,index)=>decodeWireValue(value,authority,undefined,`${path}.payload[${index}]`))};
   const result=evaluator.construct(type,representation);if(result.status!=='established'||!result.value)throw new WireCodecError(result.reason??'Source value formation is unresolved',path,result.status==='unresolved'?'unsupported':'invalidity');return result.value;
  }
  if(wire.kind==='handle'&&options.relations){const value:NativeValue={tag:'opaque',type:wire.type,origin:wire.origin,scope:wire.scope},handle=relationRuntimeHandle(options.relations,value);if(handle&&wire.handle===wire.origin&&wire.observation===`Relations::${handle.category}`)return value;}
  return decodeSupplied(wire,path);
 },encode:(value,path)=>{
  if((value.tag==='callable'||value.tag==='opaque')&&evaluator.describeCallable(value)){
   const reference=value.tag==='callable'?value.reference:value,token=randomUUID();
   ir.handles.set(token,{value:frozen(structuredClone(value)),runtime:options.runtime});
   return {schema:'pollyaxis.typed-value/1',kind:'handle',type:nativeValueType(value),handle:token,origin:reference.origin,scope:reference.scope,observation:'source-callable'};
  }
  const description=evaluator.describe(value);
  if(description){if(!sourceRepresentation(descriptorType(description.type,evaluator))){if(provided)return provided.encode(value,path);throw new WireCodecError('Source type has no published record or variant observation representation',path,'unsupported');}const read=(evaluation:NativeEvaluation,label:string):WireValue=>{if(evaluation.status!=='established'||!evaluation.value)throw new WireCodecError(evaluation.reason??'Source observation is unavailable',label,evaluation.status==='unresolved'?'unsupported':'invalidity');return encodeWireValue(evaluation.value,authority,label);};
   if(description.kind==='record')return {schema:'pollyaxis.typed-value/1',type:description.type,kind:'record',fields:Object.fromEntries([...description.fields].map(([name,field])=>[name,read(field(),`${path}.${name}`)]))};
   return {schema:'pollyaxis.typed-value/1',type:description.type,kind:'variant',constructor:description.constructor,payload:description.payload.map((field,i)=>read(field(),`${path}.payload[${i}]`))};
  }
  if(options.relations&&value.tag==='opaque'){const handle=relationRuntimeHandle(options.relations,value);if(handle)return {schema:'pollyaxis.typed-value/1',kind:'handle',type:value.type,handle:value.origin,origin:value.origin,scope:value.scope,observation:`Relations::${handle.category}`};}
  if(provided)return provided.encode(value,path);throw new WireCodecError('Value requires a separately admitted observation representation',path,'unsupported');
 }};return authority;
}
function inferArguments(entry:PreparedSourceEntry,args:readonly NativeValue[],request:SourceExecutionRequest,evaluator:CheckedSourceEvaluator):Map<string,TypeTerm> {
 if(entry.type.tag!=='callable'||entry.type.parameters.length!==args.length)throw new WireCodecError('Entry argument count differs from its checked signature');
 const type=entry.type,solver=new TypeSolver(),substitutions=new Map<string,TypeTerm>(type.generics.map(generic=>[generic.origin,{tag:'meta',id:`entry:${generic.origin}`,kind:generic.kind,scope:[]}]));
 for(const [name,descriptor] of Object.entries(request.typeArguments??{})){const generic=type.generics.find(g=>g.origin===name||g.name===name);if(!generic)throw new WireCodecError(`Entry has no generic parameter ${name}`);const actual=descriptorType(descriptor,evaluator);if(solver.unify(substitutions.get(generic.origin)!,actual,'explicit entry generic')!=='solved')throw new WireCodecError('Explicit entry generic has a different checked kind');}
 for(const [index,value] of args.entries()){const invalid=validateExecutionValue(value);if(invalid)throw new WireCodecError(invalid,`$.arguments[${index}]`);const actual=descriptorType(nativeValueType(value),evaluator),expected=substitute(type.parameters[index],substitutions),status=solver.unify(expected,actual,'typed entry argument');if(status!=='solved')throw new WireCodecError('Typed entry argument differs from the checked signature',`$.arguments[${index}]`,status==='unresolved'?'unsupported':'invalidity');}
 for(const [origin,value] of substitutions){const resolved=solver.resolve(value);if(freeMetas(resolved).length)throw new WireCodecError(`Entry generic ${origin} is uninferred`,'$.typeArguments','unsupported');substitutions.set(origin,resolved);}return substitutions;
}

const nativeTags=new Set(['boolean','unit','scalar','text','byte','bytes','integer','natural','rational','ordering','division','error','option','result','list','finite-set','finite-map','equality','callable','opaque']);
/** Observation metadata is JSON data; every mathematical value uses the same
 * typed wire codec as an entry result. A raw bigint has no inferred descriptor. */
export function encodeExecutionMetadata(value:unknown,codec:ValueCodecAuthority,path='$',active=new Set<object>()):unknown {
 if(value===null||value===undefined||typeof value==='boolean'||typeof value==='string')return value;
 if(typeof value==='number'){if(!Number.isFinite(value))throw new WireCodecError('Nonfinite observation metadata',path);return value;}
 if(typeof value==='bigint')throw new WireCodecError('Untyped bigint observation requires an explicit mathematical descriptor',path,'unsupported');
 if(typeof value!=='object')throw new WireCodecError('Observation metadata contains an unpublished host value',path,'unsupported');
 if(active.has(value))throw new WireCodecError('Cyclic metadata requires a declared finite observation',path,'unsupported');
 if('tag' in value&&typeof value.tag==='string'&&nativeTags.has(value.tag)&&!(value.tag==='rational'&&(!('numerator' in value)||typeof value.numerator!=='bigint'))&&!(value.tag==='callable'&&!('reference' in value)))return encodeWireValue(value as NativeValue,codec,path);
 const next=new Set(active).add(value);return Array.isArray(value)?value.map((item,index)=>encodeExecutionMetadata(item,codec,`${path}[${index}]`,next)):Object.fromEntries(Object.entries(value).map(([key,item])=>[key,key==='committedExtent'&&typeof item==='bigint'?encodeWireValue({tag:'natural',value:item},codec,`${path}.${key}`):encodeExecutionMetadata(item,codec,`${path}.${key}`,next)]));
}
function encodeArgumentObservation(value:NativeValue,codec:ValueCodecAuthority,path:string):SourceArgumentObservation {
 const invalid=validateExecutionValue(value);if(invalid)throw new WireCodecError(invalid,path);
 try{return encodeWireValue(value,codec,path);}catch(error){
  if(!(error instanceof WireCodecError)||error.category!=='unsupported')throw error;
  return {schema:'pollyaxis.unavailable-observation/1',status:'unresolved',type:nativeValueType(value),reason:error.message};
 }
}
type CachedCall={fingerprint:string;origin:string;occurrence:string;result:NativeEvaluation};
type RequestState={request:SourceExecutionRequest;calls:CachedCall[];cancelled:boolean;cancelReason?:string;finished:boolean;running:boolean;outcomes:SourceExecutionOutcome[];configuration?:NativeExecutionMachine;pendingExternal:boolean;runtimeChecks:Map<string,RuntimeDecisionRecord>;pendingNative?:{origin:string;args:readonly NativeValue[];context:SourceRuntimeCall;fingerprint:string;index:number};cancelSignal?:()=>void;};
function baseOutcome(prepared:PreparedSourceExecution,request:SourceExecutionRequest,options:SourceExecutionOptions,status:SourceExecutionStatus,reason?:string):SourceExecutionOutcome {
 const exitCode=status==='completed'||status==='application-failure'?0:status==='invalid'?2:status==='unresolved'?3:status==='engine-failure'?4:status==='cancelled'?5:undefined;
 return {schema:'pollyaxis.source-execution/1',id:request.id,status,...(exitCode===undefined?{}:{exitCode}),semanticAdmission:status==='invalid'?'invalid':status==='unresolved'?'unresolved':status==='engine-failure'?'engine-failure':'admitted',diagnostics:[],reason,obligations:[],provenance:{profile:prepared.profile,normativeSpecification:prepared.normativeSpecification,sourceDigests:prepared.sourceDigests,interfaceDigests:prepared.interfaceDigests,entry:request.entry,typeArguments:request.typeArguments,providerProfiles:options.providerProfiles??options.runtime?.providerProfiles??{},trustProfile:options.trustProfile??options.runtime?.trustProfile,providerTrust:[...(options.allowedTrust??options.runtime?.allowedTrust??[])].sort(),observation:request.observation??'complete',request:request.id,irDigest:prepared.irDigest,usedInterfaces:[]}};
}
function failOutcome(prepared:PreparedSourceExecution,request:SourceExecutionRequest,options:SourceExecutionOptions,status:'invalid'|'unresolved'|'engine-failure',reason:string,code:string,entry?:PreparedSourceEntry):SourceExecutionOutcome {const outcome=baseOutcome(prepared,request,options,status,reason);outcome.diagnostics=[diagnostic(entry?.source??'execution-request',entry?.span??zero,code,status==='engine-failure'?'engine':'execution',status==='invalid'?'established-invalidity':status==='engine-failure'?'engine-failure':'unresolved',reason)];
 if(status==='unresolved'){
  if(code==='E_EXEC_BUDGET'||code==='E_WIRE_UNSUPPORTED'&&/budget|limit|exceed/i.test(reason))outcome.diagnostics[0].capability={kind:'resource-limit',detail:reason};
  else if(['E_WIRE_UNSUPPORTED','E_EXEC_OBSERVATION','E_EXEC_PROVIDER','E_EXEC_PROVIDER_OBSERVATION'].includes(code))outcome.diagnostics[0].capability={kind:'unsupported-analysis',detail:reason};
 }
 return outcome;}
async function execute(prepared:PreparedSourceExecution,state:RequestState,options:SourceExecutionOptions):Promise<SourceExecutionOutcome> {
 if(options.runtime&&!isExecutionRuntime(options.runtime))return frozen(failOutcome(prepared,state.request,options,'invalid','Execution runtime has no independently admitted native authority','E_EXEC_RUNTIME_AUTHORITY'));
 // Keep the failed mechanisms of the current derivation, including failures
 // recovered by an independent route. A continuation reuses the same calls.
 const mechanisms:CheckedMechanismFailure[]=[];
 const request=state.request,ir=intermediateRepresentations.get(prepared),metadataCodec=ir?sourceValueCodec(ir,options):createStandardValueCodec(options.valueCodec??options.runtime?.valueCodec),finish=(outcome:SourceExecutionOutcome)=>{
  const configuration=options.runtime?.machine?.current()??state.configuration?.current();
  if(configuration){outcome.configuration={schema:'pollyaxis.configuration-observation/1',reference:configuration.reference,digest:configuration.digest,representation:'complete'};try{outcome.configuration.data=encodeExecutionMetadata(configuration.data,metadataCodec,'$.configuration.data');}catch(error){outcome.configuration.representation='unavailable';outcome.configuration.reason=error instanceof Error?error.message:String(error);}}
  try{const observations=options.runtime?.observations?.();if(observations!==undefined)outcome.observations={...(own(outcome.observations)?outcome.observations:{}),runtime:encodeExecutionMetadata(observations,metadataCodec,'$.observations.runtime')};}catch(error){outcome.observations={...(own(outcome.observations)?outcome.observations:{}),runtime:{schema:'pollyaxis.unavailable-observation/1',status:'unresolved',reason:error instanceof Error?error.message:String(error)}};}
  try{outcome.diagnostics=encodeExecutionMetadata(outcome.diagnostics,metadataCodec,'$.diagnostics') as Diagnostic[];}catch(error){outcome.diagnostics=outcome.diagnostics.map(item=>({...item,obligations:[],evidence:[],capability:{kind:'observation-representation',detail:error instanceof Error?error.message:String(error)}}));}
  if(mechanisms.length)outcome.observations={...(own(outcome.observations)?outcome.observations:{}),mechanisms:mechanisms.map((item,index)=>{
   try{return encodeExecutionMetadata(item,metadataCodec,`$.observations.mechanisms[${index}]`);}
   catch(error){return {origin:item.origin,route:item.route,source:item.source,sourceDigest:item.sourceDigest,span:item.span,scope:item.scope,arguments:item.arguments,observation:item.observation,conditionPath:item.conditionPath,failure:{status:item.failure.status,reason:item.failure.reason},representation:'unavailable',reason:error instanceof Error?error.message:String(error)};}
  })};
  outcome.runtimeObligations=[...state.runtimeChecks.values()];
  if(state.cancelled)outcome.cancellation={requested:true,reason:state.cancelReason,externalOutcome:state.pendingExternal?'unresolved':state.calls.length?'resolved':'none'};return frozen(outcome);
 };
 let entry:PreparedSourceEntry|undefined;
 try{
  if(!ir&&!failedPreparations.has(prepared))return finish(failOutcome(prepared,request,options,'invalid','Prepared source does not carry authentic native IR','E_EXEC_IR'));
  if(ir&&(ir.evaluator.graph.resolve!==ir.resolve||fingerprint(ir.evaluator)!==ir.fingerprint))return finish(failOutcome(prepared,request,options,'invalid','Checked source, operators, bindings, signatures or dependencies changed after IR admission','E_EXEC_STALE'));
  if(request.profile!==prepared.profile||request.normativeSpecification!==prepared.normativeSpecification)return finish(failOutcome(prepared,request,options,'invalid','Requested source profile or normative specification differs from the prepared source','E_EXEC_PROFILE'));
  if(!same(request.sourceDigests,prepared.sourceDigests)||!same(request.interfaceDigests,prepared.interfaceDigests))return finish(failOutcome(prepared,request,options,'invalid','Source or interface digest lock does not match exact prepared inputs','E_EXEC_LOCK'));
  if(!same(request.providerProfiles??{},options.providerProfiles??options.runtime?.providerProfiles??{})||!same(request.trustProfile??null,options.trustProfile??options.runtime?.trustProfile??null)||!same([...(request.providerTrust??[])].sort(),[...(options.allowedTrust??options.runtime?.allowedTrust??[])].sort()))return finish(failOutcome(prepared,request,options,'invalid','Requested provider or trust profile differs from independent host authority','E_EXEC_TRUST'));
  if(!ir||ir.admission!=='prepared'){
   const admission=ir?.admission??prepared.status;
   const status=admission==='invalid'?'invalid':admission==='engine-failure'?'engine-failure':'unresolved';
   const outcome=failOutcome(prepared,request,options,status,status==='engine-failure'?'Source preparation encountered a mechanism failure':'The complete checked source has outstanding admission obligations','E_EXEC_ADMISSION');
   const blockers=ir?.diagnostics??prepared.diagnostics,admissionFailure=outcome.diagnostics[0];
   for(const blocker of blockers)linkCause(admissionFailure,blocker);
   admissionFailure.obligations=[
    ...prepared.admissionObligations.filter(o=>['invalid','unresolved','later-task'].includes(o.status)).map(o=>{
     const original=prepared.mathematics.static.obligations.find(x=>x.id===o.id);
     return original?{...original,...o}:o;
    }),
    ...blockers.flatMap(d=>d.obligations)
   ];
   outcome.diagnostics=[...blockers,admissionFailure];
   return finish(outcome);
  }
  const matches=ir.entries.filter(value=>request.entry?value.origin===request.entry||value.name===request.entry||ir.evaluator.graph.symbols.get(value.origin)?.name===request.entry:value.declared);
  if(request.entry&&!matches.length){const dependency=dependencyEntry(request.entry,ir.evaluator);if(dependency)matches.push(dependency);}
  const library=!matches.length&&!ir.sites.size&&!request.entry&&!request.arguments.length;
  if(library&&Object.keys(request.typeArguments??{}).length)return finish(failOutcome(prepared,request,options,'invalid','A library request has no callable generic arguments','E_EXEC_ENTRY'));
  if(!library&&matches.length!==1)return finish(failOutcome(prepared,request,options,'invalid',matches.length?'An explicit unambiguous entry is required':'Selected entry is unavailable in the checked source','E_EXEC_ENTRY'));
  entry=matches[0];
  const observed=request.observation??'complete';
  const observeExact=typeof observed==='object'&&observed.kind==='approximation';
  if(typeof observed==='object'&&observed.kind==='prefix'){
   const member=entry&&sourceRecursionEntryOrigin(ir.evaluator.graph,prepared.mathematics.recursion,entry.origin);
   if(!member||!prepared.mathematics.recursion.groups.some(group=>group.status==='established'&&['productive-stream','productive-coalgebra'].includes(group.profile??'')&&group.memberOrigins.includes(member)))return finish(failOutcome(prepared,request,options,'unresolved','Selected entry has no admitted finite-prefix observation contract','E_EXEC_OBSERVATION',entry));
  }
  const approximationTarget=observeExact&&entry&&sourceRecursionApproximationTarget(ir.evaluator.graph,prepared.mathematics.recursion,entry.origin);
  if(observeExact&&!approximationTarget)return finish(failOutcome(prepared,request,options,'unresolved','Selected entry has no source matched approximation target','E_EXEC_OBSERVATION',entry));
  const codec=sourceValueCodec(ir,options,entry),args=request.arguments.map((argument,i)=>decodeWireValue(argument,codec,undefined,`$.arguments[${i}]`)),substitutions=entry?inferArguments(entry,args,request,ir.evaluator):new Map<string,TypeTerm>();
  state.configuration??=options.runtime?.machine??new NativeExecutionMachine(emptyConfiguration(),{scope:entry?.scope??'source-library',proof:{scope:entry?.scope??'source-library',assumptions:{},trusted:{},allowedRoots:new Set()},laws:{},checkers:{}},`source-request:${request.id}`);
  let invocation=0,pending:{origin:string;args:readonly NativeValue[];context:SourceRuntimeCall;fingerprint:string;index:number}|undefined;
  const activeDecisions=new Set<string>();
  const runtime:CheckedSourceRuntime={recordMechanismFailure:failure=>{mechanisms.push(failure);},entrySite:entry&&ir.sites.get(entry),entryScope:entry?.scope,discharge:(decision:CheckedRuntimeDecision)=>{
   const key=executionDigest([decision.contract,formulaKey(decision.proposition)]),procedure=decision.contract.procedure,binding=ir.procedures.find(candidate=>candidate.reference.origin===procedure.origin&&candidate.reference.revision===procedure.revision);
   const used:NativeValue[]=[];const record=(result:NativeEvaluation):NativeEvaluation=>{state.runtimeChecks.set(key,{ids:decision.obligations.map(obligation=>obligation.id),contract:{origin:decision.contract.origin,revision:decision.contract.revision},procedure,source:{id:decision.contract.protectedUse.source,sha256:decision.contract.protectedUse.sourceDigest,span:decision.contract.protectedUse.span},scope:decision.scope,proposition:formulaKey(decision.proposition),guard:formulaKey(decision.guard),status:result.status,result:result.value?.tag==='boolean'?result.value.value:undefined,arguments:used.map((value,index)=>encodeArgumentObservation(value,codec,`$.runtimeObligations.arguments[${index}]`)),reason:result.reason});return result;};
   if(activeDecisions.has(key))return record(nativeFailure('unresolved','Runtime decision recursively depends on its own protected condition'));activeDecisions.add(key);
   try{
    // An absent or erased map must not turn a decision on actual arguments
    // into an unchecked zero-argument call.
    if(!binding)return record(nativeFailure('unresolved','Runtime decision has no admitted procedure application'));
    {
     const application=binding.correspondence;
     if(!application||application.context.scope!==decision.scope)return record(nativeFailure('unresolved','Runtime procedure argument correspondence has no independently checked application proof'));
     const proof=verifyProof(application.nodes,application.target,runtimeProcedureApplicationGoal(decision.contract,binding),{...application.context,assumptions:{}});
     if(proof.category==='engine-failure')return record(nativeFailure('engine-failure',proof.reason??'Runtime argument correspondence checker failed','engine-failure'));
     if(proof.status!=='established'||proof.usedAssumptions.length)return record(nativeFailure(proof.status==='invalid'?'refuted':'unresolved',proof.reason??'Runtime argument correspondence was not established',proof.status==='invalid'?'invalidity':'unsupported'));
    }
    for(const argument of binding.arguments){const value=argument.kind==='argument'?decision.readArgument(argument.index):decision.readBinding(argument.origin);if(value.status!=='established'||!value.value)return record(value);used.push(value.value);}
    const source=ir.evaluator.graph.symbols.get(procedure.origin),sourceRevision=source&&ir.evaluator.graph.sources.find(candidate=>candidate.source===source.source)?.sourceSha256,signature=source&&ir.evaluator.staticResult.declarations.find(candidate=>candidate.origin===source.origin)?.type;let result:NativeEvaluation;
    if(source?.node){
     // A local procedure is identified by its declaration and revision. A
     // callback with the same lookup key cannot stand in for a stale source.
     if(sourceRevision!==procedure.revision||!['fn','predicate'].includes(source.node.kind)||binding.reference.scope!==source.scope.id)
      return record(nativeFailure('unresolved','Certified source decision has no matching declaration, scope and revision'));
     if(signature?.tag!=='callable'||signature.effects.length||signature.parameters.length!==used.length||signature.generics.length||signature.parameters.some((parameter,index)=>termKey(parameter)!==nativeValueType(used[index]))||!(signature.result.tag==='proposition'||termKey(signature.result)===`@${standardOrigin('Core','Boolean')}`))return record(nativeFailure('refuted','Certified source procedure has a different exact pure Boolean signature','invalidity'));
     result=state.configuration!.withPrivateEvaluation(()=>ir.evaluator.invoke(procedure.origin,used,new Map(),runtime));
    }else{
     const callback=ir.callbacks[procedure.origin];
     if(!callback||callback.reference.origin!==procedure.origin||callback.reference.revision!==procedure.revision||!callback.consumerScopes.includes(decision.scope)||!same(binding.reference,callback.reference))
      return record(nativeFailure('unresolved','Certified decision procedure has no independently admitted exact source or callback implementation'));
     if(callback.parameterTypes.length!==used.length||callback.parameterTypes.some((type,index)=>type!==nativeValueType(used[index]))||callback.resultType!==`@${standardOrigin('Core','Boolean')}`)
      return record(nativeFailure('refuted','Runtime callback signature differs from the certified decision application','invalidity'));
     // Keep the observed arguments private and give both host functions the
     // same immutable snapshot, as in the native interface evaluator.
     const immutable=frozen(structuredClone(used));
     const required=state.configuration!.withPrivateEvaluation(()=>callback.requires(immutable,'complete'));
     if(required.status!=='established')return record({...required,obligations:[],usedInterfaces:[]});
     result=state.configuration!.withPrivateEvaluation(()=>callback.invoke(immutable));
    }
    result=resolvedNative(result);if(result.status==='established'&&result.value?.tag!=='boolean')return record(nativeFailure('engine-failure','Decision implementation did not return its exact Boolean result'));return record({...result,obligations:[...result.obligations,{origin:procedure.origin,revision:procedure.revision,scope:decision.scope,kind:'callback',arguments:used,observation:'complete',status:result.status==='established'&&result.value?.tag==='boolean'&&!result.value.value?'refuted':result.status,reason:result.reason}],usedInterfaces:[...result.usedInterfaces,{origin:procedure.origin,revision:procedure.revision,scope:decision.scope}]});
   }catch(error){return record(nativeFailure('engine-failure',error instanceof Error?error.message:String(error)));}finally{activeDecisions.delete(key);}
  },identity:`source-request:${request.id}`,callerScope:options.runtime?.scope,dimensions:options.runtime?.dimensions,cancelled:()=>state.cancelled,continuationPending:()=>pending!==undefined,observe:(value,observed)=>{const relation=options.relations&&relationRuntimeHandle(options.relations,value);return relation&&['complete','value','descriptor','shape',`Relations::${relation.category}`].includes(observed)?{status:'established'}:options.runtime?.observeValue?.(value,observed);},invoke:(origin,values,context)=>{
   const isExecution=['Relations','Changes','Files','Network','Console','Errors'].some(module=>origin.startsWith(`pollyaxis:${module}@${EXECUTION_REVISION}::`))&&typeof executionInterfaceAuthority(origin,ir.evaluator.environment)!=='string';
   if(!isExecution&&typeof nativeInterfaceAuthority(origin,ir.evaluator.environment)!=='string')return;
   if(!isExecution&&!options.runtime)return;
   const index=invocation++,occurrence=`${request.id}/call:${index}`,callFingerprint=executionDigest([origin,context.scope,context.node?.span,values,...(context.providerObservation?[context.providerObservation]:[])]),old=state.calls[index];
   if(old)return old.fingerprint===callFingerprint?old.result:nativeFailure('refuted','Native occurrence replay differs from its admitted source and exact arguments','invalidity');
   if(state.cancelled)return nativeFailure('unresolved','Cancellation was requested before the protected provider use');
   const call={...context,occurrence};
   let result:NativeEvaluation|undefined;
   if(origin===executionOrigin('Relations','create')){
    // A missing relation contract may never fall through to a provider.
    if(!isExecution||context.category!=='operation'||!context.effects.includes(executionOrigin('Relations','CreationEffect')))
     return nativeFailure('refuted','Creation requires its locked operation and declared effect','invalidity');
    result=options.relations&&options.runtime?.machine
     ?invokeRelationCreation(values,options.relations,ir.relations,options.runtime.machine,occurrence)
     :nativeFailure('unresolved','No complete-configuration relationship creation authority');
   }
   else if(options.relations&&[executionOrigin('Relations','solve'),executionOrigin('Relations','observe')].includes(origin))result=invokeRelationInterface(origin,values,options.relations);
   else result=options.runtime?.invoke?.(origin,values,call);
   if(result){state.calls[index]={fingerprint:callFingerprint,origin,occurrence,result};return result;}
   if(options.runtime?.invokeAsync){pending={origin,args:values,context:call,fingerprint:callFingerprint,index};return nativeFailure('unresolved','Native provider continuation is pending');}
   return nativeFailure('unresolved',isExecution?'No independent native runtime admits this execution interface':'No exact provider authority admits this external declaration');
  }};
  const max=options.maxContinuations??10000;
  for(let continuation=0;continuation<=max;continuation++){
   if(fingerprint(ir.evaluator)!==ir.fingerprint)return finish(failOutcome(prepared,request,options,'invalid','Checked source changed before a native continuation','E_EXEC_STALE',entry));
   if(state.cancelled){const outcome=baseOutcome(prepared,request,options,state.pendingExternal?'unresolved':'cancelled',state.pendingExternal?'Cancellation cannot establish the external outcome':state.cancelReason??'Execution request cancelled');return finish(outcome);}
   invocation=0;pending=undefined;mechanisms.length=0;
   const checked=ir.evaluator.checkSource(runtime);
   const executed=checked.status!=='established'?checked:entry?ir.evaluator.invoke(entry.origin,args,substitutions,runtime,typeof observed==='object'&&observed.kind==='approximation'?'complete':observed):checked;
   let result:NativeEvaluation=resolvedNative(executed===checked?executed:{...executed,obligations:[...checked.obligations,...executed.obligations],usedInterfaces:[...checked.usedInterfaces,...executed.usedInterfaces]});
   // An approximate answer cannot authorise its own source entry. Resolve every
   // ordinary precondition and obligation against the exact interpretation first.
   let approximation:unknown;
   if(approximationTarget&&observeExact&&result.status==='established'&&result.value&&!pending){
    const calculation=observeSourceRecursionApproximation(prepared.mathematics.recursion,approximationTarget,approximationInput(observed));
    if(calculation.approximation){
     const exact=calculation.approximation.certificate.target[approximationTarget];
     if(result.value.tag!=='rational'||exact.numerator!==result.value.numerator||exact.denominator!==result.value.denominator)return finish(failOutcome(prepared,request,options,'unresolved','The entry does not realise the certified exact target','E_EXEC_OBSERVATION',entry));
     approximation=encodeExecutionMetadata(calculation.approximation,codec);
    }
    result=resolvedNative({...calculation,usedInterfaces:[...result.usedInterfaces,...calculation.usedInterfaces],obligations:[...result.obligations,...calculation.obligations]});
   }
   let value:WireValue|undefined,encodingError:unknown;
   if(result.status==='established'&&result.value){try{value=encodeWireValue(result.value,codec);}catch(error){encodingError=error;}}
   if(pending){
    if(continuation===max)return finish(failOutcome(prepared,request,options,'unresolved','Native continuation resource limit was reached','E_EXEC_BUDGET',entry));
    const next=pending as {origin:string;args:readonly NativeValue[];context:SourceRuntimeCall;fingerprint:string;index:number};state.pendingExternal=true;state.pendingNative=next;
    try{
     const pendingOutcome=baseOutcome(prepared,request,options,'continuing','An admitted native provider invocation is pending');pendingOutcome.provenance.entry=entry?.origin;state.outcomes.push(finish(pendingOutcome));
     const invocationPromise=options.runtime!.invokeAsync!(next.origin,next.args,next.context);
     const cancelled=new Promise<{cancelled:true}>(resolve=>{state.cancelSignal=()=>resolve({cancelled:true});if(state.cancelled)state.cancelSignal();});
     const settled=await Promise.race([invocationPromise.then(completed=>({completed})),cancelled]);state.cancelSignal=undefined;
     if('cancelled' in settled){void invocationPromise.then(completed=>{if(completed){state.calls[next.index]={fingerprint:next.fingerprint,origin:next.origin,occurrence:next.context.occurrence,result:completed};state.pendingExternal=completed.status==='unresolved';const retained=baseOutcome(prepared,request,options,completed.status==='engine-failure'?'engine-failure':state.pendingExternal?'unresolved':'cancelled',completed.reason??'Provider settled after cancellation request');state.outcomes.push(finish(retained));}},error=>{const retained=failOutcome(prepared,request,options,'engine-failure',String(error),'E_EXEC_PROVIDER_ENGINE',entry);state.outcomes.push(finish(retained));});return finish(failOutcome(prepared,request,options,'unresolved','Cancellation was requested while the external outcome remained unknown','E_EXEC_CANCEL_EXTERNAL',entry));}
     const completed=settled.completed;if(!completed){state.pendingExternal=false;return finish(failOutcome(prepared,request,options,'unresolved','No admitted asynchronous provider accepts the exact execution interface','E_EXEC_PROVIDER',entry));}state.calls[next.index]={fingerprint:next.fingerprint,origin:next.origin,occurrence:next.context.occurrence,result:completed};state.pendingExternal=completed.status==='unresolved';if(!state.pendingExternal)state.pendingNative=undefined;
    }catch(error){return finish(failOutcome(prepared,request,options,'engine-failure',error instanceof Error?error.message:String(error),'E_EXEC_PROVIDER_ENGINE',entry));}
    continue;
   }
   if(encodingError)throw encodingError;
   let status:SourceExecutionStatus=result.status==='engine-failure'?'engine-failure':result.status==='refuted'?'invalid':result.completion==='finite-prefix'||result.completion==='partial-bottom'?'continuing':result.status==='unresolved'?'unresolved':result.value?.tag==='result'&&result.value.variant==='Error'?'application-failure':'completed';
   if(result.status==='established'&&!result.value&&result.completion!=='partial-bottom')status='unresolved';
   const outcome=baseOutcome(prepared,request,options,status,result.reason);outcome.provenance.entry=entry?.origin;outcome.provenance.typeArguments=Object.fromEntries([...substitutions].map(([origin,type])=>[origin,termKey(type)]));outcome.provenance.usedInterfaces=result.usedInterfaces;outcome.value=library?undefined:value;outcome.completion=library&&status==='completed'?'library':result.completion??(status==='completed'||status==='application-failure'?'returned':undefined);outcome.obligations=result.obligations.map(obligation=>({...obligation,arguments:obligation.arguments.map((argument,index)=>encodeArgumentObservation(argument,codec,`$.obligations.arguments[${index}]`))}));
   if(status==='completed'&&approximation)outcome.observations=approximation;
   if(options.relations&&result.value){const handle=relationRuntimeHandle(options.relations,result.value);if(handle?.category==='QueryResult'||handle?.category==='Observation'){const observed=handle.category==='QueryResult'?readRelationResult(options.relations,result.value):readRelationObservation(options.relations,result.value);outcome.observations={schema:'pollyaxis.relation-observation/1',type:nativeValueType(result.value),origin:result.value.tag==='opaque'?result.value.origin:undefined,status:observed.status,content:encodeExecutionMetadata(observed.value,codec,'$.observations.content')};}}
   const cause=conditionDiagnostic(result);
   if(cause&&(status==='invalid'||status==='unresolved')){
    const report=diagnostic(entry?.source??'source-library',entry?.span??zero,status==='invalid'?'E_EXEC_REFUTED':'E_EXEC_UNRESOLVED','execution',status==='invalid'?'established-invalidity':'unresolved',result.reason??cause.message);
    linkCause(report,cause);
    outcome.diagnostics=[cause,report];
   }else if(status==='invalid'||status==='unresolved'||status==='engine-failure')outcome.diagnostics=[diagnostic(entry?.source??'source-library',entry?.span??zero,status==='invalid'?'E_EXEC_INVALID':status==='engine-failure'?'E_EXEC_ENGINE':'E_EXEC_UNRESOLVED',status==='engine-failure'?'engine':'execution',status==='invalid'?'established-invalidity':status==='engine-failure'?'engine-failure':'unresolved',result.reason??'Requested native observation was not established')];
   return finish(outcome);
  }
  return finish(failOutcome(prepared,request,options,'unresolved','Native continuation budget exhausted','E_EXEC_BUDGET',entry));
 }catch(error){const wire=error instanceof WireCodecError,status=wire?error.category==='unsupported'?'unresolved':'invalid':'engine-failure';return finish(failOutcome(prepared,request,options,status,error instanceof Error?error.message:String(error),wire?error.code:'E_EXEC_ENGINE',entry));}
}
export function createSourceExecutionSession(prepared:PreparedSourceExecution,options:SourceExecutionOptions={}):SourceExecutionSession {
 const requests=new Map<string,RequestState>();let closed=false;
 const runState=async(state:RequestState)=>{state.running=true;const outcome=await execute(prepared,state,options);state.running=false;state.finished=outcome.status!=='continuing';state.outcomes.push(outcome);return outcome;};
 return Object.freeze({
  run:async(input:SourceExecutionRequest)=>{let request:SourceExecutionRequest;try{request=parseSourceExecutionRequest(input);}catch(error){const fallback={id:own(input)&&typeof input.id==='string'?input.id:'invalid-request',profile:prepared.profile,normativeSpecification:prepared.normativeSpecification,sourceDigests:{},interfaceDigests:{},arguments:[]};return failOutcome(prepared,fallback,options,'invalid',error instanceof Error?error.message:String(error),'E_EXEC_REQUEST');}
   if(closed)return failOutcome(prepared,request,options,'invalid','Session is closed','E_EXEC_SESSION');if(requests.has(request.id))return failOutcome(prepared,request,options,'invalid','Request identity has already been used in this session','E_EXEC_REQUEST_ID');
   const state:RequestState={request:frozen(request),calls:[],cancelled:false,finished:false,running:false,outcomes:[],pendingExternal:false,runtimeChecks:new Map()};requests.set(request.id,state);return runState(state);},
  cancel:(id:string,reason?:string)=>{const state=requests.get(id);if(!state)return {status:'absent' as const,id,reason};if(state.finished)return {status:'completed' as const,id,reason};state.cancelled=true;state.cancelReason=reason;options.runtime?.cancel?.(id,reason);state.cancelSignal?.();return {status:'accepted' as const,id,reason};},
  observe:(id?:string)=>Object.freeze([...requests].filter(([key])=>id===undefined||id===key).flatMap(([,state])=>state.outcomes)),
  requestObservation:async(id:string,requested:SourceObservation)=>{const state=requests.get(id);if(!state)return failOutcome(prepared,{id,profile:prepared.profile,normativeSpecification:prepared.normativeSpecification,sourceDigests:{},interfaceDigests:{},arguments:[]},options,'invalid','No request with this identity exists','E_EXEC_REQUEST_ID');if(state.running)return failOutcome(prepared,state.request,options,'unresolved','An observation is already in progress for this request','E_EXEC_PENDING');if(state.finished&&!state.pendingNative)return failOutcome(prepared,state.request,options,'invalid','Completed request has no continuing observation interface','E_EXEC_COMPLETED');try{state.request=frozen({...state.request,observation:observation(requested)});}catch(error){return failOutcome(prepared,state.request,options,'invalid',error instanceof Error?error.message:String(error),'E_EXEC_OBSERVATION');}
   if(state.pendingNative){const pending=state.pendingNative,ir=intermediateRepresentations.get(prepared);if(!ir||fingerprint(ir.evaluator)!==ir.fingerprint)return failOutcome(prepared,state.request,options,'invalid','Checked source changed before provider outcome observation','E_EXEC_STALE');if(!options.runtime?.observeAsync)return failOutcome(prepared,state.request,options,'unresolved','The exact provider supplies no continuing outcome observation','E_EXEC_PROVIDER_OBSERVATION');state.running=true;
    try{const observed=await options.runtime.observeAsync(pending.origin,pending.args,pending.context);if(!observed)return failOutcome(prepared,state.request,options,'unresolved','No provider observation contract accepts this original occurrence','E_EXEC_PROVIDER_OBSERVATION');state.calls[pending.index]={fingerprint:pending.fingerprint,origin:pending.origin,occurrence:pending.context.occurrence,result:observed};state.pendingExternal=observed.status==='unresolved';if(!state.pendingExternal)state.pendingNative=undefined;}catch(error){return failOutcome(prepared,state.request,options,'engine-failure',error instanceof Error?error.message:String(error),'E_EXEC_PROVIDER_ENGINE');}finally{state.running=false;}
   }
   state.finished=false;return runState(state);},
  close:()=>{closed=true;const pending=[...requests].filter(([,state])=>!state.finished).map(([id,state])=>{state.cancelled=true;state.cancelReason='Session closed';options.runtime?.cancel?.(id,state.cancelReason);state.cancelSignal?.();if(!state.running){const outcome=baseOutcome(prepared,state.request,options,state.pendingExternal?'unresolved':'cancelled',state.pendingExternal?'External effect outcome remains unresolved at session closure':'Session closed');outcome.cancellation={requested:true,reason:state.cancelReason,externalOutcome:state.pendingExternal?'unresolved':state.calls.length?'resolved':'none'};state.outcomes.push(frozen(outcome));state.finished=true;}return id;});return {status:'closed' as const,pending:Object.freeze(pending)};}
 });
}
export async function runSourceExecution(prepared:PreparedSourceExecution,request:SourceExecutionRequest,options:SourceExecutionOptions={}):Promise<SourceExecutionOutcome> {return createSourceExecutionSession(prepared,options).run(request);}
