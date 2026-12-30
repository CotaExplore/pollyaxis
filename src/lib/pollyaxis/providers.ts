/** Appendix H/J.7 provider boundary. External attempts are committed observations
 * before a provider runs. A later observation reconciles that same attempt; no
 * failed local proposal erases an attempt, retries it, or claims remote atomicity. */
import {randomUUID} from 'node:crypto';
import {executionOrigin,EXECUTION_REVISION} from './execution-interfaces.ts';
import {STANDARD_REVISION,standardOrigin,type NativeReference,type NativeValue} from './interfaces.ts';
import {formulaEqual,validateFormula,type Formula} from './propositions.ts';
import {validateDemand,type DemandProvider} from './observation-demand.ts';
import {verifyProviderEquationWitness,validateProviderEquationDomains,type ProviderEquationWitness} from './provider-observation-equations.ts';
import {NativeExecutionMachine,executionDigest,executionEstablished,executionFailure,executionFreeze,executionIdentityKind,executionLawApplicable,executionReferenceKey,isExecutionLaw,sameExecutionReference,validExecutionReference,validateExecutionValue,type CompleteConfiguration,type ConfigurationData,type ExecutionConsumer,type ExecutionLaw,type ExecutionLawDescription,type ExecutionResult,type PreparedIdentity,type ResourceUse,type RuntimePermission,type RuntimeResource,type RuntimeOccurrence} from './execution.ts';

export type ProviderResourceRequirement={argument:number;capability:string;amount:string;consume?:boolean;reservation:'none'|'until-known'|'until-confirmed'|'retained'};
export type ProviderCreatedResource={key:string;type:string;permissions:readonly {capability:string;algebra:RuntimePermission['algebra'];amount:string}[]};
export type ProviderContractDescription={reference:NativeReference;sourceDigest:string;consumerScopes:readonly string[];operation:NativeReference;implementation:NativeReference;argumentTypes:readonly string[];resultType:string;resources:readonly ProviderResourceRequirement[];fixedResources?:readonly (ResourceUse&{reservation:ProviderResourceRequirement['reservation']})[];creates?:readonly ProviderCreatedResource[];protocol:'observable-attempt'|'atomic-external'|'pure';sourceDeclaration?:{origin:string;sourceDigest:string;providerEntry:string;category:'fn'|'operation'};observationDemand?:DemandProvider;cancellation:'before-attempt-only'|'request-after-attempt';statement:Formula};
export type ProviderRequest={occurrence:string;operation:NativeReference;arguments:readonly NativeValue[];resources:Readonly<Record<number,NativeReference>>};
/** A partial observation is data at its named projection, never a fabricated
 * complete argument. No callback can use this record to demand another field. */
export type ProviderObservationData={kind:'value';value:NativeValue}|{kind:'descriptor';type:string}|{kind:'constructor';origin:string};
export type ProviderObservationCall={demand:DemandProvider;equationWitness?:ProviderEquationWitness;route:number;resultObservation:string;argumentTypes:readonly string[];resultType:string;observations:readonly {argument:number;observation:string;data:ProviderObservationData}[]};
export type ProviderObservationRequest=ProviderObservationCall&{occurrence:string;operation:NativeReference;sourceDeclaration:NonNullable<ProviderContractDescription['sourceDeclaration']>};
export type ProviderResponse={status:'confirmed'|'rejected'|'unknown';value?:NativeValue;reason?:string;created?:readonly {key:string;state:NativeValue}[];resourceResult?:{key:string;wrapper:'plain'|'ok';errorType?:string};updates?:readonly {reference:NativeReference;state?:NativeValue;valid?:boolean}[];committedExtent?:bigint;durability?:string;observations?:Readonly<Record<string,NativeValue>>};
export type ProviderImplementation={reference:NativeReference;sourceDigest:string;checkRequest:(request:ProviderRequest,configuration:CompleteConfiguration)=>ExecutionResult<boolean>;invoke:(request:ProviderRequest,signal:AbortSignal)=>ProviderResponse|Promise<ProviderResponse>;observe?:(request:ProviderRequest,signal:AbortSignal)=>ProviderResponse|Promise<ProviderResponse>;checkObservationRequest?:(request:ProviderObservationRequest,configuration:CompleteConfiguration)=>ExecutionResult<boolean>;invokeObservation?:(request:ProviderObservationRequest,signal:AbortSignal)=>ProviderResponse|Promise<ProviderResponse>};
export type ProviderContract=ProviderContractDescription&{key:string;law:ExecutionLaw};
export type ProviderOutcome={occurrence:string;attempt?:NativeReference;status:'confirmed'|'rejected'|'unknown'|'cancelled';value?:NativeValue;reason?:string;committedExtent?:bigint;durability?:string;observations?:Readonly<Record<string,NativeValue>>;configuration:NativeReference;attemptObserved:boolean};
export type PreparedProviderAttempt={identity:string;request:ProviderRequest;contract:ProviderContract};
type Reservation={before:RuntimePermission;reserved:RuntimePermission;policies:ProviderResourceRequirement['reservation'][]};
type AttemptState={machine:NativeExecutionMachine;contract:ProviderContract;request:ProviderRequest;identity:PreparedIdentity;phase:'prepared'|'cancelled'|'outcome-unknown'|'confirmed'|'rejected';controller:AbortController;reservations:readonly Reservation[];uses:readonly ResourceUse[];result?:ProviderOutcome;pendingResponse?:ProviderResponse;running?:Promise<ExecutionResult<ProviderOutcome>>;observation:number;lastProbe?:string;cancelRequested:boolean};
const contracts=new WeakMap<ProviderContract,{implementation:ProviderImplementation;consumer:ExecutionConsumer;invoke:ProviderImplementation['invoke'];observe:ProviderImplementation['observe'];check:ProviderImplementation['checkRequest'];checkObservation:ProviderImplementation['checkObservationRequest'];invokeObservation:ProviderImplementation['invokeObservation']}>();
const attempts=new WeakMap<PreparedProviderAttempt,AttemptState>();
const machineAttempts=new WeakMap<NativeExecutionMachine,Map<string,PreparedProviderAttempt>>();
const nonempty=(x:unknown):x is string=>typeof x==='string'&&x.length>0;
const canonicalQuantity=(x:unknown,positive=false):x is string=>{
 if(typeof x!=='string'||!/^(0|[1-9][0-9]*)(\/[1-9][0-9]*)?$/.test(x))return false;
 const [numerator,denominator='1']=x.split('/'),n=BigInt(numerator),d=BigInt(denominator);let a=n,b=d;while(b)[a,b]=[b,a%b];
 return (!positive||n>0n)&&a===1n&&(!x.includes('/')||d!==1n);
};
const reservationMode=(x:unknown)=>['none','until-known','until-confirmed','retained'].includes(x as string);
const failAs=<T>(r:ExecutionResult<unknown>):ExecutionResult<T>=>({status:r.status,reason:r.reason,obligations:r.obligations});
const statePayload=(request:ProviderRequest,response?:ProviderResponse):NativeValue=>({tag:'text',value:executionDigest({request,response})});
const purpose=(name:string,scope:string):NativeReference=>({origin:`pollyaxis.provider::${name}`,revision:'1',scope});
/** Form the whole independently supplied family before choosing a route. */
export function validateProviderObservationDemand(demand:DemandProvider,arity:number):string|undefined {
 if(!demand||!nonempty(demand.origin)||!nonempty(demand.scope)||!nonempty(demand.revision)||!nonempty(demand.providerEntry)||!Array.isArray(demand.routes))return 'Pure provider observation demand lacks its exact declaration, scope, revision or entry';
 if(demand.parameters&&(!Array.isArray(demand.parameters)||demand.parameters.length!==arity||new Set(demand.parameters).size!==arity||!demand.parameters.every(nonempty)))return 'Pure provider parameter identities do not match its exact arity';
 const domainError=validateProviderEquationDomains(demand);if(domainError)return domainError;
 if(demand.equations!==undefined){
  if(!demand.equations||typeof demand.equations!=='object'||Array.isArray(demand.equations))return 'Malformed provider observation equations';
  for(const [name,equation] of Object.entries(demand.equations)){
   const error=validateDemand(equation);if(!nonempty(name)||error)return error??'Provider equation has an unnamed observation';
  }
 }
 for(const route of demand.routes){
  if(!route||route.sourceOrigin!==demand.origin||!nonempty(route.resultObservation)||route.scope!==undefined&&route.scope!==demand.scope||!Array.isArray(route.requires))return 'Pure provider route belongs to a different or unformed interface';
  for(const requests of [route.requires,route.guardRequests??[]])if(!Array.isArray(requests)||requests.some(r=>!r||!Number.isSafeInteger(r.argument)||r.argument<0||r.argument>=arity||!nonempty(r.observation)))return 'Pure provider route requests an unavailable argument position or observation';
  for(const conditions of [route.formation??[],route.preconditions??[],route.guard===undefined?[]:[route.guard]])if(!Array.isArray(conditions)||conditions.some(condition=>typeof condition==='string'?!nonempty(condition):!!validateFormula(condition)))return 'Pure provider route contains an unformed condition';
 }
 return;
}
export function completeProviderObservationArguments(call:ProviderObservationCall):NativeValue[]|undefined {
 const values:NativeValue[]=[];
 for(let argument=0;argument<call.argumentTypes.length;argument++){const observed=call.observations.find(item=>item.argument===argument&&item.observation==='complete');if(observed?.data.kind!=='value'||validateExecutionValue(observed.data.value,call.argumentTypes[argument]))return;values.push(observed.data.value);}
 return values;
}
function providerObservationLeaf(observation:string):string {
 if(observation.startsWith('field:'))return providerObservationLeaf(observation.split(':').slice(2).join(':')||'complete');
 if(observation.startsWith('payload:')){try{return providerObservationLeaf(JSON.parse(observation.slice(8)).observation??'complete');}catch{return '';}}
 return observation;
}
export function providerContractStatement(d:ProviderContractDescription):Formula {
 return {tag:'predicate',origin:'pollyaxis.provider::admitted-contract',revision:'1',scope:d.reference.scope,args:[{tag:'constant',origin:executionDigest(d),type:'pollyaxis.provider::ContractDescription',scope:d.reference.scope}]};
}
export function providerExecutionLawDescription(d:ProviderContractDescription,checker:NativeReference):ExecutionLawDescription {
 return {reference:d.reference,sourceDigest:d.sourceDigest,consumerScopes:d.consumerScopes,purpose:'provider',checker,statement:providerContractStatement(d)};
}
/** The provider implementation and its checking procedure are independent host
 * selections. Admission requires an already proven exact execution law. */
export function admitProviderContract(description:ProviderContractDescription,law:ExecutionLaw,implementations:Readonly<Record<string,ProviderImplementation>>,consumer:ExecutionConsumer):ExecutionResult<ProviderContract> {
 if(!description||!validExecutionReference(description.reference)||!validExecutionReference(description.operation)||!validExecutionReference(description.implementation)||!nonempty(description.sourceDigest)||!description.consumerScopes?.includes(consumer.scope)||!Array.isArray(description.argumentTypes)||!description.argumentTypes.every(nonempty)||!nonempty(description.resultType)||!Array.isArray(description.resources)||!['observable-attempt','atomic-external','pure'].includes(description.protocol)||!['before-attempt-only','request-after-attempt'].includes(description.cancellation))return executionFailure('invalid','Provider contract is not a formed exact scoped interface','provider-admission');
 if(!isExecutionLaw(law)||law.purpose!=='provider'||!sameExecutionReference(law.reference,description.reference)||law.sourceDigest!==description.sourceDigest||!formulaEqual(law.statement,providerContractStatement(description)))return executionFailure('unresolved','Provider contract is not the independently admitted source-matched law','provider-admission');
 const applicable=executionLawApplicable(law,consumer);if(applicable.status!=='established')return failAs(applicable);
 const implementation=implementations[executionReferenceKey(description.implementation)];
 if(!implementation||!sameExecutionReference(implementation.reference,description.implementation)||implementation.sourceDigest!==description.sourceDigest||typeof implementation.checkRequest!=='function'||typeof implementation.invoke!=='function')return executionFailure('unresolved','Exact implementation source and request checker are absent from independent consumer inputs','provider-admission');
 if(description.protocol==='pure'&&(description.resources.length||(description.fixedResources?.length??0)||(description.creates?.length??0)))return executionFailure('invalid','Pure provider contract cannot grant protected resource use or nominal creation','provider-admission');
 if(description.observationDemand){const malformed=validateProviderObservationDemand(description.observationDemand,description.argumentTypes.length);if(malformed||description.protocol!=='pure'||description.sourceDeclaration?.category!=='fn'||description.observationDemand.origin!==description.operation.origin||description.observationDemand.origin!==description.sourceDeclaration.origin||description.observationDemand.providerEntry!==description.sourceDeclaration.providerEntry||description.observationDemand.revision!==description.operation.revision||description.observationDemand.scope!==description.operation.scope)return executionFailure('invalid',malformed??'Observation-aware provider is not the exact pure source declaration','provider-admission');if(typeof implementation.checkObservationRequest!=='function'||typeof implementation.invokeObservation!=='function')return executionFailure('unresolved','Observation-aware provider lacks its independently admitted checking and invocation procedures','provider-admission');}
 const indices=new Set<number>();for(const requirement of description.resources){if(!requirement||!Number.isSafeInteger(requirement.argument)||requirement.argument<0||requirement.argument>=description.argumentTypes.length||indices.has(requirement.argument)||!nonempty(requirement.capability)||!canonicalQuantity(requirement.amount,true)||requirement.consume!==undefined&&typeof requirement.consume!=='boolean'||!reservationMode(requirement.reservation))return executionFailure('invalid','Provider resource binding is malformed or ambiguous','provider-admission');indices.add(requirement.argument);}
 if(description.fixedResources!==undefined&&(!Array.isArray(description.fixedResources)||description.fixedResources.some(use=>!use||!validExecutionReference(use.resource)||!nonempty(use.permission)||!nonempty(use.capability)||!canonicalQuantity(use.amount,true)||use.consume!==undefined&&typeof use.consume!=='boolean'||!reservationMode(use.reservation))))return executionFailure('invalid','Provider fixed resource profile is malformed','provider-admission');
 if(description.creates!==undefined&&!Array.isArray(description.creates))return executionFailure('invalid','Provider resource creation profile is malformed','provider-admission');
 const created=new Set<string>();for(const resource of description.creates??[]){if(!resource||!nonempty(resource.key)||created.has(resource.key)||!nonempty(resource.type)||!Array.isArray(resource.permissions)||resource.permissions.some((p:ProviderCreatedResource["permissions"][number])=>!p||!nonempty(p.capability)||!['persistent','exclusive','consumable','divisible'].includes(p.algebra)||!canonicalQuantity(p.amount)||p.algebra==='exclusive'&&p.amount!=='1'))return executionFailure('invalid','Provider resource creation profile is malformed','provider-admission');created.add(resource.key);}
 const contract=Object.freeze({...executionFreeze(description),key:executionDigest(description),law});contracts.set(contract,{implementation,consumer,invoke:implementation.invoke,observe:implementation.observe,check:implementation.checkRequest,checkObservation:implementation.checkObservationRequest,invokeObservation:implementation.invokeObservation});return executionEstablished(contract);
}
export const isProviderContract=(value:unknown):value is ProviderContract=>!!value&&typeof value==='object'&&contracts.has(value as ProviderContract);
export function providerApplicable(contract:ProviderContract,machine:NativeExecutionMachine):ExecutionResult<boolean> {
 const receipt=contracts.get(contract),consumer=machine.consumer();
 if(!receipt||receipt.consumer!==consumer||!contract.consumerScopes.includes(consumer.scope)||receipt.implementation.invoke!==receipt.invoke||receipt.implementation.observe!==receipt.observe||receipt.implementation.checkRequest!==receipt.check||receipt.implementation.checkObservationRequest!==receipt.checkObservation||receipt.implementation.invokeObservation!==receipt.invokeObservation||receipt.implementation.sourceDigest!==contract.sourceDigest||!validExecutionReference(receipt.implementation.reference)||!sameExecutionReference(receipt.implementation.reference,contract.implementation))return executionFailure('unresolved','Provider origin, source, consumer or admitted procedure changed','provider');
 if(!machine.current().data.conditions.some(r=>sameExecutionReference(r,contract.law.reference)))return executionFailure('unresolved','Provider law is not a governing condition of the current complete configuration','provider');
 return executionLawApplicable(contract.law,consumer);
}
function subtractAmount(a:string,b:string):string|undefined {
 const parse=(v:string):[bigint,bigint]|undefined=>{if(!/^(0|[1-9][0-9]*)(\/[1-9][0-9]*)?$/.test(v))return;const [n,d='1']=v.split('/');return [BigInt(n),BigInt(d)];};
 const x=parse(a),y=parse(b);if(!x||!y)return;let n=x[0]*y[1]-y[0]*x[1],d=x[1]*y[1];if(n<0n)return;let u=n,v=d;while(v)[u,v]=[v,u%v];n/=u;d/=u;return d===1n?String(n):`${n}/${d}`;
}
// Only the exact standard Files operations have the J.7 lifecycle contract.
// Custom operations retain the rules of their own admitted resource profiles.
function fileOperation(operation:NativeReference){
 if(operation.revision!==EXECUTION_REVISION)return;
 return (['open','read','write','close'] as const).find(name=>operation.origin===executionOrigin('Files',name));
}
function requestUses(contract:ProviderContract,request:ProviderRequest,configuration:CompleteConfiguration):ExecutionResult<{uses:readonly ResourceUse[];reservations:readonly Reservation[];resources:readonly RuntimeResource[]}> {
 const file=fileOperation(contract.operation);
 if(file&&file!=='open'&&!contract.resources.some(r=>r.argument===0))return executionFailure('invalid','Protected Files operation lacks an admitted resource binding for its File argument','provider-resources');
 const uses:(ResourceUse&{reservation:ProviderResourceRequirement['reservation']})[]=[];
 if(Object.keys(request.resources).length!==contract.resources.length)return executionFailure('invalid','Provider request has missing or extra resource argument bindings','provider-resources');
 for(const requirement of contract.resources){const reference=request.resources[requirement.argument],value=request.arguments[requirement.argument];
  if(!validExecutionReference(reference)||value?.tag!=='opaque'||value.origin!==reference.origin||value.scope!==reference.scope)return executionFailure('invalid','Resource argument does not retain its exact authorised origin','provider-resources');
  const resource=configuration.data.resources.find(r=>sameExecutionReference(r.reference,reference));
  const grants=resource?.permissions.filter(p=>p.valid&&p.capability===requirement.capability)??[];
  if(!resource?.valid||grants.length!==1)return executionFailure(grants.length>1?'invalid':'refuted','Required current resource capability is absent, invalid or ambiguous','provider-resources');
  uses.push({permission:grants[0].id,resource:reference,capability:requirement.capability,amount:requirement.amount,consume:requirement.consume,reservation:requirement.reservation});
 }
 uses.push(...(contract.fixedResources??[]));
 const grouped=new Map<string,{before:RuntimePermission;permission:RuntimePermission;policies:Reservation['policies']}>(),resources=configuration.data.resources.map(r=>({...r,permissions:r.permissions.map(p=>({...p}))}));
 for(const use of uses){const original=configuration.data.resources.find(r=>sameExecutionReference(r.reference,use.resource)),before=original?.permissions.find(p=>p.id===use.permission&&p.capability===use.capability),resource=resources.find(r=>sameExecutionReference(r.reference,use.resource)),permission=resource?.permissions.find(p=>p.id===use.permission&&p.capability===use.capability);
  if(!original?.valid||!before?.valid||!permission)return executionFailure('refuted','Provider fixed or selected permission is no longer valid','provider-resources');
  const group=grouped.get(before.id)??{before,permission,policies:[]};
  if(use.consume){const rest=subtractAmount(permission.amount,use.amount);if(rest===undefined)return executionFailure('refuted','Provider request consumes more than the admitted exact quantity','provider-resources');permission.amount=rest;if(rest==='0')permission.valid=false;}
  if(use.reservation!=='none')permission.valid=false;
  group.policies.push(use.reservation);grouped.set(before.id,group);
 }
 const reservations=[...grouped.values()].map(({before,permission,policies})=>({before,reserved:{...permission},policies}));
 return executionEstablished({uses:uses.map(({reservation:_reservation,...use})=>use),reservations,resources});
}
/** Private reservation. This publishes neither a resource nor an attempt. */
export function prepareProviderAttempt(machine:NativeExecutionMachine,contract:ProviderContract,request:ProviderRequest):ExecutionResult<PreparedProviderAttempt> {
 const applicable=providerApplicable(contract,machine);if(applicable.status!=='established')return failAs(applicable);
 if(contract.protocol!=='observable-attempt')return executionFailure('unresolved','This provider supplies no admitted common mechanism for atomic external and local commitment','provider-atomicity');
 if(!request||!nonempty(request.occurrence)||!validExecutionReference(request.operation)||!sameExecutionReference(request.operation,contract.operation)||!Array.isArray(request.arguments)||request.arguments.length!==contract.argumentTypes.length||request.arguments.some((value,i)=>validateExecutionValue(value,contract.argumentTypes[i]))||!request.resources||typeof request.resources!=='object')return executionFailure('invalid','Provider request differs from its exact admitted argument or operation descriptor','provider-request');
 let registry=machineAttempts.get(machine);if(!registry){registry=new Map();machineAttempts.set(machine,registry);}
 const old=registry.get(request.occurrence);if(old)return executionDigest(old.request)===executionDigest(request)&&old.contract===contract?executionEstablished(old):executionFailure('invalid','One external occurrence cannot be rebound to different arguments or provider authority','provider-request');
 request=executionFreeze(request);
 const uses=requestUses(contract,request,machine.current());if(uses.status!=='established')return failAs(uses);
 try {const checked=machine.withPrivateEvaluation(()=>contracts.get(contract)!.check(request,machine.current()));if(checked.status!=='established'||checked.value!==true||checked.obligations.some(o=>o.status!=='established'))return checked.status==='established'?executionFailure('invalid','Provider request checker did not establish its full contract','provider-request'):failAs(checked);}catch(error){return executionFailure('engine-failure',String(error),'provider-request');}
 const identity=machine.prepareIdentity(request.occurrence,executionIdentityKind('occurrence',contract.reference)),prepared=Object.freeze({identity:`pollyaxis.provider-preparation:${randomUUID()}`,request:executionFreeze(request),contract});
 attempts.set(prepared,{machine,contract,request:prepared.request,identity,phase:'prepared',controller:new AbortController(),uses:uses.value!.uses,reservations:uses.value!.reservations,observation:0,cancelRequested:false});registry.set(request.occurrence,prepared);return executionEstablished(prepared);
}
function commitData(state:AttemptState,operation:NativeReference,occurrence:string,after:ConfigurationData,uses:readonly ResourceUse[]=[],identities:readonly PreparedIdentity[]=[]):ExecutionResult<CompleteConfiguration> {
 const description={occurrence,operation,arguments:state.request.arguments,resourceUses:uses,creates:identities.map(i=>i.reference)};
 const prepared=state.machine.prepare(description,after,identities);return prepared.status==='established'?state.machine.commit(state.machine.assess(prepared.value!)):failAs(prepared);
}
function outcome(state:AttemptState,status:ProviderOutcome['status'],response?:ProviderResponse):ProviderOutcome {
 return executionFreeze({occurrence:state.request.occurrence,attempt:state.phase==='prepared'||state.phase==='cancelled'?undefined:state.identity.reference,status,value:response?.value,reason:response?.reason,committedExtent:response?.committedExtent,durability:response?.durability,observations:response?.observations,configuration:state.machine.current().reference,attemptObserved:state.phase!=='prepared'&&state.phase!=='cancelled'});
}
function startAttempt(state:AttemptState):ExecutionResult<boolean> {
 const applicable=providerApplicable(state.contract,state.machine);if(applicable.status!=='established')return failAs(applicable);
 const current=state.machine.current(),preparedUses=requestUses(state.contract,state.request,current);if(preparedUses.status!=='established')return failAs(preparedUses);
 try {const required=state.machine.withPrivateEvaluation(()=>contracts.get(state.contract)!.check(state.request,current));if(required.status!=='established'||required.value!==true||required.obligations.some(o=>o.status!=='established'))return required.status==='established'?executionFailure('invalid','Provider request preconditions were not revalidated'):failAs(required);}catch(error){return executionFailure('engine-failure',String(error),'provider-request');}
 const attempt:RuntimeOccurrence={reference:state.identity.reference,kind:state.contract.reference,exists:true,activity:'outcome-unknown',participation:[],terms:[],conditions:[state.contract.law.reference],state:statePayload(state.request)};
 const event={occurrence:state.request.occurrence,interface:state.request.operation,subject:state.identity.reference,payload:statePayload(state.request)};
 const after:ConfigurationData={...current.data,resources:preparedUses.value!.resources,occurrences:[...current.data.occurrences,attempt],observations:{events:[...current.data.observations.events,event],precedes:current.data.observations.precedes}};
 const committed=commitData(state,state.request.operation,state.request.occurrence,after,preparedUses.value!.uses,[state.identity]);
 if(committed.status!=='established')return failAs(committed);state.reservations=preparedUses.value!.reservations;state.uses=preparedUses.value!.uses;state.phase='outcome-unknown';return executionEstablished(true,committed.obligations);
}
function reconcile(state:AttemptState,response:ProviderResponse):ExecutionResult<ProviderOutcome> {
 if(!response||!['confirmed','rejected','unknown'].includes(response.status)||response.committedExtent!==undefined&&(typeof response.committedExtent!=='bigint'||response.committedExtent<0n)||response.durability!==undefined&&!nonempty(response.durability))return executionFailure('invalid','Provider returned an unformed outcome','provider-response');
 const applicable=providerApplicable(state.contract,state.machine);if(applicable.status!=='established')return failAs(applicable);
 if(state.phase!=='outcome-unknown')return executionFailure('invalid','Only the same unresolved observable attempt can be reconciled','provider-response');
 const current=state.machine.current(),record=current.data.occurrences.find(o=>sameExecutionReference(o.reference,state.identity.reference));
 if(!record||record.activity!=='outcome-unknown'||!sameExecutionReference(record.kind,state.contract.reference))return executionFailure('unresolved','Original observable attempt is not current under its provider contract','provider-response');
 const occurrence=`${state.request.occurrence}:observation:${state.observation+1}`,identities:PreparedIdentity[]=[],created:RuntimeResource[]=[],createdRefs=new Map<string,{reference:NativeReference;type:string}>();
 if(response.status!=='confirmed'&&((response.created?.length??0)>0||response.resourceResult))return executionFailure('invalid','An unconfirmed attempt cannot publish a claimed created resource','provider-response');
 for(const proposed of response.created??[]){const specification=state.contract.creates?.find(c=>c.key===proposed.key);if(!specification||createdRefs.has(proposed.key)||validateExecutionValue(proposed.state))return executionFailure('invalid','Provider resource output has no exact admitted creation profile','provider-response');
  const identity=state.machine.prepareIdentity(occurrence,executionIdentityKind('resource'));identities.push(identity);createdRefs.set(proposed.key,{reference:identity.reference,type:specification.type});
  created.push({reference:identity.reference,state:proposed.state,valid:true,permissions:specification.permissions.map((p,i)=>({...p,id:`${identity.reference.origin}:permission:${i}`,resource:identity.reference,valid:true}))});
 }
 let value=response.value;
 if(response.resourceResult){const binding=createdRefs.get(response.resourceResult.key);if(!binding)return executionFailure('invalid','Resource result does not name a resource created by this exact outcome','provider-response');const handle:NativeValue={tag:'opaque',type:binding.type,origin:binding.reference.origin,scope:binding.reference.scope};value=response.resourceResult.wrapper==='plain'?handle:{tag:'result',valueType:binding.type,errorType:response.resourceResult.errorType??'',variant:'Ok',value:handle};}
 if(response.status!=='unknown'&&(!value||validateExecutionValue(value,state.contract.resultType)))return executionFailure('invalid','Provider result differs from its admitted exact result descriptor','provider-response');
 if(value&&validateExecutionValue(value,state.contract.resultType))return executionFailure('invalid','Provider uncertainty carries a value outside its declared descriptor','provider-response');
 const file=fileOperation(state.contract.operation);
 if(file&&value&&value.tag!=='result')return executionFailure('invalid','A Files outcome must carry the declared Result variant, not an opaque descriptor','provider-response');
 const success=value?.tag==='result'&&value.variant==='Ok';
 if(file&&success&&response.status!=='confirmed')return executionFailure('invalid','An unconfirmed Files attempt cannot establish a successful result','provider-response');
 if(file==='read'&&value?.tag==='result'&&value.variant==='Ok'){
  // J.7 bounds the returned bytes even if the provider's checker admits the call.
  // Keep the attempt and any held permission if its result violates that bound.
  const requested=state.request.arguments[1];
  if(requested?.tag!=='natural'||value.value.tag!=='bytes'||BigInt(value.value.value.length)>requested.value)
   return executionFailure('invalid','Files read result exceeds or lacks the exact requested byte bound','provider-response');
 }
 if(file==='open'){
  // The result must be constructed from the creation in this very outcome.
  // An already bound opaque File has the right type but the wrong origin.
  if(success?response.resourceResult?.wrapper!=='ok'||response.value!==undefined:created.length>0)
   return executionFailure('invalid','Files open success requires a new File bound to this confirmed outcome','provider-response');
 }
 if(response.observations&&Object.values(response.observations).some(v=>validateExecutionValue(v)))return executionFailure('invalid','Provider observation payload is malformed','provider-response');
 const resources:RuntimeResource[]=current.data.resources.map(r=>({...r,permissions:r.permissions.map(p=>({...p}))}));
 for(const reserved of state.reservations){const release=reserved.policies.some(policy=>policy!=='none')&&reserved.policies.every(policy=>policy==='none'||policy==='until-known'&&response.status!=='unknown'||policy==='until-confirmed'&&response.status==='confirmed');if(!release)continue;
  const resource=resources.find(r=>sameExecutionReference(r.reference,reserved.reserved.resource)),permission=resource?.permissions.find(p=>p.id===reserved.reserved.id);
  if(!resource?.valid||!permission||executionDigest(permission)!==executionDigest(reserved.reserved))return executionFailure('unresolved','Reserved resource changed; remote observation cannot silently restore stale authority','provider-resources');
  permission.valid=reserved.before.valid&&permission.amount!=='0';
 }
 for(const update of response.updates??[]){if(!update||!validExecutionReference(update.reference)||!state.uses.some(u=>sameExecutionReference(u.resource,update.reference))||update.state!==undefined&&validateExecutionValue(update.state)||update.valid!==undefined&&typeof update.valid!=='boolean')return executionFailure('invalid','Provider tried to alter an unrelated or malformed resource','provider-response');const resource=resources.find(r=>sameExecutionReference(r.reference,update.reference));if(!resource)return executionFailure('unresolved','Updated resource is no longer in the complete configuration','provider-response');if(!resource.valid&&update.valid===true)return executionFailure('invalid','A late provider update cannot reopen a closed resource origin','provider-response');if(update.state!==undefined)resource.state=update.state;if(update.valid!==undefined){resource.valid=update.valid;if(!update.valid)resource.permissions=resource.permissions.map(p=>({...p,valid:false}));}}
 if(file==='close'&&success){
  const target=resources.find(r=>sameExecutionReference(r.reference,state.request.resources[0]));
  if(!target)return executionFailure('unresolved','Files close lost its exact resource before commitment','provider-response');
  // Invalidate in the same proposed result as the confirmed close observation.
  // All aliases keep their original reference, including its invalid use state.
  target.valid=false;
  target.permissions=target.permissions.map(p=>({...p,valid:false}));
 }
 resources.push(...created);
 const actualResponse={...response,value},event={occurrence,interface:purpose('outcome',state.machine.consumer().scope),subject:state.identity.reference,payload:statePayload(state.request,actualResponse)};
 const after:ConfigurationData={...current.data,resources,occurrences:current.data.occurrences.map(o=>o===record?{...o,activity:response.status==='unknown'?'outcome-unknown':response.status,state:statePayload(state.request,actualResponse)}:o),observations:{events:[...current.data.observations.events,event],precedes:[...current.data.observations.precedes,[state.lastProbe??state.request.occurrence,occurrence]]}};
 const committed=commitData(state,purpose('observe-outcome',state.machine.consumer().scope),occurrence,after,[],identities);if(committed.status!=='established')return failAs(committed);
 state.observation++;state.lastProbe=undefined;state.phase=response.status==='unknown'?'outcome-unknown':response.status;state.pendingResponse=undefined;state.result=outcome(state,response.status,actualResponse);return executionEstablished(state.result,committed.obligations);
}
/** Invoke at most once per identified external occurrence. Re-observing an
 * unknown attempt uses the separately admitted observer, never invoke again. */
export async function runProviderAttempt(machine:NativeExecutionMachine,prepared:PreparedProviderAttempt):Promise<ExecutionResult<ProviderOutcome>> {
 const state=attempts.get(prepared);if(!state||state.machine!==machine)return executionFailure('invalid','Provider preparation belongs to no authorised consumer','provider');
 if(state.running)return state.running;
 if(state.phase==='cancelled')return executionEstablished(state.result??outcome(state,'cancelled'));
 if(state.phase==='confirmed'||state.phase==='rejected')return executionEstablished(state.result!);
 if(state.phase==='outcome-unknown')return state.result?executionEstablished(state.result):executionFailure('unresolved','External attempt is already observed; use its admitted outcome observation','provider');
 const start=startAttempt(state);if(start.status!=='established')return failAs(start);
 const ready=providerApplicable(state.contract,machine);if(ready.status!=='established')return failAs(ready);
 const run=async():Promise<ExecutionResult<ProviderOutcome>>=>{
  let response:ProviderResponse;try{response=await contracts.get(state.contract)!.invoke(state.request,state.controller.signal);}catch(error){response={status:'unknown',reason:`Provider failure after observable attempt: ${error instanceof Error?error.message:String(error)}`};}
  state.pendingResponse=executionFreeze(response);return reconcile(state,state.pendingResponse);
 };
 state.running=run();try{return await state.running;}finally{state.running=undefined;}
}
export async function executePureProvider(machine:NativeExecutionMachine,contract:ProviderContract,request:ProviderRequest):Promise<ExecutionResult<ProviderOutcome>> {
 const applicable=providerApplicable(contract,machine);if(applicable.status!=='established')return failAs(applicable);
 if(contract.protocol!=='pure'||!request||!sameExecutionReference(request.operation,contract.operation)||request.arguments.length!==contract.argumentTypes.length||request.arguments.some((v,i)=>validateExecutionValue(v,contract.argumentTypes[i]))||Object.keys(request.resources).length)return executionFailure('invalid','Pure external call differs from its admitted effect-free interface','provider-purity');
 request=executionFreeze(request);
 const before=machine.current(),receipt=contracts.get(contract)!;
 return machine.withPrivateEvaluation(async()=>{try{
  const required=receipt.check(request,before);if(required.status!=='established'||required.value!==true||required.obligations.some(o=>o.status!=='established'))return required.status==='established'?executionFailure('invalid','Pure provider preconditions are not established','provider-purity'):failAs<ProviderOutcome>(required);
  const ready=providerApplicable(contract,machine);if(ready.status!=='established')return failAs<ProviderOutcome>(ready);
  const response=executionFreeze(await receipt.invoke(request,new AbortController().signal));
  const stillAdmitted=providerApplicable(contract,machine);if(stillAdmitted.status!=='established')return failAs<ProviderOutcome>(stillAdmitted);
  if(!response||!['confirmed','rejected','unknown'].includes(response.status))return executionFailure('invalid','Pure provider returned an unformed declared outcome','provider-purity');
  if(response.status==='unknown')return executionFailure('unresolved',response?.reason??'Pure provider did not establish a result','provider-purity');
  if(response.created?.length||response.updates?.length||response.resourceResult||!response.value||validateExecutionValue(response.value,contract.resultType))return executionFailure('invalid','Pure provider returned a resource change or differently typed result','provider-purity');
  return executionEstablished({occurrence:request.occurrence,status:response.status,value:executionFreeze(response.value),configuration:before.reference,attemptObserved:false,reason:response.reason});
 }catch(error){return executionFailure('engine-failure',String(error),'provider-purity');}});
}
// Re-evaluate concrete Boolean decisions at the provider boundary. Other
// predicates retain the source decision and independent provider checker.
function observedBoolean(formula:Formula,request:ProviderObservationRequest):boolean|undefined {
 if(formula.tag==='true'||formula.tag==='false')return formula.tag==='true';
 if(formula.tag==='not'){const result=observedBoolean(formula.arg,request);return result===undefined?undefined:!result;}
 if('left' in formula){
  const left=observedBoolean(formula.left,request),right=observedBoolean(formula.right,request);
  if(formula.tag==='and')return left===false||right===false?false:left===true&&right===true?true:undefined;
  const first=formula.tag==='implies'&&left!==undefined?!left:left;
  return first===true||right===true?true:first===false&&right===false?false:undefined;
 }
 if(formula.tag!=='predicate'||formula.origin!=='pollyaxis:Boolean-value'||formula.scope!=='pollyaxis:Core'||formula.revision!==STANDARD_REVISION||formula.args.length!==1)return;
 const term=formula.args[0];if(term.type!=='@'+standardOrigin('Core','Boolean'))return;
 if(term.tag==='literal'&&term.scope==='literal'&&typeof term.value==='boolean')return term.value;
 if(term.tag==='variable'){
  const index=request.demand.parameters?.indexOf(term.origin);
  const data=request.observations.find(o=>o.argument===index&&['Boolean','complete','value','proposition'].includes(o.observation))?.data;
  if(data?.kind==='value'&&data.value.tag==='boolean')return data.value.value;
 }
}
/** D.4.4: invoke an explicitly admitted pure provider on exactly one sufficient
 * route. The full family remains part of its law and cannot be rebound here. */
export async function executePureProviderObservation(machine:NativeExecutionMachine,contract:ProviderContract,request:ProviderObservationRequest):Promise<ExecutionResult<ProviderOutcome>> {
 const applicable=providerApplicable(contract,machine);if(applicable.status!=='established')return failAs(applicable);
 if(!request||contract.protocol!=='pure'||!contract.observationDemand||!contract.sourceDeclaration||contract.sourceDeclaration.category!=='fn'||!nonempty(request.occurrence)||!sameExecutionReference(request.operation,contract.operation)||executionDigest(request.sourceDeclaration)!==executionDigest(contract.sourceDeclaration)||executionDigest(request.demand)!==executionDigest(contract.observationDemand)||!Array.isArray(request.argumentTypes)||executionDigest(request.argumentTypes)!==executionDigest(contract.argumentTypes)||request.resultType!==contract.resultType)return executionFailure('invalid','Pure observation request differs from its independently admitted source, descriptors or complete demand family','provider-observation');
 if(!Number.isSafeInteger(request.route)||request.route<0)return executionFailure('invalid','Malformed provider observation route selection','provider-observation');
 const family=contract.observationDemand,symbolic=family.equations&&Object.hasOwn(family.equations,request.resultObservation);
 if(!!symbolic!==(request.equationWitness!==undefined))return executionFailure('invalid','Provider route and equation witness have different origins','provider-observation');
 // The equation law fixes the witness meaning. The local enumeration index
 // identifies the attempted route only and cannot grant a different observation.
 const checkedPlan=symbolic?verifyProviderEquationWitness(family,request.resultObservation,request.equationWitness):undefined;
 if(checkedPlan&&checkedPlan.status!=='established')return executionFailure(checkedPlan.status,checkedPlan.reason,'provider-observation');
 const route=checkedPlan?checkedPlan.plan.route:family.routes[request.route];
 if(!route||route.resultObservation!==request.resultObservation)return executionFailure('unresolved','No exact executable finite route is selected by the admitted observation family','provider-observation');
 const required=new Map([...route.requires,...route.guardRequests??[]].map(item=>[JSON.stringify([item.argument,item.observation]),item])),seen=new Set<string>();
 if(!Array.isArray(request.observations))return executionFailure('invalid','Pure provider observation payload is unformed','provider-observation');
 for(const observation of request.observations){
  const key=observation&&JSON.stringify([observation.argument,observation.observation]),data=observation?.data;
  if(!key||!required.has(key)||seen.has(key)||!data||!['value','descriptor','constructor'].includes(data.kind))return executionFailure('invalid','Provider observation is missing, duplicated or not admitted by the selected route','provider-observation');
  seen.add(key);
  const leaf=providerObservationLeaf(observation.observation);
  if(data.kind==='value'&&(validateExecutionValue(data.value)||['complete','value'].includes(observation.observation)&&validateExecutionValue(data.value,contract.argumentTypes[observation.argument])||['Boolean','proposition'].includes(leaf)&&data.value.tag!=='boolean'||leaf==='callable'&&data.value.tag!=='callable'||leaf==='identity'&&!['opaque','callable','equality'].includes(data.value.tag))||data.kind==='descriptor'&&(leaf!=='descriptor'||!nonempty(data.type)||observation.observation==='descriptor'&&data.type!==contract.argumentTypes[observation.argument])||data.kind==='constructor'&&(leaf!=='constructor-tag'||!nonempty(data.origin)))return executionFailure('invalid','Provider observation payload does not inhabit its admitted observation descriptor','provider-observation');
 }
 if(seen.size!==required.size)return executionFailure('invalid','The selected provider route has an unprovided required observation','provider-observation');
 if(checkedPlan){
  for(const condition of [...route.formation??[],route.guard,...route.preconditions??[]]){
   if(condition&&typeof condition!=='string'&&observedBoolean(condition,request)===false)return executionFailure('refuted','The selected equation witness contradicts the supplied Boolean observation','provider-observation');
  }
 }
 for(const test of checkedPlan?.plan.constructors??[]){
  const data=request.observations.find(item=>item.argument===test.argument&&item.observation==='constructor-tag')?.data;
  if(data?.kind!=='constructor')return executionFailure('invalid','Missing exact constructor tag for provider guard','provider-observation');
  const present=test.origins.includes(data.origin);
  if((test.complement?!present:present)!==test.when)return executionFailure('refuted','Inactive constructor guard for the selected provider witness','provider-observation');
 }
 const before=machine.current(),receipt=contracts.get(contract)!,frozen=executionFreeze(request);
 if(!receipt.checkObservation||!receipt.invokeObservation)return executionFailure('unresolved','No independent pure observation implementation is available','provider-observation');
 return machine.withPrivateEvaluation(async()=>{try{
  const checked=receipt.checkObservation!(frozen,before);if(checked.status!=='established'||checked.value!==true||checked.obligations.some(obligation=>obligation.status!=='established'))return checked.status==='established'?executionFailure('invalid','Pure provider observation preconditions are not established','provider-observation'):failAs<ProviderOutcome>(checked);
  const ready=providerApplicable(contract,machine);if(ready.status!=='established')return failAs<ProviderOutcome>(ready);
  const response=executionFreeze(await receipt.invokeObservation!(frozen,new AbortController().signal)),stillAdmitted=providerApplicable(contract,machine);if(stillAdmitted.status!=='established')return failAs<ProviderOutcome>(stillAdmitted);
  if(!response||!['confirmed','rejected','unknown'].includes(response.status))return executionFailure('invalid','Pure observation provider returned an unformed outcome','provider-observation');
  if(response.status==='unknown')return executionFailure('unresolved',response.reason??'Pure observation provider did not establish its requested result','provider-observation');
  if(response.created?.length||response.updates?.length||response.resourceResult||!response.value||validateExecutionValue(response.value,contract.resultType))return executionFailure('invalid','Pure observation provider returned a resource change or differently typed result','provider-observation');
  return executionEstablished({occurrence:request.occurrence,status:response.status,value:executionFreeze(response.value),configuration:before.reference,attemptObserved:false,reason:response.reason});
 }catch(error){return executionFailure('engine-failure',String(error),'provider-observation');}});
}
export async function executeProvider(machine:NativeExecutionMachine,contract:ProviderContract,request:ProviderRequest):Promise<ExecutionResult<ProviderOutcome>> {
 if(contract.protocol==='pure')return executePureProvider(machine,contract,request);
 const prepared=prepareProviderAttempt(machine,contract,request);return prepared.status==='established'?runProviderAttempt(machine,prepared.value!):failAs(prepared);
}
export async function observeProviderAttempt(machine:NativeExecutionMachine,prepared:PreparedProviderAttempt):Promise<ExecutionResult<ProviderOutcome>> {
 const state=attempts.get(prepared);if(!state||state.machine!==machine)return executionFailure('invalid','Outcome observation has no authenticated attempt','provider');
 if(state.running)return state.running;if(state.phase==='confirmed'||state.phase==='rejected'||state.phase==='cancelled')return executionEstablished(state.result!);
 if(state.phase!=='outcome-unknown')return executionFailure('invalid','No externally observed attempt exists','provider');
 const applicable=providerApplicable(state.contract,machine);if(applicable.status!=='established')return failAs(applicable);
 if(state.pendingResponse)return reconcile(state,state.pendingResponse);
 const observer=contracts.get(state.contract)!.observe;if(!observer)return executionFailure('unresolved','Provider supplies no admitted observation of this unknown remote outcome','provider');
 const probe=`${state.request.occurrence}:probe:${randomUUID()}`,before=machine.current(),event={occurrence:probe,interface:purpose('outcome-probe',machine.consumer().scope),subject:state.identity.reference,payload:statePayload(state.request)};
 const published=commitData(state,purpose('observe-attempt',machine.consumer().scope),probe,{...before.data,observations:{events:[...before.data.observations.events,event],precedes:[...before.data.observations.precedes,[state.request.occurrence,probe]]}});if(published.status!=='established')return failAs(published);state.lastProbe=probe;
 const stillApplicable=providerApplicable(state.contract,machine);if(stillApplicable.status!=='established')return failAs(stillApplicable);
 // H.6–H.7: a separately admitted observation retains the original occurrence,
 // but only a new cancellation may abort this observation.
 state.controller=new AbortController();
 const run=async()=>{let response:ProviderResponse;try{response=await observer(state.request,state.controller.signal);}catch(error){return executionFailure<ProviderOutcome>('engine-failure',String(error),'provider-observation');}state.pendingResponse=executionFreeze(response);return reconcile(state,state.pendingResponse);};
 state.running=run();try{return await state.running;}finally{state.running=undefined;}
}
export function cancelProviderAttempt(machine:NativeExecutionMachine,prepared:PreparedProviderAttempt,reason='Cancellation requested'):ExecutionResult<ProviderOutcome> {
 const state=attempts.get(prepared);if(!state||state.machine!==machine)return executionFailure('invalid','Cancellation has no authenticated request occurrence','cancellation');
 if(state.phase==='cancelled')return executionEstablished(state.result!);
 const current=machine.current(),beforeEffect=state.phase==='prepared',cancellation={occurrence:`${state.request.occurrence}:cancel:${current.data.cancellations.length}`,target:state.request.occurrence,state:beforeEffect?'accepted-before-effect' as const:state.contract.cancellation==='before-attempt-only'?'rejected' as const:'requested-after-irreversible-effect' as const,consequences:beforeEffect?[]:[`attempt:${state.identity.reference.origin}`,`outcome:${state.phase}`]};
 const after={...current.data,cancellations:[...current.data.cancellations,cancellation]},committed=commitData(state,purpose('cancel',machine.consumer().scope),cancellation.occurrence,after);if(committed.status!=='established')return failAs(committed);
 if(beforeEffect||state.contract.cancellation==='request-after-attempt')state.cancelRequested=true;
 if(beforeEffect){state.phase='cancelled';state.result={...outcome(state,'cancelled'),reason};return executionEstablished(state.result,committed.obligations);}
 if(state.contract.cancellation==='request-after-attempt')state.controller.abort(reason);
 return executionEstablished(executionFreeze(state.result?{...state.result,configuration:machine.current().reference}:{...outcome(state,'unknown'),reason}),committed.obligations);
}
export function providerAttempt(machine:NativeExecutionMachine,occurrence:string):PreparedProviderAttempt|undefined{return machineAttempts.get(machine)?.get(occurrence);}
export function providerAttemptOutcome(prepared:PreparedProviderAttempt):ProviderOutcome|undefined{return attempts.get(prepared)?.result;}
export function providerManifest(contract:ProviderContract):{reference:NativeReference;sourceDigest:string;operation:NativeReference;protocol:ProviderContractDescription['protocol']}|undefined{return isProviderContract(contract)?executionFreeze({reference:contract.reference,sourceDigest:contract.sourceDigest,operation:contract.operation,protocol:contract.protocol}):undefined;}
