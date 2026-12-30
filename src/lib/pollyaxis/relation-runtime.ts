/** Typed Appendix J.6 handles for the native source runner. Public handle copies
 * remain aliases. Their contents and authority live in the selected runtime. */
import {projectTerm} from './term-projection.ts';
import {randomUUID} from 'node:crypto';
import {executionInterfaceAuthority,executionOrigin,EXECUTION_REVISION} from './execution-interfaces.ts';
import type {NativeEvaluation,NativeReference,NativeValue} from './interfaces.ts';
import {isRelationDomain,isRelationSchema,relationFailure,relationFreeze,relationType,solveRelation,type RelationContext,type RelationQuery,type RelationQueryResult,type RelationResult,type RelationSchema} from './relations.ts';
import {validateDimensionalDatum} from './dimensions.ts';
import {ownsSourceRelation,type SourceRelationReport} from './source-relations.ts';
import {formulaEqual,type Formula} from './propositions.ts';
import {participationFacts,type ParticipationFacts} from './participation.ts';
import {executionReferenceKey,executionEstablished,executionFailure,type RuntimeOccurrence,executionDigest,executionLawApplicable,executionIdentityKind,isExecutionLaw,type ExecutionLaw,type CompleteConfiguration,isCompleteConfiguration,sameExecutionReference,type NativeExecutionMachine,type RuntimeParticipation,type RuntimeTerm} from './execution.ts';

export type RelationRuntime={tag:'relation-runtime';scope:string;identity:string};
type HandleCategory='Description'|'Bindings'|'Observations'|'QueryContract'|'QueryResult'|'Occurrence'|'Observation'|'CreationContract'|'CreationError';
type Slot={category:HandleCategory;carrier:string;target:string;value:unknown};
type RuntimeState={context:RelationContext;values:Map<string,Slot>;counter:number;observe?:RelationLiveObserver};
export type RelationLiveRequest={occurrence:NativeReference;schema:RelationSchema;observations:readonly string[];query:Omit<RelationQuery,'supplied'|'observations'>};
/** The selected complete-configuration runtime supplies this operation. Its
 * result must include its own admitted observation/effect outcome. */
export type RelationLiveObserver=(request:RelationLiveRequest)=>RelationResult<unknown>;
export type LiveRelationTermObservation={name:string;origin:string;type:string;status:'determined'|'underdetermined'|'inapplicable'|'unavailable'|'undefined'|'contradictory'|'unresolved';domain?:NativeReference;value?:NativeValue;identity?:NativeReference;condition?:NativeReference};
export type LiveRelationObservation={
 occurrence:NativeReference;kind:NativeReference;configuration:NativeReference;committedConfiguration:NativeReference;
 existence:boolean;activity:string;participation:readonly RuntimeParticipation[];participationStatus:'complete'|'unresolved'|'symbolic';participationDescription?:NativeValue;
 participationFacts:ParticipationFacts;
 satisfaction:'satisfied'|'unsatisfied'|'unresolved';
 justification:{law:NativeReference;schema:string;domains:readonly string[];startingDigest:string;event:string};
 terms:readonly LiveRelationTermObservation[];requested:readonly string[];query:RelationQueryResult;state?:NativeValue;
};
const runtimes=new WeakMap<RelationRuntime,RuntimeState>();
const nativeFailure=(reason:string,invalid=false):NativeEvaluation=>({status:invalid?'refuted':'unresolved',category:invalid?'invalidity':'unsupported',reason,obligations:[],usedInterfaces:[]});
const nativeReturned=(value:NativeValue):NativeEvaluation=>({status:'established',value,obligations:[],usedInterfaces:[]});

export function createRelationRuntime(context:RelationContext,options:{observe?:RelationLiveObserver}={}):RelationRuntime {
 const runtime=Object.freeze({tag:'relation-runtime' as const,scope:context.native.scope,identity:`pollyaxis.relation-runtime:${randomUUID()}`});
 runtimes.set(runtime,{context,values:new Map(),counter:0,observe:options.observe});return runtime;
}

const projectionPrefix='pollyaxis:live-projection/1:';
/** A consumer can restrict observation to one interpretation and exact
 * domains. Reusing the same domain reference for a different set is insufficient. */
export function liveProjectionStatement(schema:RelationSchema,domains:RelationQuery['domains']):Formula{
 return {tag:'atom',origin:projectionPrefix+executionDigest([schema.key,schema.fields.map(f=>[f.origin,domains[f.name].key])])};
}
function limitsValid(q:RelationLiveRequest['query']){
 return [q.maxAssignments,q.maxResults].every(n=>n===undefined||Number.isSafeInteger(n)&&n>=0);
}
/** Existential satisfiability of the admitted assignment problem. A rejected
 * uniqueness/emptiness claim can still supply satisfying witnesses. */
export function assignmentSatisfaction(q:RelationQueryResult):LiveRelationObservation['satisfaction']{
 if(q.status==='invalid'||q.status==='engine-failure')return 'unresolved';
 if(q.witnesses.length||q.search&&q.search.satisfying>0)return 'satisfied';
 if(q.outcome==='no-solution'||q.search?.exhaustive&&q.search.completeDomains&&q.search.satisfying===0)return 'unsatisfied';
 return 'unresolved';
}

/** Adapt the single complete-configuration identity system. The source query
 * names the starting snapshot; live observation then commits its declared event.
 * A missing projection is unresolved, never an empty participation set, an
 * absent occurrence, a null value or an empty satisfying-assignment relation.
 */
export function createExecutionRelationObserver(machine:NativeExecutionMachine,lawReference:NativeReference,context:RelationContext):RelationLiveObserver {
 return request=>{
  const before=machine.current();
  if(!isCompleteConfiguration(before)||!sameExecutionReference(request.query.scope,before.reference))return relationFailure('invalid','Live relation query names a stale or different complete configuration','live-query-scope');
  if(!isRelationSchema(request.schema)||!request.schema.consumerScopes.includes(context.native.scope))return relationFailure('invalid','Live observation has no formed relation description in its selected scope','live-schema');
  const retained=before.data.occurrences.find(o=>sameExecutionReference(o.reference,request.occurrence));
  if(!retained)return relationFailure('unresolved','The original occurrence has no available projection in the selected complete configuration','live-occurrence');
  if(!sameExecutionReference(retained.kind,request.schema.reference))return relationFailure('invalid','Occurrence kind differs from the selected source schema and revision','live-kind');
  const {domains,claim}=request.query;
  if(!limitsValid(request.query)||!['one','unique','collection','complete','none'].includes(claim)||
     !domains||Object.keys(domains).length!==request.schema.fields.length||
     !Array.isArray(request.observations)||new Set(request.observations).size!==request.observations.length||
     request.observations.some(n=>!request.schema.fields.some(f=>f.name===n)&&!request.schema.observations?.some(f=>f.name===n)))
   return relationFailure('invalid','Malformed live projection or query budget','live-query');
  const terms=new Map(retained.terms.map(term=>[term.origin,term]));
  for(const field of request.schema.fields){
   const term=terms.get(field.origin),domain=request.query.domains[field.name];
   if(!isRelationDomain(domain)||domain.type!==field.type||!domain.consumerScopes.includes(context.native.scope))return relationFailure('invalid','Live query domain differs from its exact declared term descriptor','live-domain',field.name);
   if(term&&(term.type!==field.type||!sameExecutionReference(term.domain,domain.reference)))return relationFailure('invalid','Live query does not name the term domain admitted by the current occurrence','live-domain',field.name);
  }
  const authority=machine.consumer().laws[executionReferenceKey(lawReference)]?.statement;
  if(authority?.tag==='atom'&&authority.origin.startsWith(projectionPrefix)&&
     !formulaEqual(authority,liveProjectionStatement(request.schema,domains)))
   return relationFailure('invalid','Observation law is bound to another interpretation or domain','live-projection');
  const occurrence=retained,actual=terms,supplied:Record<string,NativeValue>=Object.create(null),unavailable:string[]=[];
  const projected:LiveRelationTermObservation[]=request.schema.fields.map(field=>{
   const term:RuntimeTerm|undefined=actual.get(field.origin),base={name:field.name,origin:field.origin,type:field.type};
   if(!term){unavailable.push(field.name);return {...base,status:'unavailable'};}
   const retained={...base,domain:term.domain,...(term.identity?{identity:term.identity}:{}),...(term.condition?{condition:term.condition}:{})};
   if(!term.applicable){unavailable.push(field.name);return {...retained,status:'inapplicable'};}
   if(term.defined===false){unavailable.push(field.name);return {...retained,status:'undefined'};}
   if(term.value!==undefined)supplied[field.name]=term.value;
   return {...retained,status:'unresolved'};
  });
  let query!:RelationQueryResult;
  const observed=machine.observeOccurrence(request.occurrence,lawReference,()=>{
   query=unavailable.length?{status:'unresolved',outcome:'unresolved',claim:request.query.claim,target:request.schema.key,witnesses:[],observations:[],reason:'An assignment query requires an applicable interpretation for every declared quantity',obligations:unavailable.map(subject=>({role:'term-applicability',status:'unresolved',subject,reason:'This term is undefined, inapplicable or its projection is unavailable in the selected configuration'}))}:solveRelation(request.schema,{...request.query,supplied,observations:request.observations},context);
   if(query.status==='invalid'||query.status==='engine-failure')
    return executionFailure(query.status,query.reason??'Invalid projection','live-query');
   for(const [i,field] of request.schema.fields.entries()){
    if(projected[i].status==='unresolved')
     projected[i]={...projected[i],...projectTerm(query,field,context,supplied[field.name])};
   }
   return executionEstablished(true);
  });
  if(observed.status!=='established'||!observed.value)return {status:observed.status,reason:observed.reason,obligations:observed.obligations.map(o=>({role:o.role,status:o.status,reason:o.reason??'Live observation requirement is not established'}))};
  const justification={law:lawReference,schema:request.schema.key,domains:request.schema.fields.map(f=>domains[f.name].key),
   startingDigest:before.digest,event:machine.current().data.observations.events.at(-1)!.occurrence};
  const value:LiveRelationObservation=relationFreeze({participationFacts:participationFacts(occurrence),satisfaction:assignmentSatisfaction(query),justification,occurrence:occurrence.reference,kind:occurrence.kind,configuration:before.reference,committedConfiguration:machine.current().reference,existence:occurrence.exists,activity:occurrence.activity,participation:occurrence.participation,participationStatus:occurrence.participationStatus??'complete',...(occurrence.participationDescription===undefined?{}:{participationDescription:occurrence.participationDescription}),terms:projected,requested:request.observations,query,...(occurrence.state===undefined?{}:{state:occurrence.state})});
  return {status:'established',value,obligations:observed.obligations.map(o=>({role:o.role,status:o.status,reason:o.reason??'Live observation condition established'}))};
 };
}
function store(runtime:RelationRuntime,category:HandleCategory,carrier:string,target:string,value:unknown):RelationResult<NativeValue> {
 const state=runtimes.get(runtime);if(!state||state.context.native.scope!==runtime.scope)return relationFailure('invalid','Relation runtime is absent or its selected scope has changed','runtime-handle');
 if(typeof carrier!=='string'||!carrier||!target)return relationFailure('invalid','Relation handles require an exact generic descriptor and target','runtime-handle');
 const origin=`${runtime.identity}:${++state.counter}`;state.values.set(origin,{category,carrier,target,value});
 return {status:'established',value:Object.freeze({tag:'opaque',type:relationType(category,carrier),origin,scope:runtime.scope}),obligations:[]};
}
function lookup(runtime:RelationRuntime,value:NativeValue,category:HandleCategory):Slot|undefined {
 const state=runtimes.get(runtime);if(!state||value?.tag!=='opaque'||value.scope!==runtime.scope)return;
 const slot=state.values.get(value.origin);return slot?.category===category&&value.type===relationType(category,slot.carrier)?slot:undefined;
}
function schemaAllowed(runtime:RelationRuntime,schema:RelationSchema):RelationResult<true> {
 const state=runtimes.get(runtime);return !state||!isRelationSchema(schema)?relationFailure('invalid','Description is not a checked source relation schema','runtime-handle'):!schema.consumerScopes.includes(runtime.scope)?relationFailure('unresolved','Description is outside its admitted runtime scope','runtime-handle'):{status:'established',value:true,obligations:[]};
}
export function bindRelationDescription(runtime:RelationRuntime,schema:RelationSchema,carrier:string):RelationResult<NativeValue> {
 const allowed=schemaAllowed(runtime,schema);return allowed.status==='established'?store(runtime,'Description',carrier,schema.key,schema):{status:allowed.status,reason:allowed.reason,obligations:allowed.obligations};
}
export function bindRelationBindings(runtime:RelationRuntime,schema:RelationSchema,supplied:Readonly<Record<string,NativeValue>>,carrier:string):RelationResult<NativeValue> {
 const allowed=schemaAllowed(runtime,schema);if(allowed.status!=='established')return {status:allowed.status,reason:allowed.reason,obligations:allowed.obligations};
 if(!supplied||typeof supplied!=='object'||Array.isArray(supplied))return relationFailure('invalid','Supplied relation information must be a typed binding record','runtime-handle');
 for(const [name,value] of Object.entries(supplied)){const field=schema.fields.find(f=>f.name===name);if(!field)return relationFailure('invalid','Supplied relation information names an undeclared quantity','runtime-handle',name);const error=validateDimensionalDatum(value,field.type);if(error)return relationFailure('invalid',error,'runtime-handle',name);}
 return store(runtime,'Bindings',carrier,schema.key,relationFreeze(supplied));
}
export function bindRelationObservations(runtime:RelationRuntime,schema:RelationSchema,observations:readonly string[],carrier:string):RelationResult<NativeValue> {
 const allowed=schemaAllowed(runtime,schema);if(allowed.status!=='established')return {status:allowed.status,reason:allowed.reason,obligations:allowed.obligations};
 if(!Array.isArray(observations)||new Set(observations).size!==observations.length||observations.some(name=>!schema.fields.some(f=>f.name===name)&&!schema.observations?.some(o=>o.name===name)))return relationFailure('invalid','Requested observations must be distinct declared quantities or kind observations','runtime-handle');
 return store(runtime,'Observations',carrier,schema.key,relationFreeze(observations));
}
export function bindRelationQueryContract(runtime:RelationRuntime,schema:RelationSchema,query:Omit<RelationQuery,'supplied'|'observations'>,carrier:string):RelationResult<NativeValue> {
 const allowed=schemaAllowed(runtime,schema);if(allowed.status!=='established')return {status:allowed.status,reason:allowed.reason,obligations:allowed.obligations};
 if(query){
  const {scope,domains,claim,maxAssignments,maxResults}=query;
  query={scope:relationFreeze(scope),domains:domains&&Object.freeze({...domains}),claim,maxAssignments,maxResults};
 }
 if(!query||!limitsValid(query)||!query.scope||![query.scope.origin,query.scope.revision,query.scope.scope].every(s=>typeof s==='string'&&s)||!['one','unique','collection','complete','none'].includes(query.claim)||!query.domains||Object.keys(query.domains).length!==schema.fields.length)return relationFailure('invalid','Query contract lacks its exact configuration, complete domains or selected result claim','runtime-handle');
 for(const field of schema.fields){const domain=query.domains[field.name];if(!isRelationDomain(domain)||domain.type!==field.type||!domain.consumerScopes.includes(runtime.scope))return relationFailure('invalid','Query contract domain is unformed, out of scope or differently typed','runtime-handle',field.name);}
 // Retain the privately admitted domain objects; a data clone has no authority.
 const kept=Object.freeze({...query,scope:relationFreeze(query.scope),domains:Object.freeze({...query.domains})});return store(runtime,'QueryContract',carrier,schema.key,kept);
}
export function bindRelationOccurrence(runtime:RelationRuntime,schema:RelationSchema,occurrence:NativeReference,carrier:string):RelationResult<NativeValue> {
 const allowed=schemaAllowed(runtime,schema);if(allowed.status!=='established')return {status:allowed.status,reason:allowed.reason,obligations:allowed.obligations};
 if(!occurrence||![occurrence.origin,occurrence.revision,occurrence.scope].every(s=>typeof s==='string'&&s))return relationFailure('invalid','Occurrence handle requires its retained original nominal reference','runtime-handle');
 // A second binding of the same retained reference is an alias. Do not
 // manufacture distinct opaque identities when decoding the original reference.
 const state=runtimes.get(runtime)!;
 for(const [origin,slot] of state.values)if(slot.category==='Occurrence'&&slot.target===schema.key&&slot.carrier===carrier&&
   sameExecutionReference((slot.value as {occurrence:NativeReference}).occurrence,occurrence)){
  return {status:'established',value:Object.freeze({tag:'opaque',type:relationType('Occurrence',carrier),origin,scope:runtime.scope}),obligations:[]};
 }
 return store(runtime,'Occurrence',carrier,schema.key,{schema,occurrence:relationFreeze(occurrence)});
}
export function readRelationResult(runtime:RelationRuntime,value:NativeValue):RelationResult<RelationQueryResult> {
 const slot=lookup(runtime,value,'QueryResult');return slot?{status:'established',value:slot.value as RelationQueryResult,obligations:[]}:relationFailure('invalid','Query result handle is outside its original selected runtime','runtime-handle');
}
export function readRelationObservation(runtime:RelationRuntime,value:NativeValue):RelationResult<unknown> {
 const slot=lookup(runtime,value,'Observation');return slot?{status:'established',value:slot.value,obligations:[]}:relationFailure('invalid','Observation handle is outside its original selected runtime','runtime-handle');
}
export function relationRuntimeHandle(runtime:RelationRuntime,value:NativeValue):{category:HandleCategory;carrier:string;target:string}|undefined {
 const state=runtimes.get(runtime);if(value.tag!=='opaque'||value.scope!==runtime.scope)return;const slot=state?.values.get(value.origin);return slot&&value.type===relationType(slot.category,slot.carrier)?{category:slot.category,carrier:slot.carrier,target:slot.target}:undefined;
}
/** This call returns an explicit query-outcome value even when the mathematical
 * query is unresolved. Returning that value is distinct from proving its claim.
 */
export function invokeRelationInterface(origin:string,arguments_:readonly NativeValue[],runtime:RelationRuntime):NativeEvaluation {
 const state=runtimes.get(runtime);if(!state)return nativeFailure('Relation runtime has no admitted interpretation',true);
 const authority=executionInterfaceAuthority(origin,state.context.native.environment);if(typeof authority==='string')return nativeFailure(authority);
 const solve=origin===executionOrigin('Relations','solve'),observe=origin===executionOrigin('Relations','observe');
 if(!solve&&!observe)return nativeFailure('The selected native interface is not a relation query operation');
 const categories:HandleCategory[]=solve?['Description','Bindings','Observations','QueryContract']:['Occurrence','Observations','QueryContract'];
 if(arguments_.length!==categories.length)return nativeFailure('Relation interface arity differs from its declared signature',true);
 const selected=arguments_.map((argument,index)=>lookup(runtime,argument,categories[index]));
 if(selected.some(s=>!s))return nativeFailure('Relation argument is unformed, forged, out of scope or belongs to another runtime',true);
 const slots=selected as Slot[];
 if(slots.some(slot=>slot.carrier!==slots[0].carrier||slot.target!==slots[0].target))return nativeFailure('Relation arguments do not describe the same typed schema instance',true);
 if(solve){
  const [description,supplied,observations,contract]=slots,result=solveRelation(description.value as RelationSchema,{...(contract.value as Omit<RelationQuery,'supplied'|'observations'>),supplied:supplied.value as RelationQuery['supplied'],observations:observations.value as readonly string[]},state.context);
  const returned=store(runtime,'QueryResult',description.carrier,description.target,result);return returned.status==='established'?nativeReturned(returned.value!):nativeFailure(returned.reason!,true);
 }
 if(!state.observe)return nativeFailure('Live relationship observation has no admitted complete-configuration operation contract');
 const [occurrence,observations,contract]=slots,retained=occurrence.value as {schema:RelationSchema;occurrence:NativeReference};
 try {
  const observed=state.observe({schema:retained.schema,occurrence:retained.occurrence,observations:observations.value as readonly string[],query:contract.value as Omit<RelationQuery,'supplied'|'observations'>});
  if(observed.status!=='established')return {status:observed.status==='engine-failure'?'engine-failure':observed.status==='invalid'?'refuted':observed.status==='refuted'?'refuted':'unresolved',category:observed.status==='invalid'?'invalidity':observed.status==='engine-failure'?'engine-failure':observed.status==='refuted'?'refutation':'unsupported',reason:observed.reason,obligations:[],usedInterfaces:[]};
  const returned=store(runtime,'Observation',occurrence.carrier,occurrence.target,relationFreeze(observed.value));return returned.status==='established'?nativeReturned(returned.value!):nativeFailure(returned.reason!,true);
 }catch(error){return {status:'engine-failure',category:'engine-failure',reason:String(error),obligations:[],usedInterfaces:[]};}
}

export function readRelationOccurrence(runtime:RelationRuntime,value:NativeValue):RelationResult<NativeReference>{
 const slot=lookup(runtime,value,'Occurrence');
 return slot?{status:'established',value:(slot.value as {occurrence:NativeReference}).occurrence,obligations:[]}
  :relationFailure('invalid','No retained occurrence in this runtime','runtime-handle');
}
export type RelationCreationContract={
 machine:NativeExecutionMachine;law:ExecutionLaw;domains:RelationQuery['domains'];participation:readonly RuntimeParticipation[];
 activity?:string;participationStatus?:RuntimeOccurrence['participationStatus'];participationDescription?:NativeValue;
};
type BoundCreation=RelationCreationContract&{before:CompleteConfiguration};
/** Only a specifically admitted governance law for this checked instance,
 * domain family and effect authorises creation. The law checks the proposals
 * including the roles, targets, cardinality and validity of the complete change. */
export function relationCreationStatement(schema:RelationSchema,domains:RelationQuery['domains'],carrier:string,scope:string,initial?:Pick<RelationCreationContract,'participation'|'activity'|'participationDescription'|'participationStatus'>):Formula{
 return {tag:'predicate',origin:executionOrigin('Relations','create'),revision:EXECUTION_REVISION,scope,
  args:[{tag:'constant',scope,type:relationType('CreationContract',carrier),origin:executionDigest([
   schema.key,schema.meaning,executionOrigin('Relations','CreationEffect'),schema.fields.map(f=>[f.origin,domains[f.name].key]),
   ...(initial&&(initial.activity!==undefined||initial.participationStatus!==undefined||initial.participationDescription!==undefined)
     ?[['initial-projection/1',initial.activity??'active',initial.participation,initial.participationStatus,initial.participationDescription]]:[])
  ])}]};
}
export function bindRelationCreationContract(runtime:RelationRuntime,schema:RelationSchema,contract:RelationCreationContract,carrier:string):RelationResult<NativeValue>{
 const allowed=schemaAllowed(runtime,schema);
 if(allowed.status!=='established')return {status:allowed.status,reason:allowed.reason,obligations:allowed.obligations};
 const {machine,law,domains,participation}=contract;
 if(!machine||typeof machine.current!=='function'||!isExecutionLaw(law)||!Array.isArray(participation)||!domains)
  return relationFailure('invalid','Creation requires an admitted law, complete configuration, domains and proposed participation');
 const before=machine.current(),fixed=Object.freeze({...domains});
 if(!isCompleteConfiguration(before)||before.reference.scope!==runtime.scope||Object.keys(fixed).length!==schema.fields.length||
    schema.fields.some(f=>!isRelationDomain(fixed[f.name])||fixed[f.name].type!==f.type||!fixed[f.name].consumerScopes.includes(runtime.scope)))
  return relationFailure('invalid','Creation domain family or configuration differs from the admitted instance');
 // Preserve the original authority-bearing objects. A handle itself confers no permission.
 const {activity,participationStatus,participationDescription}=contract;
 const kept:BoundCreation=Object.freeze({machine,law,before,domains:fixed,participation:relationFreeze(participation),activity,participationStatus,
  participationDescription:relationFreeze(participationDescription)});
 return store(runtime,'CreationContract',carrier,schema.key,kept);
}

export function invokeRelationCreation(args:readonly NativeValue[],runtime:RelationRuntime,report:SourceRelationReport,machine:NativeExecutionMachine,id:string):NativeEvaluation{
 const state=runtimes.get(runtime),origin=executionOrigin('Relations','create');
 if(!state||state.context.native.scope!==runtime.scope||typeof executionInterfaceAuthority(origin,state.context.native.environment)==='string')
  return nativeFailure('Creation requires the original scoped relation runtime and locked interface',true);
 const d=lookup(runtime,args[0],'Description'),b=lookup(runtime,args[1],'Bindings'),c=lookup(runtime,args[2],'CreationContract');
 if(args.length!==3||!d||!b||!c||[b,c].some(s=>s.target!==d.target||s.carrier!==d.carrier))
  return nativeFailure('Creation requires three authenticated handles for the same typed instance',true);
 const schema=d.value as RelationSchema,supplied=b.value as NonNullable<RelationQuery['supplied']>;
 const contract=c.value as BoundCreation,{before,law,domains,participation}=contract;
 if(!ownsSourceRelation(report,schema)||contract.machine!==machine||before!==machine.current())
  return nativeFailure('Creation refers to another source, machine or stale configuration',true);
 if(law.purpose!=='governance'||!before.data.conditions.some(r=>sameExecutionReference(r,law.reference))||
  !formulaEqual(law.statement,relationCreationStatement(schema,domains,d.carrier,runtime.scope,contract))||
  executionLawApplicable(law,machine.consumer()).status!=='established')
  return nativeFailure('The selected kind has no applicable creation law in this configuration');
 const finish=(ref?:NativeReference,reason?:string):NativeEvaluation=>{
  const handle=ref?bindRelationOccurrence(runtime,schema,ref,d.carrier):store(runtime,'CreationError',d.carrier,d.target,{reason});
  if(!handle.value)return nativeFailure(handle.reason!,true);
  return nativeReturned({tag:'result',valueType:relationType('Occurrence',d.carrier),errorType:relationType('CreationError',d.carrier),
   variant:ref?'Ok':'Error',value:handle.value});
 };
 const failure=(status:string,reason:string):NativeEvaluation=>status==='refuted'?finish(undefined,reason):
  status==='engine-failure'?{status:'engine-failure',category:'engine-failure',reason,obligations:[],usedInterfaces:[]}:nativeFailure(reason,status==='invalid');
 // This operation creates a fully supplied instance. Incomplete observations
 // cannot silently choose one of several possible contents.
 if(schema.fields.some(f=>!Object.hasOwn(supplied,f.name)))return nativeFailure('Creation needs all proposed fields');
 const witness=machine.withPrivateEvaluation(()=>solveRelation(schema,{scope:before.reference,domains,supplied,observations:[],claim:'one'},state.context));
 if(witness.status!=='established')return failure(witness.status,witness.reason??'Unestablished relationship assignment');
 if(witness.outcome==='no-solution')return finish(undefined,'Content is outside this kind interpretation');
 if(witness.outcome!=='witness'||!witness.witnesses.length)return nativeFailure('No checked assignment witness');
 const operation={origin,revision:EXECUTION_REVISION,scope:runtime.scope};
 const identity=machine.prepareIdentity(id,executionIdentityKind('occurrence',schema.reference));
 const created={reference:identity.reference,kind:schema.reference,exists:true,activity:contract.activity??'active',participation,
  ...(contract.participationStatus===undefined?{}:{participationStatus:contract.participationStatus}),
  ...(contract.participationDescription===undefined?{}:{participationDescription:contract.participationDescription}),conditions:[law.reference],
  terms:schema.fields.map(f=>({origin:f.origin,type:f.type,domain:domains[f.name].reference,applicable:true,value:supplied[f.name]}))};
 const event={occurrence:id,interface:operation,subject:identity.reference,payload:{tag:'text' as const,value:executionDigest(created)}};
 const data=before.data,proposal=machine.prepareFrom(before,{occurrence:id,operation,arguments:args,resourceUses:[],creates:[identity.reference]},
  {...data,occurrences:[...data.occurrences,created],observations:{...data.observations,events:[...data.observations.events,event]}},[identity]);
 if(!proposal.value)return failure(proposal.status,proposal.reason??'Unable to prepare creation');
 const assessment=machine.assess(proposal.value);
 if(assessment.status!=='established')return failure(assessment.status,'Complete assessment did not admit creation');
 const committed=machine.commit(assessment);
 return committed.status==='established'?finish(identity.reference):failure(committed.status,committed.reason??'Creation was not committed');
}
