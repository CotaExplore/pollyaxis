/** Appendix I.2 and I.5: immutable native relation descriptions and scoped queries.
 * A finite domain describes the scope of a query. It never declares that a finite
 * list exhausts an otherwise infinite source type. No host source is evaluated.
 */
import {solveIntegerQuery,type IntegerCoverage} from './symbolic-relations.ts';
import {createHash} from 'node:crypto';
import {nativeValueTerm,nativeValueType,standardOrigin,validateNativeCarrier,type NativeConsumer,type NativeReference,type NativeValue} from './interfaces.ts';
import {termFingerprint,validateEquality,type EqualityReference} from './propositions.ts';
import {validateDimensionalDatum} from './dimensions.ts';
import {executionDescriptor} from './execution-interfaces.ts';

export type RelationStatus='established'|'refuted'|'unresolved'|'invalid'|'engine-failure';
export type RelationObligation={role:string;status:RelationStatus;reason:string;subject?:string};
export type RelationResult<T>={status:RelationStatus;value?:T;reason?:string;obligations:readonly RelationObligation[]};
export type RelationContext={native:NativeConsumer;maxAssignments?:number;maxResults?:number};
export type RelationField={name:string;origin:string;type:string;role:'parameter'|'term';equality?:EqualityReference};
export type RelationObservation={name:string;type:string;equality?:EqualityReference};
export type RelationDescription={
 reference:NativeReference;meaning:NativeReference;sourceDigest:string;fields:readonly RelationField[];
 observations?:readonly RelationObservation[];consumerScopes:readonly string[];
};
export type RelationSchema=RelationDescription&{tag:'relation-schema';key:string;interpretation:'classical'|'finite-ground-stable'|'finite-extension'};
export type RelationAssignment=Readonly<Record<string,NativeValue>>;
export type RelationEvaluator=(assignment:RelationAssignment,context:RelationContext)=>RelationResult<boolean>;
export type RelationObserver=(assignment:RelationAssignment,context:RelationContext)=>RelationResult<NativeValue>;
export type RelationProcedures={admit?:(context:RelationContext)=>RelationResult<true>;evaluate:RelationEvaluator;observe?:Readonly<Record<string,RelationObserver>>};
export type RelationDomain={
 tag:'relation-domain';key:string;reference:NativeReference;type:string;values:readonly NativeValue[];
 coverage:'complete'|'partial';consumerScopes:readonly string[];equality?:EqualityReference;
};
export type IntegerDomain={
 tag:'integer-coset';key:string;reference:NativeReference;type:string;
 residue:bigint;step:bigint;coverage:'complete';consumerScopes:readonly string[];
};
export type QueryDomain=RelationDomain|IntegerDomain;
export type RelationQueryClaim='one'|'unique'|'collection'|'complete'|'none';
export type RelationQuery={
 /** A configuration identity, not merely a display label or a lexical namespace. */
 scope:NativeReference;domains:Readonly<Record<string,QueryDomain>>;
 supplied?:Readonly<Record<string,NativeValue>>;observations:readonly string[];claim:RelationQueryClaim;
 maxAssignments?:number;maxResults?:number;
};
export type RelationWitness={assignment:RelationAssignment;observation:Readonly<Record<string,NativeValue>>};
export type RelationSearch={
 target:string;configuration:NativeReference;domains:readonly {field:string;key:string;coverage:'complete'|'partial'}[];
 unit?:'integer-fibres';candidates:string;examined:number;satisfying:number;exhaustive:boolean;completeDomains:boolean;
 observationEqualityComplete:boolean;residualCandidates:string;
};
export type RelationQueryOutcome='witness'|'unique'|'nonunique'|'collection'|'complete'|'no-solution'|'unresolved'|'invalid'|'engine-failure';
export type RelationQueryResult={
 status:RelationStatus;outcome:RelationQueryOutcome;claim?:RelationQueryClaim;target?:string;
 witnesses:readonly RelationWitness[];observations:readonly Readonly<Record<string,NativeValue>>[];
 search?:RelationSearch;symbolic?:IntegerCoverage;reason?:string;obligations:readonly RelationObligation[];
};
export type StableRule={id:string;head?:string;positive:readonly string[];negative:readonly string[]};
export type FiniteStableProgram={atoms:readonly string[];rules:readonly StableRule[]};

const checkedSchemas=new WeakMap<RelationSchema,RelationProcedures>();
const checkedDomains=new WeakSet<QueryDomain>();
const lexical=(a:string,b:string)=>a<b?-1:a>b?1:0;
const referenceKey=(r:NativeReference)=>JSON.stringify([r.origin,r.revision,r.scope]);
const validReference=(r:NativeReference)=>!!r&&[r.origin,r.revision,r.scope].every(x=>typeof x==='string'&&x.length>0);
const sameReference=(a:NativeReference,b:NativeReference)=>referenceKey(a)===referenceKey(b);
const datumKey=(v:NativeValue)=>termFingerprint(nativeValueTerm(v));
const ownObject=(x:unknown):x is Record<string,unknown>=>!!x&&typeof x==='object'&&(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null);
export function relationFreeze<T>(value:T):T {
 if(Array.isArray(value))return Object.freeze(value.map(relationFreeze)) as T;
 if(value&&typeof value==='object')return Object.freeze(Object.fromEntries(Object.entries(value).map(([k,v])=>[k,relationFreeze(v)]))) as T;
 return value;
}
export function relationDigest(value:unknown):string {
 const canonical=(v:unknown):unknown=>{
  if(typeof v==='bigint')return ['bigint',String(v)];
  if(Array.isArray(v))return ['array',v.map(canonical)];
  if(v&&typeof v==='object')return ['object',Object.keys(v).sort(lexical).filter(k=>(v as Record<string,unknown>)[k]!==undefined).map(k=>[k,canonical((v as Record<string,unknown>)[k])])];
  return [typeof v,v];
 };
 return createHash('sha256').update(JSON.stringify(canonical(value))).digest('hex');
}
export const relationEstablished=<T>(value:T):RelationResult<T>=>({status:'established',value,obligations:[]});
export const relationFailure=<T>(status:Exclude<RelationStatus,'established'>,reason:string,role='relation',subject?:string):RelationResult<T>=>({status,reason,obligations:[{role,status,reason,...(subject?{subject}:{})}]});
export const relationType=(name:string,...arguments_:string[])=>executionDescriptor('Relations',name,...arguments_);

/** Value equality is an explicitly selected observation. Nominal equality keeps
 * the original scope and occurrence origin; it is never inferred from contents.
 */
export function compareRelationValues(left:NativeValue,right:NativeValue,context:RelationContext,equality?:EqualityReference):RelationResult<boolean> {
 // A descriptor alone cannot give a malformed representation a reflexive
 // equality. Use the same native carriers as checked value observation.
 const error=validateNativeCarrier(left)??validateNativeCarrier(right);
 if(error)return relationFailure('invalid',error,'equality');
 if(nativeValueType(left)!==nativeValueType(right))return relationFailure('invalid','Relation equality operands have different exact descriptors','equality');
 if(equality!==undefined&&validateEquality(equality))return relationFailure('invalid','Malformed equality reference','equality');
 const primitive=['boolean','unit','scalar','text','byte','bytes','integer','natural','rational','ordering','division','error'];
 if(!equality&&primitive.includes(left.tag)&&left.tag===right.tag)return relationEstablished(datumKey(left)===datumKey(right));
 if(!equality)return relationFailure('unresolved','Requested value equality has no admitted interface','equality',nativeValueType(left));
 // Only registered entries supply authority. A prototype member can have
 // exactly the requested spelling without being a registered equality.
 const registry=context.native.equalities;
 const selected=registry&&Object.hasOwn(registry,equality.origin)?registry[equality.origin]:undefined;
 const rule=selected?.laws?.reference;
 if(equality.type!==nativeValueType(left)||!selected||!rule||validateEquality(rule)||!sameReference(rule,equality)||
    rule.type!==equality.type||rule.kind!==equality.kind||selected.laws.substitution!==true||
    !ownObject(selected.laws.congruence)||!Array.isArray(selected.consumerScopes)||!selected.consumerScopes.includes(context.native.scope))
  return relationFailure('unresolved','Equality lacks its exact admitted laws, descriptor or consumer scope','equality',equality.origin);
 if(equality.kind==='nominal')return left.tag==='opaque'&&right.tag==='opaque'?relationEstablished(left.origin===right.origin&&left.scope===right.scope):relationFailure('invalid','Nominal equality requires retained opaque origins','equality');
 if(!selected.compare)return relationFailure('unresolved','Value equality has no admitted observation procedure','equality',equality.origin);
 try {
  const decision=selected.compare(relationFreeze(left),relationFreeze(right));
  if(!decision||!['established','refuted','unresolved','engine-failure'].includes(decision.status))
   return relationFailure('engine-failure','Equality procedure returned a malformed judgement','equality',equality.origin);
  if(decision.status!=='established')return relationFailure(decision.status,decision.reason??'Equality observation is unresolved','equality',equality.origin);
  return typeof decision.value==='boolean'?relationEstablished(decision.value):relationFailure('engine-failure','Equality procedure did not return an exact Boolean','equality',equality.origin);
 }catch(error){return relationFailure('engine-failure',String(error),'equality',equality.origin);}
}

/** This establishes a finite query domain, not a claim about all values of type. */
export function makeRelationDomain(reference:NativeReference,type:string,values:readonly NativeValue[],options:{consumerScopes:readonly string[];coverage?:'complete'|'partial';equality?:EqualityReference}):RelationResult<RelationDomain> {
 try {
  if(!validReference(reference)||typeof type!=='string'||!type||!Array.isArray(values)||!Array.isArray(options.consumerScopes)||!options.consumerScopes.length||options.consumerScopes.some(x=>typeof x!=='string'||!x))return relationFailure('invalid','A query domain requires an exact reference, descriptor and admitted consumer scopes','domain-formation');
  if(options.coverage!==undefined&&!['complete','partial'].includes(options.coverage))return relationFailure('invalid','Unknown query domain coverage','domain-formation');
  if(options.equality&&(!validReference(options.equality)||options.equality.type!==type||!['nominal','value'].includes(options.equality.kind)))return relationFailure('invalid','Domain equality has a different descriptor','domain-formation');
  for(const value of values){const error=validateDimensionalDatum(value,type);if(error)return relationFailure('invalid',error,'domain-formation');}
  const description={reference,type,values,coverage:options.coverage??'complete',consumerScopes:options.consumerScopes,...(options.equality?{equality:options.equality}:{})};
  const domain=relationFreeze({tag:'relation-domain' as const,...description,key:relationDigest(['query-domain',description])});checkedDomains.add(domain);return relationEstablished(domain);
 }catch(error){return relationFailure('engine-failure',String(error),'domain-formation');}
}

// One parameter ranges over all integers. Default residue 0, step 1 gives Z.
export function makeIntegerDomain(reference:NativeReference,options:{consumerScopes:readonly string[];residue?:bigint;step?:bigint}):RelationResult<IntegerDomain> {
 const {consumerScopes,step=1n,residue=0n}=options??{};
 if(!validReference(reference)||!Array.isArray(consumerScopes)||!consumerScopes.length||
    Array.from(consumerScopes).some(s=>typeof s!=='string'||!s)||typeof step!=='bigint'||step<=0n||typeof residue!=='bigint')
  return relationFailure('invalid','An integer coset needs a reference, consumer scopes, integer residue and positive integer step','domain-formation');
 const data={reference,type:'@'+standardOrigin('Core','Integer'),consumerScopes,step,residue:(residue%step+step)%step};
 const domain:IntegerDomain=relationFreeze({...data,tag:'integer-coset',coverage:'complete',key:relationDigest(['integer-coset',data])});
 checkedDomains.add(domain);return relationEstablished(domain);
}

function validateDescription(description:RelationDescription,procedures:RelationProcedures):RelationResult<true> {
 if(!description||!validReference(description.reference)||!validReference(description.meaning)||!description.sourceDigest||!Array.isArray(description.fields)||!Array.isArray(description.consumerScopes)||!description.consumerScopes.length||description.consumerScopes.some(s=>typeof s!=='string'||!s))return relationFailure('invalid','Relation description lacks exact source, interpretation or consumer identity','relation-formation');
 if(!procedures||typeof procedures.evaluate!=='function')return relationFailure('invalid','Relation interpretation has no assignment procedure','relation-formation');
 const names=new Set<string>(),origins=new Set<string>();
 for(const field of description.fields){
  if(!field.name||!field.origin||!field.type||!['parameter','term'].includes(field.role)||names.has(field.name)||origins.has(field.origin))return relationFailure('invalid','Relation binders require distinct names, origins and exact descriptors','relation-formation');
  if(field.equality&&(!validReference(field.equality)||field.equality.type!==field.type))return relationFailure('invalid','Term equality differs from its declared descriptor','relation-formation',field.name);
  names.add(field.name);origins.add(field.origin);
 }
 const observations=description.observations??[];
 if(!Array.isArray(observations))return relationFailure('invalid','Relation observations must be a finite declaration list','relation-formation');
 for(const observation of observations){
  if(!observation.name||!observation.type||names.has(observation.name))return relationFailure('invalid','Observation names and descriptors must be distinct and formed','observation-formation');
  if(observation.equality&&(!validReference(observation.equality)||observation.equality.type!==observation.type))return relationFailure('invalid','Observation equality differs from its descriptor','observation-formation',observation.name);
  if(typeof procedures.observe?.[observation.name]!=='function')return relationFailure('unresolved','Declared observation has no selected kind observation procedure','observation-formation',observation.name);
  names.add(observation.name);
 }
 if(Object.keys(procedures.observe??{}).some(name=>!observations.some(o=>o.name===name)))return relationFailure('invalid','An observation procedure is not declared by the relationship kind','observation-formation');
 return relationEstablished(true);
}
function keepSchema(description:RelationDescription,interpretation:RelationSchema['interpretation'],procedures:RelationProcedures,definition:unknown):RelationResult<RelationSchema> {
 const formed=validateDescription(description,procedures);if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};
 const canonical={...description,fields:[...description.fields].sort((a,b)=>lexical(a.origin,b.origin)),observations:[...(description.observations??[])].sort((a,b)=>lexical(a.name,b.name)),consumerScopes:[...description.consumerScopes].sort(lexical)};
 const schema=relationFreeze({tag:'relation-schema' as const,...canonical,interpretation,key:relationDigest(['relation',canonical,interpretation,definition])});
 checkedSchemas.set(schema,Object.freeze({admit:procedures.admit,evaluate:procedures.evaluate,observe:Object.freeze({...procedures.observe})}));return relationEstablished(schema);
}
export function isRelationSchema(schema:unknown):schema is RelationSchema{return !!schema&&typeof schema==='object'&&checkedSchemas.has(schema as RelationSchema);}
export function isRelationDomain(domain:unknown):domain is QueryDomain{return !!domain&&typeof domain==='object'&&checkedDomains.has(domain as RelationDomain);}

/** The evaluator is a native checked interpretation procedure, never source text. */
export function formClassicalRelation(description:RelationDescription,procedures:RelationProcedures):RelationResult<RelationSchema> {
 if(description.meaning?.origin!==standardOrigin('Relations','Classical'))return relationFailure('invalid','Classical assignment semantics requires the explicitly selected Classical interface','relation-formation');
 return keepSchema(description,'classical',procedures,{conditions:description.sourceDigest});
}

/** Check the entire program before considering even one candidate. Missing atom
 * references and repeated atom identities are formation errors, not no models.
 */
export function validateFiniteStableProgram(program:FiniteStableProgram):RelationResult<FiniteStableProgram> {
 if(!program||!Array.isArray(program.atoms)||!Array.isArray(program.rules)||Array.from(program.atoms).some(a=>typeof a!=='string'||!a)||new Set(program.atoms).size!==program.atoms.length)return relationFailure('invalid','The complete atom universe must have unique nonempty atom identities','stable-formation');
 const atoms=new Set(program.atoms),ids=new Set<string>();
 for(const rule of program.rules){
  if(!rule||typeof rule.id!=='string'||!rule.id||ids.has(rule.id)||!Array.isArray(rule.positive)||!Array.isArray(rule.negative))return relationFailure('invalid','Ground rules require distinct identities and explicit positive and default-negative bodies','stable-formation');
  ids.add(rule.id);
  if(rule.head!==undefined&&!atoms.has(rule.head)||[...rule.positive,...rule.negative].some(a=>!atoms.has(a)))return relationFailure('invalid','A rule head or body reference is outside the declared complete atom universe','stable-formation',rule.id);
 }
 return relationEstablished(relationFreeze({atoms:[...program.atoms].sort(lexical),rules:[...program.rules].map(r=>({...r,positive:[...new Set<string>(r.positive)].sort(lexical),negative:[...new Set<string>(r.negative)].sort(lexical)})).sort((a,b)=>lexical(a.id,b.id))}));
}
export function isStableAssignment(program:FiniteStableProgram,assignment:ReadonlySet<string>):RelationResult<boolean> {
 const formed=validateFiniteStableProgram(program);if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};
 const p=formed.value!;if([...assignment].some(a=>!p.atoms.includes(a)))return relationFailure('invalid','Candidate references an atom outside the complete universe','stable-candidate');
 const reduct=p.rules.filter(r=>!r.negative.some(a=>assignment.has(a))),closure=new Set<string>();
 let changed=true;while(changed){changed=false;for(const rule of reduct)if(rule.head!==undefined&&!closure.has(rule.head)&&rule.positive.every(a=>closure.has(a))){closure.add(rule.head);changed=true;}}
 if(reduct.some(r=>r.head===undefined&&r.positive.every(a=>closure.has(a))))return relationEstablished(false);
 return relationEstablished(closure.size===assignment.size&&[...closure].every(a=>assignment.has(a)));
}
export function formFiniteStableRelation(description:RelationDescription,program:FiniteStableProgram,procedures?:Partial<RelationProcedures>):RelationResult<RelationSchema> {
 if(description.meaning?.origin===standardOrigin('Relations','Classical'))return relationFailure('invalid','Classical semantics cannot be replaced by a ground program','stable-formation');
 const formed=validateFiniteStableProgram(program);if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};
 const p=formed.value!,boolean=`@${standardOrigin('Core','Boolean')}`;
 if(description.fields.length!==p.atoms.length||description.fields.some(f=>f.equality||f.type!==boolean||!p.atoms.includes(f.name)))return relationFailure('invalid','Every stable atom must correspond to exactly one declared Boolean term or parameter','stable-formation');
 const check=procedures?.evaluate;
 return keepSchema(description,'finite-ground-stable',{
  admit:procedures?.admit,
  evaluate:(assignment,context)=>{
   const candidate=new Set(p.atoms.filter(a=>assignment[a]?.tag==='boolean'&&assignment[a].value));
   const stable=isStableAssignment(p,candidate);return stable.status!=='established'||!stable.value?stable:check?check(assignment,context):relationEstablished(true);
  },observe:procedures?.observe,
 },p);
}

// An independently locked extension is a definition by its entire set of
// tuples. It is never a collection of discovered witnesses or sampled data.
export type ModelExtension={coverage:'complete';rows:readonly RelationAssignment[]};
const exactScalar=(type:string,value:NativeValue)=>{
 const tag=type==='@'+standardOrigin('Core','Boolean')?'boolean':
  type==='@'+standardOrigin('Core','Text')?'text':
  type==='@'+standardOrigin('Core','Integer')?'integer':undefined;
 return !!tag&&value?.tag===tag&&!validateDimensionalDatum(value,type);
};
export function formModelExtension(description:RelationDescription,extension:ModelExtension,procedures:RelationProcedures):RelationResult<RelationSchema>{
 if(description.meaning.origin===standardOrigin('Relations','Classical'))return relationFailure('invalid','A model list cannot reinterpret Classical','model-formation');
 if(!extension||extension.coverage!=='complete')return relationFailure('unresolved','An incomplete extension cannot define the relationship','model-formation');
 if(!Array.isArray(extension.rows))return relationFailure('invalid','Missing model rows','model-formation');
 const fields=description.fields;
 if(fields.some(f=>f.equality||!['Boolean','Text','Integer'].some(n=>f.type==='@'+standardOrigin('Core',n))))
  return relationFailure('unresolved','The extension requires an admitted exact scalar representation','model-formation');
 const rows=relationFreeze(extension.rows);
 for(const row of rows){
  if(!ownObject(row)||Object.keys(row).length!==fields.length||fields.some(f=>!Object.hasOwn(row,f.name)||!exactScalar(f.type,row[f.name] as NativeValue)))
   return relationFailure('invalid','A model row must cover exactly the declared fields with exact typed values','model-formation');
 }
 const check=procedures.evaluate;
 return keepSchema(description,'finite-extension',{...procedures,evaluate:(assignment,context)=>{
  const member=rows.some(row=>fields.every(f=>datumKey(row[f.name])===datumKey(assignment[f.name])));
  return member?check(assignment,context):relationEstablished(false);
 }},rows);
}

const queryFailure=(query:RelationQuery|undefined,status:'invalid'|'unresolved'|'engine-failure',reason:string,obligations:readonly RelationObligation[]=[]):RelationQueryResult=>({status,outcome:status,...(query?.claim?{claim:query.claim}:{}),witnesses:[],observations:[],reason,obligations:obligations.length?obligations:[{role:'query',status,reason}]});
function queryLimit(value:number|undefined,fallback:number):number|undefined {const n=value??fallback;return Number.isSafeInteger(n)&&n>=0?n:undefined;}

/** Enumerate the exact Cartesian query scope; equations remain simultaneous.
 * A witness can survive an unfinished search. Completeness, uniqueness and
 * emptiness require independent exhaustion and all necessary observations.
 */
export function solveRelation(schema:RelationSchema,query:RelationQuery,context:RelationContext):RelationQueryResult {
 try {
  const procedures=checkedSchemas.get(schema);
  if(!procedures)return queryFailure(query,'invalid','The target is not a formed immutable relationship description');
  if(!context?.native||typeof context.native.scope!=='string')return queryFailure(query,'invalid','Query has no selected native consumer scope');
  if(!schema.consumerScopes.includes(context.native.scope))return queryFailure(query,'unresolved','Relationship description is outside its admitted consumer scope');
  const admission=procedures.admit?.(context);
  if(admission&&admission.status!=='established')return queryFailure(query,admission.status==='invalid'?'invalid':admission.status==='engine-failure'?'engine-failure':'unresolved',admission.reason!,admission.obligations);
  if(query){
   const {scope,domains,observations,claim,supplied,maxAssignments,maxResults}=query;
   query={scope:relationFreeze(scope),domains:ownObject(domains)?Object.freeze({...domains}):domains,
    observations:Array.isArray(observations)?Array.from(observations):observations,claim,supplied,maxAssignments,maxResults};
  }
  if(!query||!validReference(query.scope)||!ownObject(query.domains)||!Array.isArray(query.observations)||!['one','unique','collection','complete','none'].includes(query.claim)||query.supplied!==undefined&&!ownObject(query.supplied))return queryFailure(query,'invalid','Query requires an exact configuration scope, domains, observations, supplied bindings and explicit result claim');
  const fields=schema.fields,fieldNames=new Set(fields.map(f=>f.name));
  if(Object.keys(query.domains).length!==fields.length||Object.keys(query.domains).some(k=>!fieldNames.has(k)))return queryFailure(query,'invalid','The query must state a domain for every declared parameter and term');
  if(Object.keys(query.supplied??{}).some(k=>!fieldNames.has(k)))return queryFailure(query,'invalid','Supplied information names an undeclared relation quantity');
  if(Array.from(query.observations).some(name=>typeof name!=='string')||new Set(query.observations).size!==query.observations.length)return queryFailure(query,'invalid','Requested observation names must be distinct');
  const requested=query.observations.map(name=>fields.find(f=>f.name===name)??schema.observations?.find(o=>o.name===name));
  if(requested.some(o=>!o))return queryFailure(query,'invalid','A requested observation is not admitted by this relation');
  const maxAssignments=queryLimit(query.maxAssignments,context.maxAssignments??100000),maxResults=queryLimit(query.maxResults,context.maxResults??100000);
  if(maxAssignments===undefined||maxResults===undefined)return queryFailure(query,'invalid','Query budgets must be nonnegative safe integers');
  const supplied=relationFreeze(query.supplied??{}),choices:NativeValue[][]=[],obligations:RelationObligation[]=[];
  let completeDomains=true,membershipUnresolved=false;
  const domains=fields.map(f=>({field:f.name,key:query.domains[f.name]?.key,coverage:query.domains[f.name]?.coverage}));
  if(fields.some(f=>query.domains[f.name]?.tag==='integer-coset')){
   for(const field of fields){
    const domain=query.domains[field.name];
    if(!checkedDomains.has(domain)||domain.type!==field.type)return queryFailure(query,'invalid','Unformed or incorrectly typed symbolic query domain');
    if(!domain.consumerScopes.includes(context.native.scope))return queryFailure(query,'unresolved','Symbolic domain is outside its admitted consumer scope');
    if(field.type==='@'+standardOrigin('Core','Integer')){
     const exact=(v:NativeValue)=>v?.tag==='integer'&&typeof v.value==='bigint';
     if((Object.hasOwn(supplied,field.name)&&!exact(supplied[field.name]))||
        (domain.tag==='relation-domain'&&Array.from(domain.values).some(v=>!exact(v))))
      return queryFailure(query,'invalid','Symbolic integer constraints require exact integer values');
    }
    if(Object.hasOwn(supplied,field.name)){
     const error=validateDimensionalDatum(supplied[field.name],field.type);
     if(error)return queryFailure(query,'invalid',error);
    }
   }
   return solveIntegerQuery(schema,{...query,supplied},context,procedures,maxAssignments,maxResults);
  }
  for(const field of fields){
   const domain=query.domains[field.name];
   if(!checkedDomains.has(domain)||domain.tag!=='relation-domain'||domain.type!==field.type)return queryFailure(query,'invalid','Query domain is unformed or differs from its exact term descriptor');
   if(!domain.consumerScopes.includes(context.native.scope))return queryFailure(query,'unresolved','A query domain is outside its admitted consumer scope');
   if(schema.interpretation!=='classical'){
    const values=Array.from(domain.values);
    if(domain.equality||values.some(v=>!exactScalar(field.type,v))||
       (Object.hasOwn(supplied,field.name)&&!exactScalar(field.type,supplied[field.name])))
     return queryFailure(query,'invalid','A model coordinate requires exact scalar values and built-in equality');
    if(new Set(values.map(datumKey)).size!==values.length)return queryFailure(query,'invalid','Duplicate model domain value');
   }
   completeDomains&&=domain.coverage==='complete';
   if(Object.hasOwn(supplied,field.name)){
    const value=supplied[field.name],error=validateDimensionalDatum(value,field.type);if(error)return queryFailure(query,'invalid',error);
    let found=false,unknown=false;
    for(const element of domain.values){const decision=compareRelationValues(value,element,context,domain.equality??field.equality);if(decision.status==='established'){if(decision.value){found=true;break;}}else if(decision.status==='invalid'||decision.status==='engine-failure')return queryFailure(query,decision.status,decision.reason!,decision.obligations);else{unknown=true;obligations.push(...decision.obligations);}}
    if(found)choices.push([value]);else if(unknown||domain.coverage==='partial'){membershipUnresolved=true;choices.push([]);obligations.push({role:'supplied-membership',status:'unresolved',reason:'Supplied information has not been located in the declared query domain',subject:field.name});}else choices.push([]);
   }else choices.push([...domain.values]);
  }
  const candidates=choices.reduce((n,x)=>n*BigInt(x.length),1n),indices=Array(fields.length).fill(0) as number[],witnesses:RelationWitness[]=[],observations:Readonly<Record<string,NativeValue>>[]=[];
  // A second witness for the same projection may be displaced to retain
  // support for every newly represented observation when the budget is tight.
  const redundant:number[]=[];
  let examined=0,satisfying=0,exhausted=candidates===0n,stopped=false,assignmentUnknown=membershipUnresolved,observationUnknown=false,equalityUnknown=false,outputTruncated=false,foundDistinct=false;
  const compareObservations=(a:Readonly<Record<string,NativeValue>>,b:Readonly<Record<string,NativeValue>>):RelationResult<boolean>=>{
   const pending:RelationObligation[]=[];let unequal=false;
   for(let i=0;i<query.observations.length;i++){
    const name=query.observations[i],compared=compareRelationValues(a[name],b[name],context,requested[i]!.equality);
    if(compared.status==='established'&&!compared.value)unequal=true;
    if(compared.status!=='established')pending.push(...compared.obligations);
   }
   const severe=pending.some(p=>p.status==='engine-failure')?'engine-failure':pending.some(p=>p.status==='invalid')?'invalid':undefined;
   if(severe)return {status:severe,reason:'Requested observation equality failed',obligations:pending};
   return unequal?relationEstablished(false):pending.length?{status:'unresolved',reason:'Requested observations have unresolved equality',obligations:pending}:relationEstablished(true);
  };
  while(!exhausted&&!stopped){
   if(examined>=maxAssignments){stopped=true;break;}
   const assignment=relationFreeze(Object.fromEntries(fields.map((f,i)=>[f.name,choices[i][indices[i]]])));examined++;
   let satisfaction:RelationResult<boolean>;
   try{satisfaction=procedures.evaluate(assignment,context);}catch(error){satisfaction=relationFailure('engine-failure',String(error),'assignment');}
   if(satisfaction.status==='invalid'||satisfaction.status==='engine-failure')return {...queryFailure(query,satisfaction.status,satisfaction.reason??'Assignment interpretation failed',satisfaction.obligations),target:schema.key};
   if(satisfaction.status!=='established'){assignmentUnknown=true;obligations.push(...satisfaction.obligations);}
   else if(typeof satisfaction.value!=='boolean')return queryFailure(query,'engine-failure','Assignment interpretation returned no exact Boolean');
   else if(satisfaction.value){
    satisfying++;const observed:Record<string,NativeValue>=Object.create(null);let available=true;
    for(let i=0;i<query.observations.length;i++){
     const name=query.observations[i],definition=requested[i]!;
     let result:RelationResult<NativeValue>;
     try{result=Object.hasOwn(assignment,name)?relationEstablished(assignment[name]):procedures.observe![name](assignment,context);}catch(error){result=relationFailure('engine-failure',String(error),'observation',name);}
     if(result.status==='invalid'||result.status==='engine-failure')return {...queryFailure(query,result.status,result.reason??'Observation procedure failed',result.obligations),target:schema.key};
     if(result.status!=='established'||!result.value){available=false;observationUnknown=true;obligations.push(...result.obligations);continue;}
     const error=validateDimensionalDatum(result.value,definition.type);if(error)return queryFailure(query,'engine-failure',`Observation ${name}: ${error}`);
     observed[name]=result.value;
    }
    if(available){
     const observation=relationFreeze(observed);let duplicate=false;
     for(const previous of observations){const compared=compareObservations(observation,previous);if(compared.status==='invalid'||compared.status==='engine-failure')return queryFailure(query,compared.status,compared.reason!,compared.obligations);if(compared.status==='established'){if(compared.value){duplicate=true;break;}foundDistinct=true;}else{equalityUnknown=true;obligations.push(...compared.obligations);}}
     const include=!duplicate&&observations.length<maxResults;
     if(include)observations.push(observation);
     else if(!duplicate)outputTruncated=true;
     if(witnesses.length<maxResults){
      if(duplicate)redundant.push(witnesses.length);
      witnesses.push(relationFreeze({assignment,observation}));
     }else if(include){
      const slot=redundant.pop();
      if(slot===undefined)return queryFailure(query,'engine-failure','Missing storage for a distinct observation witness');
      witnesses[slot]=relationFreeze({assignment,observation});
     }
     if(query.claim==='one'||query.claim==='none'||query.claim==='unique'&&foundDistinct)stopped=true;
    }
   }
   let index=indices.length-1;while(index>=0){indices[index]++;if(indices[index]<choices[index].length)break;indices[index]=0;index--;}
   if(index<0)exhausted=true;
  }
  const exhaustive=exhausted&&!assignmentUnknown,complete=exhaustive&&completeDomains&&!observationUnknown;
  const residual=candidates-BigInt(examined);
  if(!exhausted)obligations.push({role:'search-coverage',status:'unresolved',reason:`${residual} candidates remain in the declared finite search scope`});
  if(!completeDomains)obligations.push({role:'domain-coverage',status:'unresolved',reason:'At least one declared domain is represented only partially'});
  if(outputTruncated)obligations.push({role:'representation-coverage',status:'unresolved',reason:'The result budget did not retain every requested observation'});
  const search:RelationSearch={target:schema.key,configuration:relationFreeze(query.scope),domains,candidates:String(candidates),examined,satisfying,exhaustive,completeDomains,observationEqualityComplete:!equalityUnknown,residualCandidates:String(residual)};
  const result=(status:RelationStatus,outcome:RelationQueryOutcome,reason?:string):RelationQueryResult=>relationFreeze({status,outcome,claim:query.claim,target:schema.key,witnesses,observations,search,...(reason?{reason}:{}),obligations});
  if(query.claim==='collection')return result('established','collection');
  if(query.claim==='none')return witnesses.length?result('refuted','witness','A satisfying assignment refutes the requested emptiness claim'):complete&&satisfying===0?result('established','no-solution'):result('unresolved','unresolved','Emptiness has not been established');
  if(query.claim==='one')return witnesses.length?result('established','witness'):complete&&satisfying===0?result('established','no-solution'):result('unresolved','unresolved','No requested witness has been established');
  if(query.claim==='unique'){
   if(foundDistinct&&observations.length>=2)return result('refuted','nonunique','Two justified requested observations are unequal');
   if(complete&&satisfying===0)return result('established','no-solution');
   if(complete&&!equalityUnknown&&observations.length===1&&!outputTruncated)return result('established','unique');
   return result('unresolved','unresolved','Uniqueness of the requested observation has not been established');
  }
  if(complete&&!outputTruncated&&!equalityUnknown)return result('established','complete');
  return result('unresolved','collection','Returned observations are justified; a complete representation has not been established');
 }catch(error){return queryFailure(query,'engine-failure',String(error));}
}

/** Native stable model enumeration shares the same query contract and budgets. */
export function solveFiniteStableModels(program:FiniteStableProgram,query:Omit<RelationQuery,'domains'>&{domains?:RelationQuery['domains']},context:RelationContext):RelationQueryResult {
 const formed=validateFiniteStableProgram(program);if(formed.status!=='established')return queryFailure(query as RelationQuery,'invalid',formed.reason!,formed.obligations);
 const reference={origin:`stable:${relationDigest(formed.value)}`,revision:'1',scope:context.native.scope},type=`@${standardOrigin('Core','Boolean')}`;
 const schema=formFiniteStableRelation({reference,meaning:{origin:'pollyaxis.relations::finite-ground-stable',revision:'1',scope:'pollyaxis.relations'},sourceDigest:relationDigest(formed.value),fields:formed.value!.atoms.map(name=>({name,origin:`${reference.origin}::${name}`,type,role:'term' as const})),consumerScopes:[context.native.scope]},formed.value!);
 if(schema.status!=='established')return queryFailure(query as RelationQuery,schema.status==='invalid'?'invalid':schema.status==='engine-failure'?'engine-failure':'unresolved',schema.reason!,schema.obligations);
 const domains=query.domains??Object.fromEntries(formed.value!.atoms.map(name=>[name,makeRelationDomain({origin:`${reference.origin}::domain:${name}`,revision:'1',scope:query.scope.scope},type,[{tag:'boolean',value:false},{tag:'boolean',value:true}],{consumerScopes:[context.native.scope]}).value!]));
 return solveRelation(schema.value!,{...query,domains},context);
}
