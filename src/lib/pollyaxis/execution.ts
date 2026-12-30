/** Native complete-configuration execution (specification §§2.1,15; H/I).
 * Preparation is private. An independently admitted consumer checks the whole
 * relation; only commit publishes the exact, immutable result it assessed. */
import {formedPlan,maintainScopedEvidence,type ScopedPlan} from './scoped-evidence.ts';
import {participationRuns} from './participation.ts';
import {createHash,randomUUID} from 'node:crypto';
import {AsyncLocalStorage} from 'node:async_hooks';
import {type NativeReference,type NativeValue} from './interfaces.ts';
import {formulaEqual,validateFormula,type Formula} from './propositions.ts';
import {verifyProof,type ProofContext,type ProofNode} from './proof-kernel.ts';
import {validateDimensionalDatum} from './dimensions.ts';

export type ExecutionStatus='established'|'refuted'|'invalid'|'unresolved'|'engine-failure';
export type ExecutionResult<T>={status:ExecutionStatus;value?:T;reason?:string;obligations:readonly ExecutionObligation[]};
export type ExecutionObligation={role:string;status:ExecutionStatus;reason?:string;proposition?:Formula;reference?:NativeReference};
export type RuntimeParticipation={index:string;target:NativeReference|NativeValue;role:string};
export type RuntimeTerm={origin:string;type:string;domain:NativeReference;applicable:boolean;defined?:false;value?:NativeValue;identity?:NativeReference;condition?:NativeReference};
export type RuntimeOccurrence={reference:NativeReference;kind:NativeReference;exists:boolean;activity:string;participation:readonly RuntimeParticipation[];participationStatus?:'complete'|'unresolved'|'symbolic';participationDescription?:NativeValue;terms:readonly RuntimeTerm[];conditions:readonly NativeReference[];state?:NativeValue};
export type RuntimePermission={id:string;resource:NativeReference;capability:string;algebra:'persistent'|'exclusive'|'consumable'|'divisible';amount:string;valid:boolean};
export type RuntimeResource={reference:NativeReference;state:NativeValue;valid:boolean;permissions:readonly RuntimePermission[]};
export type ObservableEvent={occurrence:string;interface:NativeReference;subject:NativeReference;payload:NativeValue};
export type ObservationBundle={events:readonly ObservableEvent[];precedes:readonly (readonly [string,string])[];boundary?:readonly ObservableEvent[]};
export type ExecutionProof={nodes:ProofNode[];target:string};
/** configuration is an exact snapshot reference key, never a self-referential
 * digest. dependencyProof proves that the listed dependencies are sufficient;
 * an unproved list of dependencies does not confer transfer authority. */
export type RuntimeEvidence={id:string;proposition:Formula;scope:string;configuration:string;dependencies:readonly EvidenceDependency[];status:'established'|'unresolved';proof?:ExecutionProof;applicabilityProof?:ExecutionProof;dependencyProof?:ExecutionProof;transferProof?:ExecutionProof;justification?:ScopedPlan};
export type EvidenceDependency={kind:'value'|'occurrence'|'condition'|'resource'|'identity'|'cancellation'|'scope';origin:string;digest:string};
export type CancellationRecord={occurrence:string;target:string;state:'requested'|'accepted-before-effect'|'requested-after-irreversible-effect'|'completed'|'rejected'|'unresolved';consequences:readonly string[]};
export type RuntimeNominalIdentity={reference:NativeReference;kind:NativeReference;type:string;description:NativeValue};
export type ConfigurationData={nominalIdentities?:readonly RuntimeNominalIdentity[];values:Readonly<Record<string,NativeValue>>;occurrences:readonly RuntimeOccurrence[];conditions:readonly NativeReference[];evidence:readonly RuntimeEvidence[];resources:readonly RuntimeResource[];observations:ObservationBundle;cancellations:readonly CancellationRecord[]};
export type CompleteConfiguration={reference:NativeReference;digest:string;data:ConfigurationData;knownOrigins:readonly NativeReference[]};
export type ResourceUse={permission:string;resource:NativeReference;capability:string;amount:string;consume?:boolean};
export type ChangeContribution={occurrence:string;operation:NativeReference;arguments:readonly NativeValue[];resourceUses:readonly ResourceUse[];creates?:readonly NativeReference[];requires?:readonly string[]};
export type CollectiveDescription=ChangeContribution|{compose:readonly CollectiveDescription[]};
export type PreparedIdentity={reference:NativeReference;creation:string;kind:string};
export type CompleteChange={id:string;before:CompleteConfiguration;description:readonly ChangeContribution[];after:ConfigurationData;afterDigest:string;afterReference:NativeReference;afterKnownOrigins:readonly NativeReference[];identities:readonly PreparedIdentity[]};
export type ExecutionLawPurpose='meaning'|'preservation'|'continuity'|'resources'|'observation'|'governance'|'evidence-transfer'|'provider';
export type ExecutionLawDescription={reference:NativeReference;sourceDigest:string;consumerScopes:readonly string[];purpose:ExecutionLawPurpose;checker:NativeReference;statement:Formula};
export type ExecutionLaw=ExecutionLawDescription&{key:string};
/** A checker belongs to the independently admitted consumer, not a proposal. */
export type ExecutionChecker={reference:NativeReference;sourceDigest:string;evaluate:(change:CompleteChange,law:ExecutionLaw,consumer:ExecutionConsumer)=>ExecutionResult<boolean>};
export type ExecutionConsumer={scope:string;proof:ProofContext;checkers:Readonly<Record<string,ExecutionChecker>>;laws:Readonly<Record<string,ExecutionLaw>>;maxChecks?:number};
export type AssessmentAxes={admissibility:'admissible'|'inadmissible'|'undetermined';evidence:'established'|'invalid'|'unresolved';engine:'completed'|'failure'};
export type ChangeAssessment={change:CompleteChange;status:ExecutionStatus;axes:AssessmentAxes;obligations:readonly ExecutionObligation[];evidence:readonly RuntimeEvidence[]};
export type ExecutionTransition={before:CompleteConfiguration;after:CompleteConfiguration;description:readonly ChangeContribution[];bundle:ObservationBundle};

const privateEvaluations=new AsyncLocalStorage<ReadonlySet<NativeExecutionMachine>>();
const lawReceipts=new WeakMap<ExecutionLaw,{proof:ExecutionProof;evaluate:ExecutionChecker['evaluate']}>();
const configurations=new WeakMap<CompleteConfiguration,NativeExecutionMachine>();
const initialDiagnostics=new WeakMap<CompleteConfiguration,ExecutionObligation>();
const incomingPublication=new WeakMap<CompleteConfiguration,ExecutionTransition>();
const evidenceAuthorities=new WeakMap<CompleteConfiguration,string>();
const preparedChanges=new WeakMap<CompleteChange,NativeExecutionMachine>();
const assessments=new WeakMap<ChangeAssessment,{machine:NativeExecutionMachine;consumerDigest:string}>();
// Laboratory correspondence evidence. No slot, handle or authority is issued by this map.
// Keep the final obligations with the exact publication, including when a caller
// discards its CommitOutcome. Forged copies never retrieve this witness.
const publications=new WeakMap<ExecutionTransition,{machine:NativeExecutionMachine;authority:string;obligations:readonly ExecutionObligation[]}>();
export function publicationEvidence(machine:NativeExecutionMachine,transition:ExecutionTransition,authority:string):ExecutionResult<boolean>{
 const receipt=publications.get(transition);
 if(!receipt||receipt.machine!==machine)return executionFailure('invalid','No authenticated whole publication in this machine','correspondence');
 if(receipt.authority!==authority)return executionFailure('refuted','Publication belongs to another authority context','correspondence');
 return executionEstablished(true,receipt.obligations);
}
const preparedIdentities=new WeakMap<PreparedIdentity,NativeExecutionMachine>();
const identityOffers=new WeakMap<CompleteChange,readonly PreparedIdentity[]>();
const evidenceFailures=new WeakMap<CompleteChange,readonly ExecutionObligation[]>();
const functionIds=new WeakMap<object,number>();let functionSerial=0;
const nonempty=(x:unknown):x is string=>typeof x==='string'&&x.length>0;
const plain=(x:unknown):x is Record<string,unknown>=>!!x&&typeof x==='object'&&!Array.isArray(x)&&(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null);
export const executionReferenceKey=(r:NativeReference)=>JSON.stringify([r.origin,r.revision,r.scope]);
export const validExecutionReference=(r:unknown):r is NativeReference=>plain(r)&&[r.origin,r.revision,r.scope].every(nonempty);
export const sameExecutionReference=(a:NativeReference,b:NativeReference)=>executionReferenceKey(a)===executionReferenceKey(b);
const exactOrder=(a:string,b:string)=>a<b?-1:a>b?1:0;
export function executionDigest(value:unknown):string {
 const active=new Set<object>();
 const canonical=(v:unknown):unknown=>{
  if(typeof v==='bigint')return ['bigint',String(v)];
  if(v===undefined)return ['undefined'];
  if(typeof v==='function'){if(!functionIds.has(v))functionIds.set(v,++functionSerial);return ['procedure',functionIds.get(v)];}
  if(v&&typeof v==='object'){
   if(active.has(v))throw new Error('Cyclic configuration description');active.add(v);let result:unknown;
   if(Array.isArray(v))result=['array',v.map(canonical)];
   else if(v instanceof Set)result=['set',[...v].map(canonical).sort((a,b)=>exactOrder(JSON.stringify(a),JSON.stringify(b)))];
   else if(v instanceof Map)result=['map',[...v].map(([k,x])=>[canonical(k),canonical(x)]).sort((a,b)=>exactOrder(JSON.stringify(a[0]),JSON.stringify(b[0])))];
   else result=['object',Object.keys(v).sort().map(k=>[k,canonical((v as Record<string,unknown>)[k])])];
   active.delete(v);return result;
  }
  return [typeof v,v];
 };
 return createHash('sha256').update(JSON.stringify(canonical(value))).digest('hex');
}
/** Copy and freeze data. Authenticated handles are deliberately retained by the
 * operation that owns them; cloning data is never admission of an opaque handle. */
export function executionFreeze<T>(value:T):T {
 if(Array.isArray(value))return Object.freeze(value.map(executionFreeze)) as T;
 if(value instanceof Set)return Object.freeze(new Set([...value].map(executionFreeze))) as T;
 if(value instanceof Map)return Object.freeze(new Map([...value].map(([k,v])=>[executionFreeze(k),executionFreeze(v)]))) as T;
 if(value&&typeof value==='object')return Object.freeze(Object.fromEntries(Object.entries(value).map(([k,v])=>[k,executionFreeze(v)]))) as T;
 return value;
}
export const executionEstablished=<T>(value:T,obligations:readonly ExecutionObligation[]=[]):ExecutionResult<T>=>({status:'established',value,obligations});
export const executionFailure=<T>(status:Exclude<ExecutionStatus,'established'>,reason:string,role='execution'):ExecutionResult<T>=>({status,reason,obligations:[{role,status,reason}]});
const failureAs=<T>(r:ExecutionResult<unknown>):ExecutionResult<T>=>({status:r.status,reason:r.reason,obligations:r.obligations});
export const emptyConfiguration=():ConfigurationData=>({values:{},occurrences:[],conditions:[],evidence:[],resources:[],observations:{events:[],precedes:[]},cancellations:[]});
const predicate=(origin:string,scope:string,parts:unknown[]):Formula=>({tag:'predicate',origin,revision:'1',scope,args:parts.map(part=>({tag:'constant' as const,origin:executionDigest(part),scope,type:'pollyaxis.execution::BoundDescription'}))});
export const executionLawStatement=(d:ExecutionLawDescription):Formula=>predicate('pollyaxis.execution::law-authority',d.reference.scope,[d.reference,d.sourceDigest,[...d.consumerScopes].sort(),d.purpose,d.checker,d.statement]);
export const completeChangeProposition=(c:CompleteChange,purpose:ExecutionLawPurpose):Formula=>predicate(`pollyaxis.execution::${purpose}`,c.before.reference.scope,[c.before.reference,c.before.digest,c.before.knownOrigins,c.description,c.afterReference,c.afterDigest,c.afterKnownOrigins]);
export function checkExecutionProof(proof:ExecutionProof|undefined,expected:Formula,context:ProofContext):ExecutionResult<boolean> {
 if(!proof||!Array.isArray(proof.nodes)||!nonempty(proof.target))return executionFailure('unresolved','Independent proof evidence is absent','proof');
 try {
  const checked=verifyProof(proof.nodes,proof.target,expected,{...context,assumptions:{}});
  if(checked.status!=='established'||checked.usedAssumptions.length)return executionFailure(checked.category==='engine-failure'?'engine-failure':checked.status==='established'?'invalid':checked.status,checked.reason??'Conditional or incomplete evidence cannot establish authority','proof');
  return executionEstablished(true);
 }catch(error){return executionFailure('engine-failure',error instanceof Error?error.message:String(error),'proof');}
}
/** Admission pins the actual independently selected checker as well as its full
 * origin/revision/scope/source/statement. A caller-supplied Boolean is no proof. */
export function admitExecutionLaw(description:ExecutionLawDescription,proof:ExecutionProof,consumer:Omit<ExecutionConsumer,'laws'>):ExecutionResult<ExecutionLaw> {
 if(!description||!validExecutionReference(description.reference)||!validExecutionReference(description.checker)||!nonempty(description.sourceDigest)||!Array.isArray(description.consumerScopes)||!description.consumerScopes.every(nonempty)||!description.consumerScopes.includes(consumer.scope)||!['meaning','preservation','continuity','resources','observation','governance','evidence-transfer','provider'].includes(description.purpose)||validateFormula(description.statement))return executionFailure('invalid','Execution law lacks an exact source, formed statement or admitted consumer scope','law-admission');
 const checker=consumer.checkers[executionReferenceKey(description.checker)];
 if(!checker||!sameExecutionReference(checker.reference,description.checker)||checker.sourceDigest!==description.sourceDigest||typeof checker.evaluate!=='function')return executionFailure('unresolved','Exact law checker and source revision are not admitted by the consumer','law-admission');
 const checked=checkExecutionProof(proof,executionLawStatement(description),consumer.proof);if(checked.status!=='established')return failureAs(checked);
 const law=executionFreeze({...description,key:executionDigest(description)});lawReceipts.set(law,{proof:executionFreeze(proof),evaluate:checker.evaluate});return executionEstablished(law);
}
export const isExecutionLaw=(law:unknown):law is ExecutionLaw=>!!law&&typeof law==='object'&&lawReceipts.has(law as ExecutionLaw);
export const isCompleteConfiguration=(value:unknown):value is CompleteConfiguration=>!!value&&typeof value==='object'&&configurations.has(value as CompleteConfiguration);
export function executionLawApplicable(law:ExecutionLaw,consumer:ExecutionConsumer):ExecutionResult<boolean> {
 const receipt=lawReceipts.get(law),checker=consumer.checkers[executionReferenceKey(law.checker)];
 if(!receipt||!law.consumerScopes.includes(consumer.scope)||consumer.laws[executionReferenceKey(law.reference)]!==law||!checker||!sameExecutionReference(checker.reference,law.checker)||checker.sourceDigest!==law.sourceDigest||checker.evaluate!==receipt.evaluate)return executionFailure('unresolved','Exact admitted law, source, consumer or procedure is no longer applicable','authority');
 return checkExecutionProof(receipt.proof,executionLawStatement(law),consumer.proof);
}
/** Formation only: values carry no equality, callback or resource authority. */
export function validateExecutionValue(value:NativeValue,expected?:string):string|undefined {
 const base=validateDimensionalDatum(value,expected);if(base)return base;
 const equal=(e:unknown,type:string)=>plain(e)&&e.type===type&&(e.kind==='value'||e.kind==='nominal')&&validExecutionReference(e);
 const visit=(v:NativeValue):string|undefined=>{
  if(v.tag==='bytes'&&!denseSequence(v.value))return 'Bytes contain an absent element';
  if(v.tag==='callable'&&!denseSequence(v.parameterTypes))return 'Callable has an absent parameter descriptor';
  if(v.tag==='finite-set'&&!equal(v.equality,v.elementType))return 'Finite set lacks its exact equality descriptor';
  if(v.tag==='finite-map'&&!equal(v.equality,v.keyType))return 'Finite map lacks its exact key equality descriptor';
  if(v.tag==='list'||v.tag==='finite-set'){for(const x of v.items){const error=visit(x);if(error)return error;}}
  if(v.tag==='finite-map'){for(const {key,value} of v.entries){const error=visit(key)??visit(value);if(error)return error;}}
  if(v.tag==='result')return visit(v.value);
  if(v.tag==='option'&&v.value!==null)return visit(v.value);
  return undefined;
 };
 return visit(value);
}
// Sparse host arrays skip validation callbacks and cannot denote a sequence
// of typed source occurrences, dependencies or arguments.
function denseSequence<T>(values:readonly T[]):boolean {
 if(!Array.isArray(values))return false;
 for(let index=0;index<values.length;index++)if(!Object.hasOwn(values,index))return false;
 return true;
}
/** The source description algebra has a formation boundary distinct from the
 * complete-change boundary. A constituent may refer to another occurrence in
 * the eventual description. Keep its reference until the whole is assessed.
 * Traversal order retains arrangement; it is not an execution schedule. */
function elaborateCollective(description:CollectiveDescription,complete:boolean):ExecutionResult<readonly ChangeContribution[]> {
 const result:ChangeContribution[]=[],active=new Set<object>();
 const pending:{item:CollectiveDescription;leave?:true}[]=[{item:description}];
 while(pending.length){
  const {item,leave}=pending.pop()!;
  if(leave){active.delete(item);continue;}
  if(!plain(item)||active.has(item))return executionFailure('invalid','Collective composition is malformed or cyclic','description');
  active.add(item);pending.push({item,leave:true});
  if('compose' in item){
   if(!denseSequence(item.compose)||'occurrence' in item||'operation' in item)return executionFailure('invalid','Collective composition is malformed or cyclic','description');
   for(let i=item.compose.length-1;i>=0;i--)pending.push({item:item.compose[i]});
  }else{
   if(!nonempty(item.occurrence)||!validExecutionReference(item.operation)||!denseSequence(item.arguments)||item.arguments.some(v=>validateExecutionValue(v))||!denseSequence(item.resourceUses)||item.creates!==undefined&&(!denseSequence(item.creates)||!item.creates.every(validExecutionReference))||item.requires!==undefined&&(!denseSequence(item.requires)||!item.requires.every(nonempty)))return executionFailure('invalid','Collective contribution is malformed','description');
   for(const use of item.resourceUses)if(!use||!validExecutionReference(use.resource)||!nonempty(use.permission)||!nonempty(use.capability)||!amount(use.amount)||use.consume!==undefined&&typeof use.consume!=='boolean')return executionFailure('invalid','Collective resource use is malformed','description');
   result.push(item);
  }
 }
 const ids=new Set(result.map(c=>c.occurrence));
 if(ids.size!==result.length)return executionFailure('invalid','Contributions require distinct occurrence identities; equal operations remain separate occurrences','description');
 // Check cycles over the declared strict dependency relation, not the order of
 // the description. External endpoints remain open during source formation.
 const dependants=new Map<string,string[]>([...ids].map(id=>[id,[]])),degree=new Map<string,number>([...ids].map(id=>[id,0]));
 for(const contribution of result)for(const dependency of new Set(contribution.requires??[])){
  if(!ids.has(dependency)){
   if(complete)return executionFailure('invalid','Contribution dependency names no occurrence in this complete change','dependency');
   continue;
  }
  dependants.get(dependency)!.push(contribution.occurrence);degree.set(contribution.occurrence,degree.get(contribution.occurrence)!+1);
 }
 const ready=[...ids].filter(id=>degree.get(id)===0);
 for(let i=0;i<ready.length;i++)for(const dependant of dependants.get(ready[i])!){const remaining=degree.get(dependant)!-1;degree.set(dependant,remaining);if(remaining===0)ready.push(dependant);}
 if(ready.length!==ids.size)return executionFailure('invalid','Strict contribution dependency cycle','dependency');
 return executionEstablished(executionFreeze(result));
}
/** Form a description, without assuming every dependency is already present. */
export function formCollective(description:CollectiveDescription):ExecutionResult<readonly ChangeContribution[]> {return elaborateCollective(description,false);}
/** Close the declared dependency extent at the complete-change boundary. */
export function flattenCollective(description:CollectiveDescription):ExecutionResult<readonly ChangeContribution[]> {return elaborateCollective(description,true);}
// Use the same strict order for validating snapshots and projecting transitions.
function causalClosure(ids:Set<string>,edges:ObservationBundle['precedes']){
 const reach=new Map([...ids].map(id=>[id,new Set<string>()]));
 for(const [from,to] of edges)reach.get(from)!.add(to);
 for(const pivot of ids)for(const from of ids)if(reach.get(from)!.has(pivot))for(const to of reach.get(pivot)!)reach.get(from)!.add(to);
 return reach;
}
// On an assessed snapshot retain every earlier endpoint comparable to a new
// event. Restrict the closed order, then store its unique cover edges. Paths
// through earlier events survive even if the incoming edge list was reduced.
function transitionObservations(before:ObservationBundle,after:ObservationBundle):ObservationBundle{
 const prior=new Set(before.events.map(e=>e.occurrence)),events=after.events.filter(e=>!prior.has(e.occurrence));
 if(!events.length||!after.precedes.length)return {events,boundary:[],precedes:[]};
 const fresh=new Set(events.map(e=>e.occurrence)),extent=new Set(fresh);
 const order=causalClosure(new Set(after.events.map(e=>e.occurrence)),after.precedes);
 for(const [a,targets] of order)for(const b of targets)if(fresh.has(a)||fresh.has(b)){extent.add(a);extent.add(b);}
 const boundary=before.events.filter(e=>extent.has(e.occurrence));
 const incident:[string,string][]=[],inherited:[string,string][]=[];
 for(const a of extent){
  const targets=[...order.get(a)!].filter(b=>extent.has(b));
  for(const b of targets)if(!targets.some(c=>order.get(c)!.has(b))){
   (fresh.has(a)||fresh.has(b)?incident:inherited).push([a,b]);
  }
 }
 const compare=([a,b]:[string,string],[c,d]:[string,string])=>exactOrder(a,c)||exactOrder(b,d);
 return {events,boundary,precedes:[...incident.sort(compare),...inherited.sort(compare)]};
}
export function observationBundleKey(bundle:ObservationBundle):ExecutionResult<string> {
 if(!bundle||!Array.isArray(bundle.events)||!Array.isArray(bundle.precedes))return executionFailure('invalid','Observation bundle is malformed','observation');
 const ids=new Set<string>();
 if(bundle.boundary!==undefined&&!Array.isArray(bundle.boundary))return executionFailure('invalid','Observation boundary is malformed','observation');
 for(const event of [...bundle.events,...(bundle.boundary??[])]){if(!event||!nonempty(event.occurrence)||ids.has(event.occurrence)||!validExecutionReference(event.interface)||!validExecutionReference(event.subject)||validateExecutionValue(event.payload))return executionFailure('invalid','Observation occurrences, payloads and subjects must be formed and distinct','observation');ids.add(event.occurrence);}
 for(const edge of bundle.precedes)if(!Array.isArray(edge)||edge.length!==2||!ids.has(edge[0])||!ids.has(edge[1]))return executionFailure('invalid','Observation precedence has an unknown endpoint','observation');
 const reach=causalClosure(ids,bundle.precedes);
 if([...ids].some(id=>reach.get(id)!.has(id)))return executionFailure('invalid','Strict observation dependency cycle','observation');
 return executionEstablished(executionDigest({events:[...bundle.events].sort((a,b)=>exactOrder(a.occurrence,b.occurrence)),boundary:[...(bundle.boundary??[])].sort((a,b)=>exactOrder(a.occurrence,b.occurrence)),precedes:[...reach].flatMap(([from,tos])=>[...tos].map(to=>[from,to])).sort(([a,b],[c,d])=>exactOrder(a,c)||exactOrder(b,d))}));
}

type Amount={n:bigint;d:bigint};
const gcd=(a:bigint,b:bigint):bigint=>b===0n?a:gcd(b,a%b);
function amount(x:unknown):Amount|undefined {
 if(typeof x!=='string'||!/^(0|[1-9][0-9]*)(\/[1-9][0-9]*)?$/.test(x))return;
 const [n,d='1']=x.split('/'),r={n:BigInt(n),d:BigInt(d)};if(gcd(r.n,r.d)!==1n||x.includes('/')&&r.d===1n)return;return r;
}
const plus=(a:Amount,b:Amount):Amount=>{const n=a.n*b.d+b.n*a.d,d=a.d*b.d,g=gcd(n,d);return {n:n/g,d:d/g};};
const cmp=(a:Amount,b:Amount)=>a.n*b.d-b.n*a.d;
const minus=(a:Amount,b:Amount):Amount=>{const n=a.n*b.d-b.n*a.d,d=a.d*b.d,g=gcd(n,d);return {n:n/g,d:d/g};};
const zero:Amount={n:0n,d:1n},one:Amount={n:1n,d:1n};
/** Copying a resource handle cannot multiply its permission. Quantities are
 * exact canonical rationals, and the permission's selected algebra is retained. */
export function checkResourceUses(before:ConfigurationData,after:ConfigurationData,description:readonly ChangeContribution[]):ExecutionResult<boolean> {
 const resources=new Map(before.resources.map(r=>[executionReferenceKey(r.reference),r]));
 // H.4. An update of the backend slot cannot reopen a closed origin.
 for(const next of after.resources){
  const old=resources.get(executionReferenceKey(next.reference));
  if(old&&!old.valid&&next.valid)return executionFailure('refuted','A closed resource origin cannot become valid again','resources');
 }
 const permissionIds=new Set<string>(),totals=new Map<string,{permission:RuntimePermission;used:Amount;consumed:Amount}>();
 for(const resource of before.resources)for(const p of resource.permissions){if(permissionIds.has(p.id))return executionFailure('invalid','Permission identity is duplicated','resources');permissionIds.add(p.id);}
 for(const contribution of description)for(const use of contribution.resourceUses){
  const resource=resources.get(executionReferenceKey(use.resource));if(!resource||!resource.valid)return executionFailure('refuted','Resource origin is absent or no longer valid','resources');
  const permission=resource.permissions.find(p=>p.id===use.permission&&sameExecutionReference(p.resource,use.resource));
  if(!permission||!permission.valid||permission.capability!==use.capability)return executionFailure('refuted','Exact capability is not granted by this resource permission','resources');
  const a=amount(use.amount),available=amount(permission.amount);if(!a||!available||a.n===0n)return executionFailure('invalid','Resource use requires a canonical positive exact quantity','resources');
  if(cmp(a,available)>0n)return executionFailure('refuted','One use exceeds the granted permission amount','resources');
  if(permission.algebra==='exclusive'&&cmp(a,one)!==0n)return executionFailure('refuted','Each exclusive use requires the whole indivisible permission','resources');
  const total=totals.get(permission.id)??{permission,used:zero,consumed:zero};total.used=plus(total.used,a);if(use.consume)total.consumed=plus(total.consumed,a);totals.set(permission.id,total);
  if(permission.algebra==='persistent'&&use.consume)return executionFailure('refuted','Persistent authority cannot be consumed by an undeclared conversion','resources');
 }
 for(const {permission,used,consumed} of totals.values()){
  const available=amount(permission.amount)!;
  if(permission.algebra!=='persistent'&&cmp(used,available)>0n)return executionFailure('refuted','Joint uses exceed the exact permission algebra','resources');
  if(permission.algebra==='exclusive'&&(cmp(used,one)!==0n||cmp(available,one)!==0n||consumed.n!==0n))return executionFailure('refuted','Exclusive permission permits exactly one use','resources');
  if(permission.algebra==='consumable'&&cmp(consumed,used)!==0n)return executionFailure('refuted','Consumable authority must be consumed by the complete change','resources');
  if(consumed.n>0n){
   const resulting=after.resources.flatMap(r=>r.permissions).find(p=>p.id===permission.id),remaining=minus(available,consumed);
   if(remaining.n===0n){if(resulting?.valid&&amount(resulting.amount)?.n!==0n)return executionFailure('refuted','Consumed authority remains usable in the proposed configuration','resources');}
   else if(!resulting||!sameExecutionReference(resulting.resource,permission.resource)||resulting.capability!==permission.capability||resulting.algebra!==permission.algebra||!amount(resulting.amount)||cmp(amount(resulting.amount)!,remaining)!==0n)return executionFailure('refuted','Permission remainder differs from the exact collective consumption','resources');
  }
 }
 return executionEstablished(true);
}
export const executionIdentityKind=(category:'occurrence'|'resource'|'term'|'nominal',descriptor?:NativeReference|string):string=>category+(descriptor===undefined?'':':'+(typeof descriptor==='string'?descriptor:executionReferenceKey(descriptor)));
const originKind=(data:ConfigurationData,reference:NativeReference):string|undefined=>(data.nominalIdentities??[]).some(i=>sameExecutionReference(i.reference,reference))?executionIdentityKind('nominal',(data.nominalIdentities??[]).find(i=>sameExecutionReference(i.reference,reference))!.kind):data.occurrences.some(o=>sameExecutionReference(o.reference,reference))?executionIdentityKind('occurrence',data.occurrences.find(o=>sameExecutionReference(o.reference,reference))!.kind):data.resources.some(r=>sameExecutionReference(r.reference,reference))?executionIdentityKind('resource'):data.occurrences.flatMap(o=>o.terms).some(t=>t.identity&&sameExecutionReference(t.identity,reference))?executionIdentityKind('term',data.occurrences.flatMap(o=>o.terms).find(t=>t.identity&&sameExecutionReference(t.identity,reference))!.type):undefined;
const allOrigins=(data:ConfigurationData):NativeReference[]=>[...(data.nominalIdentities??[]).map(i=>i.reference),...data.occurrences.map(o=>o.reference),...data.resources.map(r=>r.reference),...data.occurrences.flatMap(o=>o.terms.flatMap(t=>t.identity?[t.identity]:[]))];
const governingReferences=(data:ConfigurationData):NativeReference[]=>[...data.conditions,...data.occurrences.flatMap(o=>[...o.conditions,...o.terms.flatMap(t=>t.condition?[t.condition]:[])])];
export function validateConfiguration(data:ConfigurationData,scope:string):ExecutionResult<boolean> {
 const bad=(reason:string)=>executionFailure<boolean>('invalid',reason,'well-formedness');
 if(!plain(data)||!plain(data.values)||!nonempty(scope)||!['occurrences','conditions','evidence','resources','cancellations'].every(k=>Array.isArray((data as unknown as Record<string,unknown>)[k])))return bad('Complete configuration fields are missing');
 try {
  for(const [key,value] of Object.entries(data.values))if(!nonempty(key)||validateExecutionValue(value))return bad('Configuration contains a malformed native value');
  const origins=new Set<string>(),register=(r:NativeReference)=>{if(!validExecutionReference(r)||r.scope!==scope||origins.has(r.origin))return false;origins.add(r.origin);return true;};
  if(data.nominalIdentities!==undefined&&!Array.isArray(data.nominalIdentities))return bad('Nominal identity extent is malformed');
  for(const identity of data.nominalIdentities??[])if(!identity||!register(identity.reference)||!validExecutionReference(identity.kind)||!nonempty(identity.type)||validateExecutionValue(identity.description))return bad('Nominal identity kind, descriptor or description is malformed');
  for(const o of data.occurrences){
   if(!plain(o)||!register(o.reference)||!validExecutionReference(o.kind)||typeof o.exists!=='boolean'||!nonempty(o.activity)||!Array.isArray(o.participation)||!Array.isArray(o.terms)||!denseSequence(o.conditions)||!o.conditions.every(validExecutionReference)||new Set(o.conditions.map(executionReferenceKey)).size!==o.conditions.length||o.state!==undefined&&validateExecutionValue(o.state))return bad('Occurrence lacks its exact identity, interpretation or formed projections');
   if(o.participationStatus==='symbolic'){
    if(o.participation.length||!participationRuns(o.participationDescription)||validateExecutionValue(o.participationDescription!))return bad('Expected one exact affine participation map');
   }else if(o.participationStatus!==undefined&&!['complete','unresolved'].includes(o.participationStatus)||o.participationDescription!==undefined&&(o.participationStatus!=='unresolved'||validateExecutionValue(o.participationDescription)))return bad('Incomplete participation requires a well-formed unresolved description');
   const indices=new Set<string>();for(const p of o.participation){if(!p||!nonempty(p.index)||indices.has(p.index)||!nonempty(p.role)||!p.target||('tag' in p.target?validateExecutionValue(p.target as NativeValue):!validExecutionReference(p.target)))return bad('Participation requires distinct local indices and formed targets');indices.add(p.index);}
   const terms=new Set<string>();for(const t of o.terms){if(!t||!nonempty(t.origin)||terms.has(t.origin)||!nonempty(t.type)||!validExecutionReference(t.domain)||typeof t.applicable!=='boolean'||t.value!==undefined&&validateExecutionValue(t.value,t.type)||t.defined!==undefined&&(t.defined!==false||!t.applicable||t.value!==undefined)||!t.applicable&&t.value!==undefined||t.identity!==undefined&&!register(t.identity)||t.condition!==undefined&&!validExecutionReference(t.condition))return bad('Term identity, domain, applicability or exact value descriptor is malformed');terms.add(t.origin);}
  }
  const permissions=new Set<string>();for(const r of data.resources){if(!r||!register(r.reference)||validateExecutionValue(r.state)||typeof r.valid!=='boolean'||!Array.isArray(r.permissions))return bad('Resource origin, state or validity is malformed');for(const p of r.permissions){if(!p||!nonempty(p.id)||permissions.has(p.id)||!validExecutionReference(p.resource)||!sameExecutionReference(p.resource,r.reference)||!nonempty(p.capability)||!['persistent','exclusive','consumable','divisible'].includes(p.algebra)||!amount(p.amount)||typeof p.valid!=='boolean'||p.algebra==='exclusive'&&cmp(amount(p.amount)!,one)!==0n)return bad('Resource permission is malformed or duplicated');permissions.add(p.id);}}
  if(!denseSequence(data.conditions)||data.conditions.some(r=>!validExecutionReference(r))||new Set(data.conditions.map(executionReferenceKey)).size!==data.conditions.length)return bad('Governing condition references must be exact and distinct');
  const ids=new Set<string>();for(const e of data.evidence){if(!e||!nonempty(e.id)||ids.has(e.id)||!nonempty(e.scope)||!nonempty(e.configuration)||!['established','unresolved'].includes(e.status)||validateFormula(e.proposition)||!denseSequence(e.dependencies)||!formedPlan(e))return bad('Evidence claim, scope, provenance or status is malformed');ids.add(e.id);const dependencies=new Set<string>();for(const d of e.dependencies){const key=`${d?.kind}:${d?.origin}`;if(!d||!['value','occurrence','condition','resource','identity','cancellation','scope'].includes(d.kind)||!nonempty(d.origin)||!nonempty(d.digest)||dependencies.has(key))return bad('Evidence dependencies must be formed and distinct');dependencies.add(key);}for(const p of [e.proof,e.applicabilityProof,e.dependencyProof,e.transferProof])if(p!==undefined&&(!p||!denseSequence(p.nodes)||!nonempty(p.target)))return bad('Evidence proof descriptor is malformed');}
  if(data.observations?.boundary?.length)return bad('A complete configuration stores complete observations, not an unbound transition boundary');
  const observed=observationBundleKey(data.observations);if(observed.status!=='established')return failureAs(observed);
  const cancellations=new Set<string>();for(const c of data.cancellations){if(!c||!nonempty(c.occurrence)||!nonempty(c.target)||cancellations.has(c.occurrence)||!denseSequence(c.consequences)||!c.consequences.every(nonempty)||!['requested','accepted-before-effect','requested-after-irreversible-effect','completed','rejected','unresolved'].includes(c.state))return bad('Cancellation occurrence or consequence state is malformed');cancellations.add(c.occurrence);}
  return executionEstablished(true);
 }catch(error){return bad(error instanceof Error?error.message:String(error));}
}
export function executionConsumerDigest(consumer:ExecutionConsumer):string{return executionDigest({scope:consumer.scope,laws:Object.entries(consumer.laws).map(([key,law])=>[key,law.key]),checkers:consumer.checkers,proof:consumer.proof,maxChecks:consumer.maxChecks});}
function dependencyDigest(dependency:EvidenceDependency,data:ConfigurationData,scope:string):string|undefined {
 let value:unknown;switch(dependency.kind){
  case 'value':value=Object.hasOwn(data.values,dependency.origin)?data.values[dependency.origin]:undefined;break;
  case 'occurrence':value=data.occurrences.find(o=>o.reference.origin===dependency.origin);break;
  case 'identity':value=allOrigins(data).find(r=>r.origin===dependency.origin);break;
  case 'condition':{
   // Origin-only dependency names must identify exactly one distinct binding.
   const matches=governingReferences(data).filter(r=>r.origin===dependency.origin);
   if(new Set(matches.map(executionReferenceKey)).size!==1)return undefined;
   value=matches[0];break;
  }
  case 'resource':value=data.resources.find(r=>r.reference.origin===dependency.origin);break;
  case 'cancellation':value=data.cancellations.find(r=>r.occurrence===dependency.origin);break;
  case 'scope':value=scope;break;
 }
 return value===undefined?undefined:executionDigest(value);
}
export function evidenceDependency(kind:EvidenceDependency['kind'],origin:string,data:ConfigurationData,scope:string):EvidenceDependency|undefined {const dep={kind,origin,digest:''};const digest=dependencyDigest(dep,data,scope);return digest?{...dep,digest}:undefined;}
const evidenceSemanticData=(data:ConfigurationData):unknown=>({...data,evidence:data.evidence.map(e=>({id:e.id,proposition:e.proposition,scope:e.scope,dependencies:e.dependencies}))});
export const evidenceDependencyStatement=(e:RuntimeEvidence):Formula=>predicate('pollyaxis.execution::sufficient-evidence-dependencies',e.scope,[e.id,e.proposition,e.scope,e.dependencies]);
export const evidenceApplicabilityStatement=(e:RuntimeEvidence,reference:NativeReference,data:ConfigurationData):Formula=>predicate('pollyaxis.execution::evidence-applicable',e.scope,[e.id,e.proposition,e.scope,e.dependencies,reference,evidenceSemanticData(data)]);
/** Explicit transfer is scoped to the whole identified change (§9.3.1, I.6).
 * The four-argument form still describes the historical endpoint-only fact.
 * Revalidation requires the stronger goal including the flattened description
 * and retained origins. The target support excludes its own proof and verdict. */
export function evidenceTransferStatement(e:RuntimeEvidence,before:CompleteConfiguration,afterReference:NativeReference,after:ConfigurationData,description?:readonly ChangeContribution[]):Formula {
 const parts:unknown[]=[e.id,e.proposition,e.dependencies,before.reference,before.digest,afterReference,evidenceSemanticData(after)];
 if(description!==undefined)parts.push(before.knownOrigins,description);
 return predicate('pollyaxis.execution::evidence-transfer',e.scope,parts);
}
/** A change of proposition requires a different, explicit theorem. Bind the
 * same support id to its old statement and the exact Task 42 transfer goal. */
export function evidenceRebindingStatement(old:RuntimeEvidence,e:RuntimeEvidence,before:CompleteConfiguration,
 reference:NativeReference,data:ConfigurationData,description:readonly ChangeContribution[]):Formula {
 return predicate('pollyaxis.execution::evidence-rebinding',e.scope,
  [old.id,old.scope,old.proposition,old.dependencies,evidenceTransferStatement(e,before,reference,data,description)]);
}
/** Incompatible initial records are inspectable, never usable as grounds.
 * Keep the diagnostic for evidence consumers instead of converting it into
 * a construction failure or treating the empty support set as mere absence. */
export function startingEvidenceDiagnostic(before:CompleteConfiguration,consumer:ExecutionConsumer):ExecutionObligation|undefined {
 const original=initialDiagnostics.get(before);
 if(!original||before.reference.scope!==consumer.scope||consumer.proof.scope!==consumer.scope)return;
 if(evidenceAuthorities.get(before)===executionConsumerDigest(consumer))return original;
 const checked=revalidateEvidence(before.data,before.reference,consumer);
 return checked.obligations.find(o=>o.status!=='established');
}
// Replay authenticated derivations on a change of authority. The historical
// status bounds what may survive. It cannot serve as a premise of the replay.
export function currentStartingEvidence(before:CompleteConfiguration,consumer:ExecutionConsumer):readonly RuntimeEvidence[]{
 if(!isCompleteConfiguration(before)||consumer.scope!==before.reference.scope||consumer.proof.scope!==consumer.scope)return [];
 const digest=executionConsumerDigest(consumer);
 const path:CompleteConfiguration[]=[];
 let cursor:CompleteConfiguration|undefined=before;
 while(cursor&&evidenceAuthorities.get(cursor)!==digest){
  path.push(cursor);cursor=incomingPublication.get(cursor)?.before;
 }
 let accepted=new Set(cursor?.data.evidence.filter(e=>e.status==='established').map(e=>e.id));
 for(const snapshot of path.reverse()){
  const transition=incomingPublication.get(snapshot);
  if(transition){
   const receipt=publications.get(transition);
   if(!receipt||transition.after!==snapshot||receipt.machine!==configurations.get(snapshot)||
      publicationEvidence(receipt.machine,transition,receipt.authority).status!=='established')return [];
  }
  const result=revalidateEvidence(snapshot.data,snapshot.reference,consumer,transition?.before,transition?.description,accepted);
  const error=result.obligations.find(o=>o.status==='engine-failure');
  if(error)throw new Error(error.reason);
  accepted=new Set(result.evidence.filter((e,i)=>e.status==='established'&&snapshot.data.evidence[i].status==='established').map(e=>e.id));
 }
 return before.data.evidence.filter(e=>accepted.has(e.id)&&e.scope===consumer.scope&&
  e.configuration===executionReferenceKey(before.reference)&&e.dependencies.every(d=>dependencyDigest(d,before.data,consumer.scope)===d.digest));
}
function revalidateEvidence(data:ConfigurationData,reference:NativeReference,consumer:ExecutionConsumer,before?:CompleteConfiguration,
 description?:readonly ChangeContribution[],replay?:ReadonlySet<string>):{evidence:readonly RuntimeEvidence[];obligations:ExecutionObligation[]} {
 const obligations:ExecutionObligation[]=[],result:RuntimeEvidence[]=[];
 const checked=(proof:ExecutionProof|undefined,goal:Formula):boolean=>{const r=checkExecutionProof(proof,goal,consumer.proof);if(r.status==='engine-failure')obligations.push(...r.obligations);return r.status==='established';};
 let currentIds:ReadonlySet<string>=replay??new Set<string>();
 if(!replay&&before&&data.evidence.length){
  try{currentIds=new Set(currentStartingEvidence(before,consumer).map(e=>e.id));}
  catch(error){obligations.push({role:'evidence',status:'engine-failure',reason:String(error)});}
 }
 for(const offered of data.evidence){
  const current=offered.scope===consumer.scope&&offered.dependencies.every(d=>dependencyDigest(d,data,consumer.scope)===d.digest);
  const old=before?.data.evidence.find(e=>e.id===offered.id&&e.scope===offered.scope);
  const sameClaim=!!old&&formulaEqual(old.proposition,offered.proposition);
  const oldCurrent=!!old&&currentIds.has(old.id);
  const sameDependencies=!!old&&executionDigest(old.dependencies)===executionDigest(offered.dependencies);
  const provenance=(e:RuntimeEvidence)=>({...e,configuration:undefined,status:undefined});
  const sameProvenance=!!old&&executionDigest(provenance(old))===executionDigest(provenance(offered));
  // An applicability proof about a particular revision is not a frame theorem.
  const sufficient=current&&checked(offered.dependencyProof,evidenceDependencyStatement(offered));
  let established=false;
  if(current&&oldCurrent&&sameClaim&&sameDependencies&&sameProvenance&&!old?.justification&&sufficient)established=true;
  else if(current&&oldCurrent&&description!==undefined&&checked(offered.transferProof,sameClaim
    ?evidenceTransferStatement(offered,before!,reference,data,description)
    :evidenceRebindingStatement(old!,offered,before!,reference,data,description)))established=true;
  else if(current&&checked(offered.proof,offered.proposition)&&(sufficient||checked(offered.applicabilityProof,evidenceApplicabilityStatement(offered,reference,data))))established=true;
  result.push({...offered,configuration:executionReferenceKey(reference),status:established?'established':'unresolved'});
 }
 const proposal=before&&description?{before,reference,description,current:currentIds}:undefined;
 const maintained=maintainScopedEvidence(data,result,consumer,checked,obligations,proposal,replay!==undefined);
 return {evidence:executionFreeze(maintained),obligations};
}
const nextReference=(before:CompleteConfiguration):NativeReference=>({...before.reference,revision:String(BigInt(before.reference.revision)+1n)});
const aggregateStatus=(obligations:readonly ExecutionObligation[]):ExecutionStatus=>obligations.some(o=>o.status==='engine-failure')?'engine-failure':obligations.some(o=>o.status==='invalid')?'invalid':obligations.some(o=>o.status==='refuted')?'refuted':obligations.some(o=>o.status==='unresolved')?'unresolved':'established';

export class NativeExecutionMachine {
 private configuration:CompleteConfiguration;
 private readonly authority:ExecutionConsumer;
 private readonly instance:string;
 private readonly transitions_:ExecutionTransition[]=[];
 private assessing=false;
 private committing=false;
 constructor(initial:ConfigurationData,consumer:ExecutionConsumer,origin=`pollyaxis.configuration:${randomUUID()}`){
  const formed=validateConfiguration(initial,consumer.scope);if(formed.status!=='established')throw new Error(formed.reason);
  if(!nonempty(origin)||consumer.proof.scope!==consumer.scope)throw new Error('Configuration and independent consumer require the same exact scope');
  this.authority=consumer;this.instance=origin;
  const reference={origin,revision:'0',scope:consumer.scope},validated=revalidateEvidence(initial,reference,consumer);
  if(validated.obligations.some(o=>o.status==='engine-failure'))throw new Error('Initial evidence validation failed');
  this.configuration=this.snapshot({...initial,evidence:validated.evidence},reference,allOrigins(initial));
  const diagnostic=validated.obligations.find(o=>o.status!=='established');
  if(diagnostic)initialDiagnostics.set(this.configuration,executionFreeze(diagnostic));
 }
 private snapshot(data:ConfigurationData,reference:NativeReference,knownOrigins:readonly NativeReference[]):CompleteConfiguration {
  const frozen=executionFreeze(data),configuration=Object.freeze({reference:executionFreeze(reference),digest:executionDigest(frozen),data:frozen,knownOrigins:executionFreeze(knownOrigins)});
  configurations.set(configuration,this);evidenceAuthorities.set(configuration,executionConsumerDigest(this.authority));return configuration;
 }
 current():CompleteConfiguration{return this.configuration;}
 consumer():ExecutionConsumer{return this.authority;}
 withPrivateEvaluation<T>(evaluate:()=>T):T{return privateEvaluations.run(new Set([...(privateEvaluations.getStore()??[]),this]),evaluate);}
 transitions():readonly ExecutionTransition[]{return Object.freeze([...this.transitions_]);}
 prepareIdentity(creation:string,kind:string):PreparedIdentity {
  if(!nonempty(creation)||!nonempty(kind))throw new Error('Fresh identity requires its explicit creation occurrence and kind');
  const identity=executionFreeze({reference:{origin:`pollyaxis.identity:${randomUUID()}`,revision:'1',scope:this.authority.scope},creation,kind});preparedIdentities.set(identity,this);return identity;
 }
 identityPublished(reference:NativeReference):boolean{return reference.scope===this.authority.scope&&this.configuration.knownOrigins.some(r=>sameExecutionReference(r,reference));}
 prepare(description:CollectiveDescription,after:ConfigurationData,identities:readonly PreparedIdentity[]=[]):ExecutionResult<CompleteChange>{return this.prepareFrom(this.configuration,description,after,identities);}
 /** Explicit immutable starting snapshot permits pure assessment of history.
  * Only commit consults and requires the currently published starting snapshot. */
 prepareFrom(before:CompleteConfiguration,description:CollectiveDescription,after:ConfigurationData,identities:readonly PreparedIdentity[]=[]):ExecutionResult<CompleteChange> {
  if(configurations.get(before)!==this)return executionFailure('invalid','Starting snapshot is not an authenticated configuration of this consumer','starting-configuration');
  const flat=flattenCollective(description);if(flat.status!=='established')return failureAs(flat);
  const formed=validateConfiguration(after,this.authority.scope);if(formed.status!=='established')return failureAs(formed);
  if(!denseSequence(identities)||identities.some(identity=>preparedIdentities.get(identity)!==this))return executionFailure('invalid','Identity proposal was not prepared by this configuration consumer','identity');
  const afterReference=nextReference(before),revalidated=revalidateEvidence(after,afterReference,this.authority,before,flat.value!),normalised=executionFreeze({...after,evidence:revalidated.evidence});
  const afterKnownOrigins=executionFreeze([...before.knownOrigins,...allOrigins(normalised).filter(r=>!before.knownOrigins.some(k=>k.origin===r.origin))]);
  const afterDigest=executionDigest(normalised),change=Object.freeze({id:executionDigest([before.reference,before.digest,flat.value,afterDigest,afterKnownOrigins]),before,description:flat.value!,after:normalised,afterDigest,afterReference:executionFreeze(afterReference),afterKnownOrigins,identities:Object.freeze([...identities])});
  preparedChanges.set(change,this);identityOffers.set(change,[...identities]);evidenceFailures.set(change,revalidated.obligations);return executionEstablished(change);
 }
 assess(change:CompleteChange):ChangeAssessment {
  if(this.assessing){const result:ChangeAssessment=Object.freeze<ChangeAssessment>({change,status:'invalid',axes:{admissibility:'undetermined',evidence:'invalid',engine:'completed'},obligations:[{role:'assessment',status:'invalid',reason:'Reentrant assessment is not an admitted checking procedure'}],evidence:[]});assessments.set(result,{machine:this,consumerDigest:executionConsumerDigest(this.authority)});return result;}
  this.assessing=true;try{return this.assessComplete(change);}finally{this.assessing=false;}
 }
 private assessComplete(change:CompleteChange):ChangeAssessment {
  const obligations:ExecutionObligation[]=[],digest=executionConsumerDigest(this.authority);
  const add=(role:string,result:ExecutionResult<unknown>)=>{obligations.push({role,status:result.status,reason:result.reason},...result.obligations);};
  const finish=():ChangeAssessment=>{
   const status=aggregateStatus(obligations),axes:AssessmentAxes={admissibility:obligations.some(o=>o.status==='refuted')?'inadmissible':status==='established'?'admissible':'undetermined',evidence:obligations.some(o=>o.status==='invalid')?'invalid':obligations.some(o=>o.status==='unresolved'||o.status==='engine-failure')?'unresolved':'established',engine:obligations.some(o=>o.status==='engine-failure')?'failure':'completed'};
   const result=Object.freeze({change,status,axes:executionFreeze(axes),obligations:executionFreeze(obligations),evidence:change?.after?.evidence??[]});assessments.set(result,{machine:this,consumerDigest:digest});return result;
  };
  if(preparedChanges.get(change)!==this||configurations.get(change?.before)!==this){add('starting-configuration',executionFailure('invalid','Change or its immutable starting snapshot is forged'));return finish();}
  add('starting-well-formedness',validateConfiguration(change.before.data,this.authority.scope));add('resulting-well-formedness',validateConfiguration(change.after,this.authority.scope));
  if(obligations.some(o=>o.status==='invalid'))return finish();
  obligations.push(...(evidenceFailures.get(change)??[]));
  const revalidated=revalidateEvidence(change.after,change.afterReference,this.authority,change.before,change.description);obligations.push(...revalidated.obligations);
  if(executionDigest(revalidated.evidence)!==executionDigest(change.after.evidence)){add('evidence',executionFailure('unresolved','Evidence authority or applicability changed; prepare a newly scoped complete proposal'));return finish();}
  const offers=identityOffers.get(change)??[],births=allOrigins(change.after).filter(r=>!allOrigins(change.before.data).some(old=>sameExecutionReference(old,r))),declared=change.description.flatMap(c=>(c.creates??[]).map(reference=>({reference,creation:c.occurrence})));
  // The exact reference identifies its original identity category. A transfer
  // of data to a different category needs its own creation. Kind-specific
  // continuity within a category remains a separate admitted judgement.
  for(const reference of allOrigins(change.after)){
   const prior=originKind(change.before.data,reference);
   if(prior!==undefined&&prior.split(':',1)[0]!==originKind(change.after,reference)?.split(':',1)[0])
    add('identity',executionFailure('invalid','A retained origin cannot change identity category'));
  }
  for(const birth of births){const identity=offers.find(i=>sameExecutionReference(i.reference,birth));if(!identity||preparedIdentities.get(identity)!==this||change.before.knownOrigins.some(r=>r.origin===birth.origin)||!declared.some(d=>sameExecutionReference(d.reference,birth)&&d.creation===identity.creation)||identity.kind!==originKind(change.after,birth))add('identity',executionFailure('invalid','Fresh origin lacks its original creation occurrence or reuses a retained origin'));}
  if(new Set(births.map(b=>b.origin)).size!==births.length||new Set(offers.map(o=>o.reference.origin)).size!==offers.length||new Set(declared.map(d=>d.reference.origin)).size!==declared.length)add('identity',executionFailure('invalid','Whole collective creation repeats a fresh origin'));
  if(offers.some(i=>!births.some(b=>sameExecutionReference(i.reference,b)))||declared.some(d=>!births.some(b=>sameExecutionReference(b,d.reference))))add('identity',executionFailure('invalid','Declared creation and complete resulting identities differ'));
  add('resources',checkResourceUses(change.before.data,change.after,change.description));
  const required:ExecutionLawPurpose[]=['meaning','preservation','continuity','resources','observation'];
  // The carrier type is part of the domain even for an unbound term.
 const governance=(d:ConfigurationData)=>[d.conditions,d.nominalIdentities??[],d.occurrences.map(o=>[o.reference,o.kind,o.conditions,o.terms.map(t=>[t.origin,t.type,t.domain,t.condition])])];
  if(executionDigest(governance(change.before.data))!==executionDigest(governance(change.after)))required.push('governance');
  const governing=new Map(governingReferences(change.before.data).map(reference=>[executionReferenceKey(reference),reference])),purposes=new Set<ExecutionLawPurpose>();let count=0;
  for(const [key,reference] of governing){
   const law=this.authority.laws[key];if(!law||!sameExecutionReference(law.reference,reference)){add('authority',executionFailure('unresolved','Starting condition has no exact independently admitted consumer law'));continue;}
   const applicable=executionLawApplicable(law,this.authority);if(applicable.status!=='established'){add(law.purpose,applicable);continue;}purposes.add(law.purpose);
   if(++count>(this.authority.maxChecks??10000)){add(law.purpose,executionFailure('unresolved','Complete assessment exhausted its explicit checking budget'));continue;}
   try {
    const result=this.authority.checkers[executionReferenceKey(law.checker)].evaluate(change,law,this.authority);
    if(!result||!['established','refuted','invalid','unresolved','engine-failure'].includes(result.status)||!Array.isArray(result.obligations)||result.obligations.some(o=>!o||!nonempty(o.role)||!['established','refuted','invalid','unresolved','engine-failure'].includes(o.status))){add(law.purpose,executionFailure('invalid','Contract checker returned no typed evidence outcome'));continue;}
    if(result.status==='established'&&result.value!==true)add(law.purpose,executionFailure('invalid','The admitted procedure did not establish the full relation'));
    else {add(law.purpose,result);obligations.push({role:law.purpose,status:result.status,reason:result.reason,proposition:completeChangeProposition(change,law.purpose),reference:law.reference});}
   }catch(error){add(law.purpose,executionFailure('engine-failure',error instanceof Error?error.message:String(error)));}
  }
  for(const purpose of required)if(!purposes.has(purpose))add(purpose,executionFailure('unresolved',`Complete change lacks an admitted ${purpose} law in its starting configuration`));
  if(digest!==executionConsumerDigest(this.authority))add('authority',executionFailure('invalid','A checker changed the independently admitted consumer during assessment'));
  return finish();
 }
 commit(assessment:ChangeAssessment):ExecutionResult<CompleteConfiguration> {
  if(this.committing||this.assessing||privateEvaluations.getStore()?.has(this))return executionFailure('invalid','Reentrant publication during assessment or commitment is not permitted','commit');
  this.committing=true;try{return this.commitComplete(assessment);}finally{this.committing=false;}
 }
 private commitComplete(assessment:ChangeAssessment):ExecutionResult<CompleteConfiguration> {
  const receipt=assessments.get(assessment);if(!receipt||receipt.machine!==this)return executionFailure('invalid','Assessment is not an authenticated assessment of this consumer','commit');
  // A later recheck can withdraw approval. It cannot turn a failed
  // assessment into an approval on behalf of the original caller.
  if(assessment.status!=='established')return {status:assessment.status,reason:'Original assessment did not establish the complete change',obligations:assessment.obligations};
  if(assessment.obligations.some(o=>o.status!=='established'))return executionFailure('invalid','Original assessment has outstanding obligations','commit');
  if(assessment.change.before!==this.configuration||receipt.consumerDigest!==executionConsumerDigest(this.authority))return executionFailure('invalid','Starting configuration or admitted authority changed before commitment','commit');
  const fresh=this.assess(assessment.change);if(fresh.status!=='established'||fresh.obligations.some(o=>o.status!=='established'))return {status:fresh.status,reason:'Complete assessment did not establish every commitment obligation',obligations:fresh.obligations};
  if(assessment.change.before!==this.configuration||receipt.consumerDigest!==executionConsumerDigest(this.authority))return executionFailure('invalid','Starting configuration or authority changed during final assessment','commit');
  const change=assessment.change,next=this.snapshot(change.after,change.afterReference,change.afterKnownOrigins);
  if(next.digest!==change.afterDigest)return executionFailure('engine-failure','Complete assessed payload changed before publication','commit');
  const bundle=transitionObservations(change.before.data.observations,next.data.observations);
  const transition=Object.freeze({before:this.configuration,after:next,description:change.description,bundle:executionFreeze(bundle)});
  // One publication point. No private preparation, partial value/resource state,
  // tentative origin or checked-but-uncommitted observation is visible here.
  publications.set(transition,{machine:this,authority:receipt.consumerDigest,obligations:fresh.obligations});
  incomingPublication.set(next,transition);
  this.configuration=next;this.transitions_.push(transition);return executionEstablished(next,fresh.obligations);
 }
 /** Live observation is an explicitly governed operation. Its event and all
  * evidence/resource consequences commit before the projection is returned. */
 observeOccurrence(reference:NativeReference,lawReference:NativeReference,projection?:()=>ExecutionResult<boolean>):ExecutionResult<RuntimeOccurrence> {
  if(!validExecutionReference(reference)||reference.scope!==this.authority.scope||!validExecutionReference(lawReference))return executionFailure('invalid','Live observation has an unformed or foreign-scope occurrence','observation');
  const occurrence=this.configuration.data.occurrences.find(o=>sameExecutionReference(o.reference,reference));if(!occurrence)return executionFailure('unresolved','Exact relationship occurrence is unavailable in the current configuration','observation');
  const law=this.authority.laws[executionReferenceKey(lawReference)];
  if(!law||law.purpose!=='observation'||!governingReferences(this.configuration.data).some(r=>sameExecutionReference(r,lawReference)))return executionFailure('unresolved','Live observation lacks its current independently admitted observation law','observation');
  const applicable=executionLawApplicable(law,this.authority);if(applicable.status!=='established')return failureAs(applicable);
  const id=`pollyaxis.observation:${randomUUID()}`,operation={origin:'pollyaxis:Relations@0.32.4::observe',revision:'0.32.4',scope:this.authority.scope},event:ObservableEvent={occurrence:id,interface:operation,subject:reference,payload:{tag:'text',value:executionDigest(occurrence)}};
  const proposal=this.prepare({occurrence:id,operation,arguments:[],resourceUses:[]},{...this.configuration.data,observations:{events:[...this.configuration.data.observations.events,event],precedes:this.configuration.data.observations.precedes}});
  if(proposal.status!=='established')return failureAs(proposal);
  const assessment=this.assess(proposal.value!);
  if(assessment.status!=='established')return failureAs(assessment);
  // Check the private result only after authorisation. An invalid projection
  // or failed evaluator cannot leave an event behind. Commit rechecks authority.
  if(projection){
   try{
    const result=this.withPrivateEvaluation(projection);
    if(result.status!=='established')return failureAs(result);
    if(result.value!==true)return executionFailure('invalid','Missing observation projection','observation');
   }catch(error){return executionFailure('engine-failure',String(error),'observation');}
  }
  const committed=this.commit(assessment);
  return committed.status==='established'?executionEstablished(occurrence,committed.obligations):failureAs(committed);
 }
}
