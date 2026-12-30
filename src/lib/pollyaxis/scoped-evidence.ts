/** Task 49. Checked instances are edges, never evidence that their premises hold.
 * A certificate is immutable data. Only the execution consumer admits meanings. */
import {types} from 'node:util';
import {groundedClosure,verifyProof} from './proof-kernel.ts';
import {evidenceCompatibility} from './evidence.ts';
import {formulaEqual,formulaScopes,freeVariables,type Formula} from './propositions.ts';
import {executionDigest,evidenceDependency,evidenceTransferStatement,executionReferenceKey,
 type CompleteConfiguration,type ConfigurationData,type ExecutionConsumer,type ExecutionProof,
 type ExecutionObligation,type ChangeContribution,type RuntimeEvidence,type RuntimeOccurrence} from './execution.ts';
import type {NativeReference} from './interfaces.ts';

type SourceBinding={origin:string;revision:string;scope:string;definitions:Record<string,string>;authority:ExecutionProof};
export type LogicalSupport={id:string;kind:'kernel';proof:ExecutionProof;
 premises:{label:string;fact:string}[];source?:SourceBinding};
export type TextSupport={id:string;kind:'text';from:string;owner:string;checked:string[];
 witness?:string;binding:string;authority:ExecutionProof};
export type ScopedPlan={version:1;alternatives:(LogicalSupport|TextSupport)[]};
type Check=(proof:ExecutionProof|undefined,goal:Formula)=>boolean;
type Proposal={before:CompleteConfiguration;reference:NativeReference;description:readonly ChangeContribution[];current:ReadonlySet<string>};
const name=(v:unknown):v is string=>typeof v==='string'&&v.length>0;
const distinct=(xs:string[])=>xs.every(name)&&new Set(xs).size===xs.length;
const keys=(o:object,required:string[],optional:string[]=[])=>required.every(k=>Object.hasOwn(o,k))&&Object.keys(o).every(k=>required.includes(k)||optional.includes(k));
function stable(v:unknown,active=new Set<object>(),depth=0):boolean {
 if(v===null||typeof v==='string'||typeof v==='boolean'||typeof v==='number'&&Number.isSafeInteger(v))return true;
 if(typeof v!=='object'||types.isProxy(v)||depth>256||active.has(v))return false;
 const array=Array.isArray(v);
 if(array?Object.getPrototypeOf(v)!==Array.prototype:![Object.prototype,null].includes(Object.getPrototypeOf(v)))return false;
 active.add(v);
 const properties=Reflect.ownKeys(v);
 const ok=(!array||properties.length===v.length+1)&&properties.every(k=>{
  if(array&&k==='length')return true;
  const d=Object.getOwnPropertyDescriptor(v,k)!;
  return typeof k==='string'&&(!array||String(Number(k))===k&&Number.isInteger(Number(k))&&Number(k)>=0&&Number(k)<v.length)
   &&d.enumerable&&'value' in d&&stable(d.value,active,depth+1);
 });
 active.delete(v);return ok;
}
export function formedPlan(e:RuntimeEvidence):boolean {
 const field=Object.getOwnPropertyDescriptor(e,'justification');
 if(!field)return !('justification' in e);
 if(!field.enumerable||!('value' in field)||!stable(field.value))return false;
 const plan=e.justification!;
 const proof=(p:ExecutionProof)=>p&&keys(p,['nodes','target'])&&name(p.target)&&Array.isArray(p.nodes);
 return !!plan&&keys(plan,['version','alternatives'])&&plan.version===1&&Array.isArray(plan.alternatives)
  &&plan.alternatives.every(r=>!!r)&&distinct(plan.alternatives.map(r=>r.id))&&plan.alternatives.every(r=>{
   if(r.kind==='text')return keys(r,['id','kind','owner','from','binding','authority','checked'],['witness'])&&
    [r.owner,r.from,r.binding].every(name)&&(!('witness' in r)||name(r.witness))&&proof(r.authority)&&Array.isArray(r.checked)&&r.checked.every(name);
   if(r.kind!=='kernel'||!keys(r,['id','kind','proof','premises'],['source'])||!proof(r.proof)||!Array.isArray(r.premises)||
    !r.premises.every(p=>!!p&&keys(p,['label','fact'])&&name(p.fact))||!distinct(r.premises.map(p=>p.label)))return false;
   const s=r.source;
   return !('source' in r)||!!s&&keys(s,['origin','revision','scope','definitions','authority'])&&[s.origin,s.revision,s.scope].every(name)
    &&proof(s.authority)&&!!s.definitions&&typeof s.definitions==='object'&&!Array.isArray(s.definitions)&&Object.entries(s.definitions).every(([k,v])=>name(k)&&name(v));
  });
}
function authority(origin:string,scope:string,content:unknown):Formula {
 return {tag:'predicate',origin:'pollyaxis.execution::'+origin,revision:'1',scope,
  args:[{tag:'constant',origin:executionDigest(content),scope,type:'pollyaxis.execution::EvidenceInterface'}]};
}
/** Seal the declaring proof and premise schema, independently of any proposed verdict. */
export function sourceSupportStatement(scope:string,source:Omit<SourceBinding,'authority'>,proof:ExecutionProof):Formula {
 const {origin,revision,scope:declaring,definitions}=source;
 return authority('source-support',scope,[origin,revision,declaring,definitions,proof]);
}
function admissibleInference(r:LogicalSupport,e:RuntimeEvidence,index:Map<string,RuntimeEvidence>,
 consumer:ExecutionConsumer,check:Check,obligations:ExecutionObligation[]):boolean {
 const source=r.source;
 if(source&&(!Object.hasOwn(source.definitions,source.origin)||source.definitions[source.origin]!==source.revision||
   consumer.proof.allowedScopes&&!consumer.proof.allowedScopes.has(source.scope)||
   !check(source.authority,sourceSupportStatement(consumer.scope,source,r.proof))))return false;
 const assumptions:Record<string,Formula>=Object.create(null);
 for(const p of r.premises){
  const premise=index.get(p.fact);
  if(!premise||premise.scope!==e.scope)return false;
  assumptions[p.label]=premise.proposition;
 }
 // This lift only admits structural rules on closed statements. Richer domains,
 // rewriting or interpretation changes go through their own checked theorem.
 const allowed=['assumption','and-intro','and-left','and-right','or-left','or-right','implies-elim'];
 if(!r.proof.nodes.every(n=>n&&allowed.includes(n.rule)&&n.discharges===undefined&&n.data===undefined))return false;
 const result=verifyProof(r.proof.nodes,r.proof.target,e.proposition,{
  scope:consumer.scope,assumptions,trusted:{},allowedRoots:new Set(),ruleOrigins:consumer.proof.ruleOrigins,
  maxNodes:consumer.proof.maxNodes,allowedScopes:consumer.proof.allowedScopes
 });
 if(result.category==='engine-failure')obligations.push({role:'evidence',status:'engine-failure',reason:result.reason});
 return result.status==='established'&&!result.usedTrust.length&&result.usedAssumptions.length===r.premises.length&&
  result.usedAssumptions.every(k=>Object.hasOwn(assumptions,k))&&r.premises.length>0;
}

// Quantified text profile. The symbol denotes the nonempty text at one identified
// participation index. Bind P as well as D to the exact version of the mapping.
const frame=(o:RuntimeOccurrence,d:ConfigurationData)=>[o.reference,o.kind,o.conditions,d.conditions,
 o.terms.map(t=>[t.origin,t.type,t.domain,t.identity,t.condition]),d.nominalIdentities??[]];
export function textRuleStatement(o:RuntimeOccurrence,d:ConfigurationData):Formula {
 return authority('indexed-text-rule',o.reference.scope,frame(o,d));
}
export function textClaim(o:RuntimeOccurrence,d:ConfigurationData,tag:'forall'|'exists'):Formula {
 const scope=o.reference.scope,revision=executionDigest([frame(o,d),o.participationStatus??'complete',o.participation,o.participationDescription]);
 const binder={tag:'variable' as const,origin:'i',type:'pollyaxis.execution::LocalIndex',scope};
 return {tag,binder,domain:{origin:executionReferenceKey(o.reference),revision,scope,elementType:binder.type},
  body:{tag:'predicate',origin:'pollyaxis.execution::nonempty-text-at',revision,scope,args:[binder]}};
}
export function textTransferBinding(e:RuntimeEvidence,before:CompleteConfiguration,reference:NativeReference,
 data:ConfigurationData,description:readonly ChangeContribution[],r:Omit<TextSupport,'binding'>):string {
 return executionDigest([1,evidenceTransferStatement(e,before,reference,data,description),r.id,r.from,r.owner,r.checked,r.witness,r.authority]);
}
type Decision='established'|'refuted'|'unresolved';
function textTransport(r:TextSupport,e:RuntimeEvidence,d:ConfigurationData,c:Proposal,check:Check):Decision {
 const old=c.before.data.evidence.find(x=>x.id===r.from);
 const left=c.before.data.occurrences.find(o=>o.reference.origin===r.owner);
 const right=d.occurrences.find(o=>o.reference.origin===r.owner);
 const q=e.proposition.tag;
 if(!left?.exists||!right?.exists||!old||!c.current.has(r.from)||old.scope!==e.scope||
   (q!=='forall'&&q!=='exists')||executionDigest(frame(left,c.before.data))!==executionDigest(frame(right,d))||
   !check(r.authority,textRuleStatement(left,c.before.data))||
   !formulaEqual(old.proposition,textClaim(left,c.before.data,q))||!formulaEqual(e.proposition,textClaim(right,d,q))||
   textTransferBinding(e,c.before,c.reference,d,c.description,r)!==r.binding)return 'unresolved';
 const exact=(fact:RuntimeEvidence,data:ConfigurationData)=>executionDigest(fact.dependencies)===
  executionDigest([evidenceDependency('occurrence',r.owner,data,e.scope)]);
 if(!exact(old,c.before.data)||!exact(e,d)||left.participationStatus==='symbolic'||right.participationStatus==='symbolic')return 'unresolved';
 const rows=(o:RuntimeOccurrence)=>new Map(o.participation.map(p=>[p.index,'tag' in p.target&&p.target.tag==='text'?p.target.value:undefined]));
 const a=rows(left),b=rows(right);
 if(q==='exists'){
  // An old existential statement by itself need not identify the surviving witness.
  const w=r.witness;
  return w&&r.checked.length===0&&a.get(w)&&a.get(w)===b.get(w)?'established':'unresolved';
 }
 if([...b.values()].includes(''))return 'refuted';
 if(r.witness!==undefined||!distinct(r.checked)||right.participationStatus==='unresolved'||left.participationStatus==='unresolved')return 'unresolved';
 const needed=[...b.keys()].filter(i=>!a.has(i)||a.get(i)!==b.get(i));
 if(needed.length!==r.checked.length||!needed.every(i=>r.checked.includes(i))||[...b.values()].includes(undefined))return 'unresolved';
 // Unchanged indices use the grounded old universal. Only the uncovered
 // instances need new positive checks. A known counterexample takes priority.
 return needed.every(i=>!!b.get(i))?'established':'unresolved';
}

/** Rebuild only from independently checked roots and complete rule instances.
 * The proposed status and any previous graph closure play no part in this step. */
export function maintainScopedEvidence(data:ConfigurationData,base:RuntimeEvidence[],consumer:ExecutionConsumer,
 check:Check,obligations:ExecutionObligation[],proposal?:Proposal,replay=false):RuntimeEvidence[]{
 if(!base.length)return base;
 const index=new Map(base.map(e=>[e.id,e]));
 const roots=new Set(base.filter(e=>e.status==='established').map(e=>e.id));
 const rules:{conclusion:string;premises:string[]}[]=[];
 const negative=new Map<string,Formula>();
 for(const [i,e] of base.entries()){
  if(replay&&data.evidence[i].status!=='established'||e.scope!==consumer.scope||consumer.proof.scope!==consumer.scope||
   consumer.proof.allowedScopes&&[...formulaScopes(e.proposition)].some(s=>!consumer.proof.allowedScopes!.has(s))||
   e.dependencies.some(dep=>evidenceDependency(dep.kind,dep.origin,data,consumer.scope)?.digest!==dep.digest)){
   roots.delete(e.id);continue;
  }
  if(!e.justification||freeVariables(e.proposition).size)continue;
  for(const r of e.justification.alternatives){
   if(r.kind==='kernel'){
    if(admissibleInference(r,e,index,consumer,check,obligations))
     rules.push({conclusion:e.id,premises:r.premises.map(p=>p.fact)});
   }else if(proposal){
    const verdict=textTransport(r,e,data,proposal,check);
    if(verdict==='established')roots.add(e.id);
    if(verdict==='refuted')negative.set(e.id,{tag:'not',arg:e.proposition});
   }
  }
 }
 const proved=groundedClosure(roots,rules);
 const known=[...proved].map(k=>index.get(k)!.proposition).concat([...negative.values()]);
 const compatibility=evidenceCompatibility(known);
 if(compatibility!=='established'){
  obligations.push({role:'evidence',status:compatibility,reason:compatibility==='invalid'
   ?'Contradictory applicable evidence in the same configuration and consumer scope'
   :'Compatibility of the proposed evidence was not established within the bounded profile'});
  proved.clear();
 }
 return base.map(e=>({...e,status:proved.has(e.id)?'established':'unresolved'}));
}
