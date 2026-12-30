/** U-28: finite exact structural boundary for a complete admitted change.
 * This is a particular preservation interpretation, not a universal frame
 * inference procedure. Meaning, continuity, governance, resources, evidence
 * and observation remain separately required by NativeExecutionMachine.
 */
import {isDeepStrictEqual} from 'node:util';
import {
 executionDigest,executionFreeze,executionFailure,executionEstablished,
 executionReferenceKey,validExecutionReference,executionLawApplicable,
 type ConfigurationData,type ExecutionChecker,type ExecutionLawDescription
} from './execution.ts';
import type {NativeReference} from './interfaces.ts';

const sections=['values','relationship','participation','terms','relationship-conditions','conditions','nominal','resources','evidence','events','causality','observation-boundary','cancellations','retained-origins','inventory-order','uninterpreted'] as const;
type Section=typeof sections[number];
/** Selector denotes an exact named subject or all subjects in a semantic
 * category (optionally restricted to a declared relationship kind). */
export type PreservationScope={section:Section;owner?:string;kind?:NativeReference};
export type IntegerClause={terms:readonly {side:'before'|'after';value:string;coefficient:bigint}[];equals:bigint};
export type ContributionPreservation={operation:NativeReference;preserve:readonly PreservationScope[];clauses:readonly IntegerClause[]};
export type WholeChangeRule={
 variation:readonly PreservationScope[];
 preserve:readonly PreservationScope[];
 clauses:readonly IntegerClause[];
 contributions:readonly ContributionPreservation[];
};
type Row={section:Section;owner:string;kind?:NativeReference;value:unknown};
const text=(x:unknown):x is string=>typeof x==='string'&&x.length>0;
const keys=(v:object,allowed:readonly string[])=>!!v&&typeof v==='object'&&!Array.isArray(v)&&Object.keys(v).every(k=>allowed.includes(k));
function dense<T>(xs:readonly T[]):boolean{
 return Array.isArray(xs)&&Array.from({length:xs.length},(_,i)=>Object.hasOwn(xs,i)).every(Boolean);
}
const key=(r:NativeReference)=>executionReferenceKey(r);
const same=(a:NativeReference,b:NativeReference)=>key(a)===key(b);
const relationSections:readonly Section[]=['relationship','participation','terms','relationship-conditions'];
function formedScope(s:PreservationScope,scope:string):boolean{
 return keys(s,['section','owner','kind'])&&sections.includes(s.section)&&s.section!=='uninterpreted'&&(s.owner===undefined||text(s.owner))&&
 (s.kind===undefined||relationSections.includes(s.section)&&validExecutionReference(s.kind)&&s.kind.scope===scope);
}
function formedClause(c:IntegerClause):boolean{
 return keys(c,['terms','equals'])&&typeof c.equals==='bigint'&&dense(c.terms)&&c.terms.every(t=>keys(t,['side','value','coefficient'])&&
 (t.side==='before'||t.side==='after')&&text(t.value)&&typeof t.coefficient==='bigint');
}
function formedRule(rule:WholeChangeRule,scope:string):boolean{
 const scopes=(s:readonly PreservationScope[])=>dense(s)&&s.every(x=>formedScope(x,scope));
 const clauses=(c:readonly IntegerClause[])=>dense(c)&&c.every(formedClause);
 return keys(rule,['variation','preserve','clauses','contributions'])&&scopes(rule.variation)&&scopes(rule.preserve)&&clauses(rule.clauses)&&
 dense(rule.contributions)&&rule.contributions.every(c=>keys(c,['operation','preserve','clauses'])&&validExecutionReference(c.operation)&&
 c.operation.scope===scope&&scopes(c.preserve)&&clauses(c.clauses))&&
 new Set(rule.contributions.map(c=>key(c.operation))).size===rule.contributions.length;
}
/** Complete view under this exact structural interpretation. Presence and
 * relationship identity are separate from participation and term inventories.
 * The normalised evidence configuration stamp is bookkeeping; its binding is
 * checked independently by the machine and all other evidence fields remain.
 */
function rows(data:ConfigurationData,origins:readonly NativeReference[]):Map<string,Row>{
 const out=new Map<string,Row>();
 const add=(section:Section,owner:string,value:unknown,kind?:NativeReference)=>{
  const k=JSON.stringify([section,owner]);if(out.has(k))throw new Error('Duplicate semantic subject');
  out.set(k,{section,owner,kind,value});
 };
 for(const [name,v] of Object.entries(data.values))add('values',name,v);
 for(const o of data.occurrences){
  const owner=key(o.reference),{participation,participationStatus,participationDescription,terms,conditions,...record}=o;
  add('relationship',owner,record,o.kind);
  add('participation',owner,{participation,participationStatus,participationDescription},o.kind);
  add('terms',owner,terms,o.kind);
  add('relationship-conditions',owner,conditions,o.kind);
 }
 // List position, repeated participation, and causal representation are exact
 // observations for this scoped contract, not imposed on every interpretation.
 add('conditions','inventory',data.conditions);
 for(const i of data.nominalIdentities??[])add('nominal',key(i.reference),i);
 for(const r of data.resources)add('resources',key(r.reference),r);
 for(const e of data.evidence){
  const {configuration,...record}=e;
  if(!text(configuration))throw new Error('Evidence snapshot binding absent');
  add('evidence',e.id,record);
 }
 add('events','inventory',data.observations.events);
 add('causality','inventory',data.observations.precedes);
 add('observation-boundary','inventory',data.observations.boundary);
 add('cancellations','inventory',data.cancellations);
 add('retained-origins','inventory',origins);
 // Preserve exact declared inventory order separately from the contents of
 // each identified record. An admitted rule can permit this view to vary.
 add('inventory-order','relationship',data.occurrences.map(o=>key(o.reference)));
 add('inventory-order','nominal',(data.nominalIdentities??[]).map(o=>key(o.reference)));
 add('inventory-order','resources',data.resources.map(o=>key(o.reference)));
 add('inventory-order','evidence',data.evidence.map(o=>o.id));
 // Unexpected representation data cannot silently evade the boundary. It
 // remains opaque and fixed under this exact view, absent explicit authority.
 const {values:_values,occurrences:_occurrences,nominalIdentities:_nominalIdentities,conditions:_conditions,evidence:_evidence,resources:_resources,observations,cancellations:_cancellations,...other}=data;
 const {events:_events,precedes:_precedes,boundary:_boundary,...otherObservations}=observations;
 add('uninterpreted','configuration',other);
 add('uninterpreted','observations',otherObservations);
 return out;
}
function matches(s:PreservationScope,r:Row):boolean{
 return r.section===s.section&&(s.owner===undefined||s.owner===r.owner)&&
 (s.kind===undefined||r.kind!==undefined&&same(s.kind,r.kind));
}
function relates(s:PreservationScope,a:Row|undefined,b:Row|undefined,mode:'permit'|'preserve'):boolean{
 // A change of interpretation must not escape a preservation clause by
 // changing kind. Permission must cover both occupied endpoints.
 return mode==='permit'?(!a||matches(s,a))&&(!b||matches(s,b)):
 (!!a&&matches(s,a))|| (!!b&&matches(s,b));
}
/** Factory admits a precisely stated boundary through the existing independent
 * proof kernel. No proposal or new resulting condition supplies this authority.
 */
export function wholeChangeContract(reference:NativeReference,checker:NativeReference,rule:WholeChangeRule){
 if(!validExecutionReference(reference)||!validExecutionReference(checker)||reference.scope!==checker.scope||
 same(reference,checker)||!formedRule(rule,reference.scope))throw new TypeError('Malformed whole-change preservation contract');
 const contract=executionFreeze(rule),sourceDigest=executionDigest(['whole-change/1',reference,checker,contract]);
 const description:ExecutionLawDescription=executionFreeze({reference,checker,purpose:'preservation',sourceDigest,
 consumerScopes:[reference.scope],statement:{tag:'atom',origin:'pollyaxis:whole-change/1:'+sourceDigest}});
 const evaluate:ExecutionChecker['evaluate']=(change,law,consumer)=>{
  const fail=(status:'refuted'|'invalid'|'unresolved',reason:string)=>executionFailure<boolean>(status,reason,'whole-change');
  if(consumer.scope!==reference.scope||law.key!==executionDigest(description)||
   !change.before.data.conditions.some(r=>same(r,reference))||
   executionLawApplicable(law,consumer).status!=='established')
   return fail('unresolved','Exact whole-change contract is not admitted in the starting context');
  const preserve=[...contract.preserve],clauses=[...contract.clauses];
  for(const c of change.description){
   const part=contract.contributions.find(p=>same(p.operation,c.operation));
   if(!part)return fail('unresolved','No preservation interpretation for this contribution operation');
   preserve.push(...part.preserve);clauses.push(...part.clauses);
  }
  // Evaluate the whole boundary against the union of the semantic subjects,
  // not against independently proposed results for any constituent.
  const a=rows(change.before.data,change.before.knownOrigins),b=rows(change.after,change.afterKnownOrigins);
  for(const k of new Set([...a.keys(),...b.keys()])){
   const x=a.get(k),y=b.get(k);
   if(isDeepStrictEqual(x,y))continue;
   if(preserve.some(s=>relates(s,x,y,'preserve')))return fail('refuted','Explicit preservation clause violated: '+k);
   if(!contract.variation.some(s=>relates(s,x,y,'permit')))return fail('refuted','Outside complete permitted variation: '+k);
  }
  for(const c of clauses){
   let value=0n;
   for(const t of c.terms){
    const v=(t.side==='before'?change.before.data:change.after).values[t.value];
    if(!v||v.tag!=='integer')return fail('unresolved','Required integer clause lacks its exact typed operand: '+t.value);
    value+=t.coefficient*v.value;
   }
   if(value!==c.equals)return fail('refuted','Joint integer preservation condition is false');
  }
  return executionEstablished(true);
 };
 return {description,evaluate};
}
