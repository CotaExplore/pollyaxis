/** §5.4 and I.4. A family of independently selected interpretations.
 * A case explicitly lists the quantities present in its assignment relation
 * and the non-valued terms outside it. No equation is silently discarded. */
import type {NativeReference,NativeValue} from './interfaces.ts';
import {formulaEqual,type Formula} from './propositions.ts';
import {executionDigest as digest,executionReferenceKey as key,executionEstablished as ok,
 executionFailure as fail,executionFreeze,validExecutionReference,sameExecutionReference as same,
 executionLawApplicable,currentStartingEvidence,startingEvidenceDiagnostic,type ExecutionChecker,type ExecutionLawDescription,type ExecutionResult,
 type ChangeContribution,type RuntimeOccurrence,type RuntimeEvidence} from './execution.ts';
import {solveRelation,isRelationSchema,isRelationDomain,type RelationSchema,type RelationContext,
 type RelationQuery,type QueryDomain,type RelationQueryResult} from './relations.ts';
import {projectTerm,type TermConclusion} from './term-projection.ts';

type Requirement='variable'|'unique'|'certified'|'undefined'|'inapplicable'|'absent';
export type TermSlot={origin:string;type:string;domain:QueryDomain;nominal:boolean;require:Requirement};
export type TermCase={name:string;condition:NativeReference;schema:RelationSchema;slots:readonly TermSlot[]};
export type TermRule={owner:NativeReference;kind:NativeReference;authority:NativeReference;checker:NativeReference;
 operation:NativeReference;cases:readonly TermCase[];
 changes:readonly {from:string;to:string;replace:readonly string[]}[]};
type Finding=TermConclusion|{status:'inapplicable'|'undefined'|'absent'};
type Findings={terms:Readonly<Record<string,Finding>>;query:RelationQueryResult};
const valued=(s:TermSlot)=>['variable','unique','certified'].includes(s.require);
const signature=(c:TermCase)=>[c.name,c.condition,c.schema.key,c.slots.map(s=>({...s,domain:s.domain.key}))];
const text=(value:string):NativeValue=>({tag:'text',value});
const at=(r:RuntimeOccurrence,n:string)=>r.terms.find(t=>t.origin===n);

/** Exact fact to be justified separately if the consumer requires a certificate.
 * Same numeric answer under another definition does not have the same key. */
export function termStatement(c:TermCase,r:RuntimeOccurrence,name:string,value:NativeValue):Formula {
 return {tag:'atom',origin:'pollyaxis:term-value/1:'+digest([signature(c),r,name,value])};
}
export function termSupport(claim:Formula,scope:string,evidence:readonly RuntimeEvidence[]){
 const matches=(p:Formula)=>evidence.filter(e=>e.scope===scope&&e.status==='established'&&formulaEqual(e.proposition,p)).map(e=>e.id);
 const positive=matches(claim),negative=matches({tag:'not',arg:claim});
 return {positive,negative,status:negative.length?positive.length?'conflict':'refuted':positive.length?'established':'unresolved'} as const;
}

/** Pure analysis on a validated occurrence. Absence is meaningful only in this
 * closed inventory. The live observer treats unprojected fields as unavailable. */
export function examineTerms(c:TermCase,r:RuntimeOccurrence,scope:NativeReference,context:RelationContext,
 limits:Pick<RelationQuery,'maxAssignments'|'maxResults'>={}):ExecutionResult<Findings>{
 const bad=(reason:string)=>fail<Findings>('refuted',reason,'term-contract');
 if(!r.exists||r.state?.tag!=='text'||r.state.value!==c.name||!isRelationSchema(c.schema))
  return bad('Wrong occurrence state or interpretation');
 const slots=new Map(c.slots.map(s=>[s.origin,s]));
 if(slots.size!==c.slots.length||new Set(r.terms.map(t=>t.origin)).size!==r.terms.length||
    r.terms.some(t=>!slots.has(t.origin)))return bad('The complete term inventory differs');
 const data:Record<string,Finding>=Object.create(null),supplied:Record<string,NativeValue>=Object.create(null);
 const domains:Record<string,QueryDomain>=Object.create(null);
 for(const s of c.slots){
  const t=at(r,s.origin);
  if(s.require==='absent'){
   if(t)return bad('Term must be absent');
   data[s.origin]={status:'absent'};continue;
  }
  if(!t||!isRelationDomain(s.domain)||!same(t.domain,s.domain.reference)||t.type!==s.type||s.domain.type!==t.type||
    !t.condition||!same(t.condition,c.condition)||s.nominal!==!!t.identity||
    t.applicable!==(s.require!=='inapplicable')||(t.defined===false)!==(s.require==='undefined'))
   return bad('Term type, domain, applicability, identity policy or definition differs');
  if(s.require==='undefined'||s.require==='inapplicable'){
   if(t.value!==undefined)return bad('A non-valued term has a supplied value');
   data[s.origin]={status:s.require};continue;
  }
  domains[s.origin]=s.domain;
  if(t.value!==undefined)supplied[s.origin]=t.value;
 }
 const fields=c.schema.fields;
 if(fields.length!==Object.keys(domains).length||fields.some(f=>domains[f.name]?.type!==f.type))
  return bad('Valued slots must match the entire selected schema');
 const query=solveRelation(c.schema,{scope,domains,supplied,observations:fields.map(f=>f.name),claim:'complete',
  maxAssignments:limits.maxAssignments,maxResults:limits.maxResults},context);
 if(query.status==='invalid'||query.status==='engine-failure')return fail(query.status,query.reason??'Bad equation','terms');
 for(const f of fields)data[f.name]=projectTerm(query,f,context,supplied[f.name]);
 return ok({terms:data,query});
}

/** The order of these descriptions carries no update order. The contract
 * binds both case selectors, the complete old and new records and each edit. */
export function termEdits(operation:NativeReference,a:RuntimeOccurrence,b:RuntimeOccurrence):ChangeContribution[]{
 const result:ChangeContribution[]=[];
 for(const name of new Set([...a.terms,...b.terms].map(t=>t.origin))){
  const from=at(a,name),to=at(b,name);
  if(digest(from)===digest(to))continue;
  const creates=to?.identity&&digest(from?.identity)!==digest(to.identity)?[to.identity]:[];
  result.push({occurrence:digest([a.reference,name]),operation,
   arguments:[key(a.reference),name,digest(a),digest(b)].map(text),resourceUses:[],...(creates.length?{creates}:{})});
 }
 return result;
}

export function termContract(rule:TermRule,context:RelationContext){
 // Retain authentic schema/domain handles. Copy all mutable selectors.
 const frozen=executionFreeze(rule),scope=rule.authority.scope;
 const cases=rule.cases.map((c,i)=>Object.freeze({...frozen.cases[i],schema:c.schema,
  slots:Object.freeze(c.slots.map((s,j)=>Object.freeze({...frozen.cases[i].slots[j],domain:s.domain})))}));
 const p={...frozen,cases},names=new Set(cases.map(c=>c.name));
 const env=digest(context);
 const refs=[p.authority,p.owner,p.checker,p.operation,...cases.map(c=>c.condition)];
 if(!cases.length||context.native.scope!==scope||refs.some(r=>!validExecutionReference(r)||r.scope!==scope)||
    !validExecutionReference(p.kind)||names.size!==cases.length||
    new Set(cases.map(c=>key(c.condition))).size!==cases.length||
    new Set(p.changes.map(c=>digest([c.from,c.to]))).size!==p.changes.length)
  throw new TypeError('Invalid term contract authority, selector or edge');
 const inventory=new Set(cases[0].slots.map(s=>s.origin));
 for(const c of cases){
  if(!c.name||!isRelationSchema(c.schema)||!c.schema.consumerScopes.includes(scope)||
     c.slots.length!==inventory.size||new Set(c.slots.map(s=>s.origin)).size!==inventory.size||
     c.slots.some(s=>!s.origin||!inventory.has(s.origin)||!isRelationDomain(s.domain)||s.domain.type!==s.type||
      !s.domain.consumerScopes.includes(scope)||typeof s.nominal!=='boolean'||
      !['absent','undefined','inapplicable'].includes(s.require)&&!valued(s))||
     c.slots.filter(valued).length!==c.schema.fields.length||
     c.schema.fields.some(f=>!c.slots.some(s=>valued(s)&&s.origin===f.name&&s.type===f.type)))
   throw new TypeError('The complete typed term case is not formed');
 }
 for(const edge of p.changes){
  if(!names.has(edge.from)||!names.has(edge.to)||new Set(edge.replace).size!==edge.replace.length||
     edge.replace.some(n=>!inventory.has(n)))throw new TypeError('Unknown term correspondence');
 }
 const sourceDigest=digest(['pollyaxis:terms/1',{...p,cases:cases.map(signature)},env]);
 const description:ExecutionLawDescription=executionFreeze({reference:p.authority,sourceDigest,checker:p.checker,
  purpose:'continuity',consumerScopes:[scope],statement:{tag:'atom',origin:'pollyaxis:term-contract/1:'+sourceDigest}});
 const evaluate:ExecutionChecker['evaluate']=(change,law,consumer)=>{
  const reject=(reason:string)=>fail<boolean>('refuted',reason,'term-change');
  const uncertain=(reason:string)=>fail<boolean>('unresolved',reason,'term-change');
  if(law.sourceDigest!==sourceDigest||digest(context)!==env)return uncertain('Changed term authority');
  const {before,after}=change;
  const a=before.data.occurrences.find(o=>same(o.reference,p.owner)),b=after.occurrences.find(o=>same(o.reference,p.owner));
  if(!a||!b||!same(a.kind,p.kind)||!same(b.kind,p.kind))return reject('Lost owner');
  const select=(r:RuntimeOccurrence)=>cases.find(c=>r.state?.tag==='text'&&c.name===r.state.value);
  const from=select(a),to=select(b);
  const edge=p.changes.find(e=>e.from===from?.name&&e.to===to?.name);
  if(!from||!to||!edge)return reject('No permitted change of interpretation');
  const expected=termEdits(p.operation,a,b);
  const table=(ops:readonly ChangeContribution[])=>ops.map(digest).sort();
  if(!expected.length||digest(table(expected))!==digest(table(change.description)))return reject('Incomplete term edits');
  const updated={...a,terms:b.terms,state:b.state};
  const target={...before.data,occurrences:before.data.occurrences.map(o=>o===a?updated:o),evidence:after.evidence};
  if(digest(target)!==change.afterDigest)return reject('Undeclared external effect');
  for(const n of inventory){
   const x=at(a,n)?.identity,y=at(b,n)?.identity;
   if(edge.replace.includes(n)){
    if(!x||!y||before.knownOrigins.some(o=>o.origin===y.origin))return reject('Replacement needs a fresh term identity');
   }else if(x&&y&&!same(x,y)||at(a,n)&&at(b,n)&&!!x!==!!y)return reject('Continuing term identity changed');
  }
  let missing=false;
  for(const [c,r,ref,data] of [[from,a,before.reference,before.data],[to,b,change.afterReference,after]] as const){
   const authority=consumer.laws[key(c.condition)];
   if(!before.data.conditions.some(condition=>same(condition,c.condition))||!authority||!same(authority.reference,c.condition)||executionLawApplicable(authority,consumer).status!=='established')
    missing=true;
   const analysis=examineTerms(c,r,ref,context);
   if(!analysis.value)return fail(analysis.status==='established'?'engine-failure':analysis.status,analysis.reason??'Missing interpretation');
   const issue=data===before.data?startingEvidenceDiagnostic(before,consumer):undefined;
   if(issue&&issue.status!=='established')return fail(issue.status,issue.reason??'Incompatible evidence','term-evidence');
   const evidence=data===before.data?currentStartingEvidence(before,consumer):data.evidence;
   const accepted=evidence.filter(e=>e.status==='established'&&e.scope===scope);
   for(const e of accepted){
    const sign=e.proposition;
    if(sign.tag==='not'&&accepted.some(x=>formulaEqual(sign.arg,x.proposition)))
     return fail('invalid','Contradictory applicable certificates','term-evidence');
   }
   const {terms,query}=analysis.value;
   if(query.search?.exhaustive&&query.search.completeDomains&&query.search.satisfying===0)return reject('Contradictory governing equations');
   if(!query.search?.satisfying)missing=true;
   for(const s of c.slots){
    if(!valued(s))continue;
    const v=terms[s.origin];
    if(v.status==='contradictory')return reject('Empty assignment relation');
    if(s.require==='variable'&&v.status!=='determined')continue;
    if(v.status==='underdetermined')return reject('A required term has several values');
    if(v.status!=='determined'){missing=true;continue;}
    const support=termSupport(termStatement(c,r,s.origin,v.value),scope,accepted);
    if(support.status==='refuted')return reject('Counterevidence to the determined term');
    if(s.require==='certified'&&support.status!=='established')missing=true;
   }
  }
  return missing?uncertain('Determination or scoped authority is unresolved'):ok(true);
 };
 return {description,evaluate};
}
