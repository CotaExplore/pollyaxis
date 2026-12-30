/** An independently admitted preservation law paired with a Task 44 term
 * continuity law. It selects which observations and which strength of change
 * are required on each permitted edge. Neither law grants the other authority. */
import {executionDigest as digest,executionFreeze,executionReferenceKey as key,sameExecutionReference as same,
 executionEstablished as ok,executionFailure as fail,executionLawApplicable,validExecutionReference,
 type ExecutionLawDescription,type ExecutionChecker,type RuntimeOccurrence} from './execution.ts';
import {standardOrigin,type NativeReference} from './interfaces.ts';
import {termContract,examineTerms,type TermRule,type TermCase} from './term-contract.ts';
import type {RelationContext} from './relations.ts';
import {analyseIntegerChange,analyseLabelChange,type IntegerPlan,type LabelPlan} from './relationship-structure.ts';

export type StructureEdge={from:string;to:string;requireCoverage:boolean;requireRecovery:boolean} &
 ({kind:'integer';plan:IntegerPlan}|{kind:'labels';plan:LabelPlan});
export function structuralContract(rule:TermRule,context:RelationContext,authority:NativeReference,
 checker:NativeReference,edges:readonly StructureEdge[]){
 const continuity=termContract(rule,context);
 const scope=rule.authority.scope,env=digest(context);
 const controls=executionFreeze({owner:rule.owner,edges,authority,checker});
 const cases:TermCase[]=rule.cases.map(c=>({...executionFreeze(c),schema:c.schema,
  slots:c.slots.map(s=>({...executionFreeze(s),domain:s.domain}))}));
 const selector=(r:RuntimeOccurrence)=>cases.find(c=>r.state?.tag==='text'&&r.state.value===c.name);
 const ids=[authority,checker,rule.authority,rule.checker,...cases.map(c=>c.condition)];
 if(ids.some(r=>!validExecutionReference(r)||r.scope!==scope)||new Set(ids.map(key)).size!==ids.length||
    edges.length!==rule.changes.length||rule.changes.some(e=>edges.filter(x=>x.from===e.from&&x.to===e.to).length!==1)||
    Array.from(edges).some(e=>!e||typeof e.requireCoverage!=='boolean'||typeof e.requireRecovery!=='boolean'||
     !['integer','labels'].includes(e.kind)))throw new TypeError('Unformed structural preservation contract');
 const sourceDigest=digest(['relationship-structure/1',continuity.description,controls,env]);
 const description:ExecutionLawDescription=executionFreeze({reference:authority,checker,purpose:'preservation',
  sourceDigest,consumerScopes:[scope],statement:{tag:'atom',origin:'pollyaxis:relationship-structure/1:'+sourceDigest}});
 const evaluate:ExecutionChecker['evaluate']=(change,law,consumer)=>{
  const uncertain=(s:string)=>fail<boolean>('unresolved',s,'structure');
  const reject=(s:string)=>fail<boolean>('refuted',s,'structure');
  const {before,after}=change,required=continuity.description,other=consumer.laws[key(required.reference)];
  if(consumer.scope!==scope||digest(context)!==env||law.key!==digest(description)||
    ![description,required].every(d=>before.data.conditions.some(r=>same(r,d.reference)))||
    !other||other.key!==digest(required)||executionLawApplicable(other,consumer).status!=='established')
   return uncertain('Structural assessment requires the exact paired starting laws and interpretation');
  const a=before.data.occurrences.find(o=>same(o.reference,controls.owner));
  const b=after.occurrences.find(o=>same(o.reference,controls.owner));
  if(!a||!b)return reject('Missing occurrence');
  const from=selector(a),to=selector(b);
  const edge=controls.edges.find(e=>e.from===from?.name&&e.to===to?.name);
  if(!from||!to||!edge)return reject('Missing structural correspondence');
  const type='@'+standardOrigin('Core',edge.kind==='integer'?'Integer':'Text');
  for(const c of [from,to])for(const field of c.schema.fields){
   const d=c.slots.find(s=>s.origin===field.name)!.domain;
   if(field.type!==type||field.equality||d.tag==='relation-domain'&&d.equality)
    return uncertain('A different carrier or equality needs an admitted comparison');
  }
  const left=examineTerms(from,a,before.reference,context),right=examineTerms(to,b,change.afterReference,context);
  if(!left.value||!right.value)return uncertain('Missing endpoint interpretation');
  const x=left.value.query,y=right.value.query;
  const result=edge.kind==='integer'?analyseIntegerChange(x,y,edge.plan):analyseLabelChange(x,y,edge.plan);
  if(!result.value)return fail(result.status==='established'?'engine-failure':result.status,result.reason??'No comparison','structure');
  const facts=result.value;
  if(!facts.contained)return reject('Some generated assignments are inadmissible');
  if(!facts.commutes)return reject('A paired structural observation changes');
  if(edge.requireCoverage&&!facts.covered)return reject('Some target assignments are not represented');
  if(edge.requireRecovery&&facts.losesInput)return reject('A target assignment conceals distinct input assignments');
  return ok(true);
 };
 return {continuity,preservation:{description,evaluate}};
}
