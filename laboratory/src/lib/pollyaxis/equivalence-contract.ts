/** A relabelling of an observation or a bijection of solutions grants no
 * continuity authority. Both laws are independently required by the machine. */
import {executionDigest as digest,executionFreeze as freeze,executionReferenceKey as key,
 sameExecutionReference as same,executionFailure as fail,executionLawApplicable,validExecutionReference,
 type ExecutionLawDescription,type ExecutionChecker} from './execution.ts';
import {standardOrigin,type NativeReference} from './interfaces.ts';
import {termContract,examineTerms,type TermRule} from './term-contract.ts';
import type {RelationContext} from './relations.ts';
import {assessEquivalence,type EquivalenceRule} from './relational-equivalence.ts';

export function equivalenceContract(terms:TermRule,context:RelationContext,authority:NativeReference,
 checker:NativeReference,comparison:EquivalenceRule){
 const continuity=termContract(terms,context),required=continuity.description;
 const owner=freeze(terms.owner),scope=required.reference.scope,rule=freeze(comparison),env=digest(context);
 const cases=terms.cases.map(c=>({...freeze(c),schema:c.schema,
  slots:c.slots.map(s=>({...freeze(s),domain:s.domain}))}));
 const ids=[authority,checker,required.reference,required.checker,owner,...cases.map(c=>c.condition)];
 if(ids.some(r=>!validExecutionReference(r)||r.scope!==scope)||new Set(ids.map(key)).size!==ids.length)
  throw new TypeError('Equivalence requires distinct scoped authorities');
 const sourceDigest=digest(['equivalence/1',required,authority,checker,rule,env]);
 const description:ExecutionLawDescription=freeze({reference:authority,checker,purpose:'preservation',sourceDigest,
  consumerScopes:[scope],statement:{tag:'atom',origin:'pollyaxis:equivalence/1:'+sourceDigest}});
 const evaluate:ExecutionChecker['evaluate']=(change,law,consumer)=>{
  const unknown=(why:string)=>fail<boolean>('unresolved',why,'equivalence');
  const {before,after}=change,other=consumer.laws[key(required.reference)];
  if(consumer.scope!==scope||digest(context)!==env||law.key!==digest(description)||
   ![description,required].every(d=>before.data.conditions.some(r=>same(r,d.reference)))||
   !other||other.key!==digest(required)||executionLawApplicable(other,consumer).status!=='established')
   return unknown('The exact starting laws and scope are required');
  const rows=[];
  const type='@'+standardOrigin('Core','carrier' in rule&&rule.carrier==='text'?'Text':'Integer');
  for(const [d,ref] of [[before.data,before.reference],[after,change.afterReference]] as const){
   const r=d.occurrences.find(o=>same(o.reference,owner));
   const c=cases.find(candidate=>r?.state?.tag==='text'&&r.state.value===candidate.name);
   if(!r||!c)return fail('refuted','Missing endpoint interpretation','equivalence');
   for(const field of c.schema.fields){
    const domain=c.slots.find(s=>s.origin===field.name)!.domain;
    if(field.type!==type||field.equality||domain.tag==='relation-domain'&&domain.equality)
     return unknown('This law only covers the specified primitive equality');
   }
   const result=examineTerms(c,r,ref,context);
   if(!result.value)return fail(result.status==='established'?'engine-failure':result.status,
    result.reason??'No joint query','equivalence');
   rows.push(result.value.query);
  }
  return assessEquivalence(rows[0],rows[1],rule);
 };
 return {continuity,preservation:{description,evaluate}};
}
