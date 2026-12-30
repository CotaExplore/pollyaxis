/** §6.6. Distinguish a reference to an established origin (even if ended)
 * from obtaining that reference via a current mathematical relationship. */
import {executionLawApplicable,executionReferenceKey,executionFailure as fail,executionEstablished as ok,executionDigest,validExecutionReference,
 sameExecutionReference as same,currentStartingEvidence,startingEvidenceDiagnostic,type NativeExecutionMachine,type ExecutionResult,
 type RuntimeOccurrence} from './execution.ts';
import type {NativeReference} from './interfaces.ts';
import type {Formula} from './propositions.ts';
import {termSupport} from './term-contract.ts';

export function nominalIdentity(machine:NativeExecutionMachine,a:NativeReference,b:NativeReference):ExecutionResult<boolean>{
 if(!validExecutionReference(a)||!validExecutionReference(b))return fail('invalid','Malformed nominal reference','identity');
 if(!machine.identityPublished(a)||!machine.identityPublished(b))return fail('unresolved','Reference lacks a common established origin environment','identity');
 return ok(same(a,b));
}

/** The admitted premise is specifically that this role denotes its sole
 * nominal target under this exact definition. A value equality proof, a
 * structural map or mere existence of an edge cannot establish that premise. */
export function designationStatement(occurrence:RuntimeOccurrence,role:string):Formula{
 return {tag:'atom',origin:'pollyaxis:identity-producing:sole-target/1:'+executionDigest([occurrence,role])};
}
export function inferDesignation(machine:NativeExecutionMachine,owner:NativeReference,role:string):ExecutionResult<NativeReference>{
 const unknown=(why:string)=>fail<NativeReference>('unresolved',why,'identity');
 if(!validExecutionReference(owner)||typeof role!=='string'||!role)return fail('invalid','Malformed designation','identity');
 const c=machine.current(),r=c.data.occurrences.find(o=>same(o.reference,owner));
 if(!r||!r.exists||r.participationStatus&&r.participationStatus!=='complete')
  return unknown('A current occurrence with complete participation is required');
 const consumer=machine.consumer();
 for(const ref of [...c.data.conditions,...r.conditions,...r.terms.flatMap(t=>t.condition?[t.condition]:[])]){
  const law=consumer.laws[executionReferenceKey(ref)];
  if(!law||!same(law.reference,ref)||executionLawApplicable(law,consumer).status!=='established')
   return unknown('The governing interpretation lacks current authority');
 }
 const peers=r.participation.filter(p=>p.role===role);
 if(peers.length!==1)return fail('refuted','The role does not have exactly one participation','identity');
 const target=peers[0].target;
 if('tag' in target||!machine.identityPublished(target))return unknown('No established nominal target');
 const issue=startingEvidenceDiagnostic(c,consumer);
 if(issue&&issue.status!=='established')return fail(issue.status,issue.reason??'Incompatible evidence','identity');
 const claim=designationStatement(r,role);
 const support=termSupport(claim,c.reference.scope,currentStartingEvidence(c,machine.consumer()));
 if(support.status==='conflict')return fail('invalid','Contradictory designation authority','identity');
 if(support.status==='refuted')return fail('refuted','This designation rule is refuted','identity');
 if(support.status!=='established')return unknown('No applicable identity-producing premise');
 return ok(target);
}
