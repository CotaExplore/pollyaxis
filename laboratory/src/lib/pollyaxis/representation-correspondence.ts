/** U-29. Laboratory verification of an exact, supplied construct interpretation.
 * No evaluator callback, proof root, public language observer or commit authority
 * is installed. A checked prefix is a normal-run claim only. */
import {isDeepStrictEqual as equal} from 'node:util';
import {executionConsumerDigest,executionDigest,executionEstablished,executionFailure,executionFreeze,
 executionReferenceKey,flattenCollective,isCompleteConfiguration,observationBundleKey,publicationEvidence,
 validateConfiguration,type CollectiveDescription,type CompleteConfiguration,type ConfigurationData,
 type ExecutionResult,type ExecutionStatus,type NativeExecutionMachine,type ObservationBundle} from './execution.ts';
import {encodeCompleteConfiguration,verifyConfigurationRepresentation} from './execution-codec.ts';
import type {ValueCodecAuthority} from './value-codec.ts';
import {encodeExecutionMetadata,matchesCheckedEntry,runSourceExecution,type PreparedSourceExecution,type SourceExecutionOutcome,type SourceExecutionRequest} from './runner.ts';
import {isExecutionRuntime,readExecutionCommitOutcome,type NativeExecutionRuntime} from './source-execution.ts';

export type Interpretation=Pick<CompleteConfiguration,'reference'|'knownOrigins'|'data'>;
export type SemanticCommit={description:CollectiveDescription;result:Interpretation;effects:ObservationBundle;authority:string};
export type SemanticPrefix={initial:Interpretation;steps:readonly SemanticCommit[]};
const fail=(reason:string,status:Exclude<ExecutionStatus,'established'>='refuted')=>executionFailure<boolean>(status,reason,'correspondence');

/** The owner and local index together distinguish an incidence. The symbolic
 * part remains an intension. Neither its extent nor its status is guessed. */
export function structuralReferenceView(data:ConfigurationData,scope:string){
 const formed=validateConfiguration(data,scope);
 if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};
 return executionEstablished(executionFreeze(data.occurrences.map(o=>({
  relationship:o.reference,kind:o.kind,exists:o.exists,activity:o.activity,
  status:o.participationStatus??'complete',description:o.participationDescription,
  participation:o.participation.map((p,position)=>({
   owner:o.reference,index:p.index,position,role:p.role,target:p.target,
   interpretation:'tag' in p.target?'value':'reference'
  })),terms:o.terms,conditions:o.conditions,state:o.state
 }))));
}
function matches(snapshot:CompleteConfiguration,view:Interpretation,codec?:ValueCodecAuthority){
 if(!isCompleteConfiguration(snapshot))return fail('Unauthenticated configuration','invalid');
 if(!equal(view.reference,snapshot.reference)||!equal(view.knownOrigins,snapshot.knownOrigins)||
    !equal(view.data,snapshot.data)||executionDigest(snapshot.data)!==snapshot.digest)
  return fail('Configuration, reference or retained history differs');
 const wire=encodeCompleteConfiguration(snapshot,codec);
 if(wire.status!=='established')return fail(wire.reason??'No exact representation',wire.status);
 return verifyConfigurationRepresentation(snapshot,wire.value,codec);
}
/** Check the entire suffix beginning at this particular authenticated start.
 * A fresh occurrence and a causal boundary event are different observations.
 * Expected targets and labels come from the construct, never the trace. */
export function verifyNativePrefix(machine:NativeExecutionMachine,start:CompleteConfiguration,
 meaning:SemanticPrefix,codec?:ValueCodecAuthority):ExecutionResult<boolean>{
 try{
  const all=machine.transitions(),end=machine.current();
  const offset=start===end?all.length:all.findIndex(t=>t.before===start);
  if(offset<0||!Array.isArray(meaning.steps))return fail('Start or semantic extent unavailable','invalid');
  const first=matches(start,meaning.initial,codec);
  if(first.status!=='established')return first;
  if(all.length-offset!==meaning.steps.length)return fail('Missing or additional publication');
  let current=start;
  for(const [i,step] of meaning.steps.entries()){
   const t=all[offset+i],description=flattenCollective(step.description);
   if(description.status!=='established')return fail('Incomplete semantic description','invalid');
   if(t.before!==current||!equal(t.description,description.value))return fail('Wrong starting object or identified description');
   const proof=publicationEvidence(machine,t,step.authority);
   if(proof.status!=='established')return proof;
   if(proof.obligations.some(o=>o.status!=='established'))return fail('Outstanding commitment obligation');
   const laws=[...current.data.conditions,...current.data.occurrences.flatMap(o=>[...o.conditions,...o.terms.flatMap(x=>x.condition?[x.condition]:[])])];
   if(laws.some(l=>!proof.obligations.some(o=>o.reference&&equal(o.reference,l)&&o.proposition)))
    return fail('Missing starting law evidence');
   const post=matches(t.after,step.result,codec);
   if(post.status!=='established')return post;
   if(t.after.data.evidence.some(e=>e.configuration!==executionReferenceKey(t.after.reference)))return fail('Evidence bound to another configuration');
   const actual=observationBundleKey(t.bundle),expected=observationBundleKey(step.effects);
   if(actual.status!=='established'||expected.status!=='established')return fail('Malformed effect extent','invalid');
   if(actual.value!==expected.value)return fail('Effect occurrence, boundary or causal relation differs');
   current=t.after;
  }
  return current===end&&machine.current()===end?executionEstablished(true):fail('Publication changed during verification');
 }catch(error){return fail(String(error),'invalid');}
}
export type SourceExpectation={
 request:SourceExecutionRequest;irDigest:string;entryOrigin:string;authority:string;
 meaning:SemanticPrefix;status:SourceExecutionOutcome['status'];completion:SourceExecutionOutcome['completion'];
 result:{kind:'commit';status:ExecutionStatus}|{kind:'wire';value:SourceExecutionOutcome['value']};
};
export type SourceComparison={correspondence:ExecutionResult<boolean>;completion:ExecutionResult<boolean>;outcome?:SourceExecutionOutcome};
/** Invoke the real checked runner once. Compare its response with an independent
 * exact request/answer contract. Returning a negative CommitOutcome can satisfy
 * a return request without publishing anything. No post-check rolls back effects. */
export async function checkSourceRealisation(prepared:PreparedSourceExecution,request:SourceExecutionRequest,
 runtime:NativeExecutionRuntime,expected:SourceExpectation):Promise<SourceComparison>{
 const pending=()=>fail('Required observation has not been established','unresolved');
 let outcome:SourceExecutionOutcome|undefined;
 try{
  if(!isExecutionRuntime(runtime)||prepared.status!=='prepared'||!expected.entryOrigin||
    !matchesCheckedEntry(prepared,request.entry,expected.entryOrigin)||
    prepared.irDigest!==expected.irDigest||!equal(request,expected.request)||
    !equal(request.sourceDigests,prepared.sourceDigests)||!equal(request.interfaceDigests,prepared.interfaceDigests)||
    request.profile!==prepared.profile||request.normativeSpecification!==prepared.normativeSpecification||
    expected.authority!==executionConsumerDigest(runtime.machine.consumer()))
   return {correspondence:fail('Source, request or authority binding differs','invalid'),completion:pending()};
  const contract=executionFreeze(expected),start=runtime.machine.current();
  const pre=matches(start,contract.meaning.initial,runtime.valueCodec);
  if(pre.status!=='established')return {correspondence:pre,completion:pending()};
  outcome=await runSourceExecution(prepared,contract.request,{runtime});
  const p=outcome.provenance,c=outcome.configuration,end=runtime.machine.current();
  let correspondence=verifyNativePrefix(runtime.machine,start,contract.meaning,runtime.valueCodec);
  if(p.request!==contract.request.id||p.irDigest!==contract.irDigest||p.entry!==contract.entryOrigin||
     p.profile!==contract.request.profile||p.normativeSpecification!==contract.request.normativeSpecification||
     !equal(p.sourceDigests,contract.request.sourceDigests)||!equal(p.interfaceDigests,contract.request.interfaceDigests)||
     !equal(p.observation,contract.request.observation??'complete')||outcome.status!==contract.status)
   correspondence=fail('Actual checked entry, provenance, request or outcome differs');
  else if(c?.representation!=='complete')correspondence=fail('Source configuration unavailable','unresolved');
  else if(!equal(c.reference,end.reference)||c.digest!==end.digest||
    !equal(c.data,encodeExecutionMetadata(end.data,runtime.valueCodec,'$.configuration.data')))
   correspondence=fail('Returned configuration does not describe publication');
  const answer=contract.result;
  if(answer.kind==='commit'){
   const result=outcome.value&&readExecutionCommitOutcome(runtime,runtime.valueCodec.decode(outcome.value as never,'$')).value;
   if(!result||result.status!==answer.status||result.status==='established'&&
      (result.value!==end||!contract.meaning.steps.length))correspondence=fail('Commit result differs');
  }else if(!equal(answer.value,outcome.value))correspondence=fail('Requested source value differs');
  const completion=outcome.completion===contract.completion&&outcome.status===contract.status&&
     (outcome.status==='completed'||outcome.status==='application-failure'||outcome.completion==='finite-prefix')&&
     outcome.completion!==undefined&&outcome.completion!=='partial-bottom'&&correspondence.status==='established'
   ?executionEstablished(true):pending();
  return {outcome,correspondence,completion};
 }catch(error){return {outcome,correspondence:fail(String(error),'engine-failure'),completion:pending()};}
}
