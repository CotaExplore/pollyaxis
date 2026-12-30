/** §6.4, §15.5.1 and I.4. One independently selectable law for identified
 * assignments, including the collective exchange in research v65 §6.5.
 * No change to the default admission or authority of other kinds.
 */
import {isDeepStrictEqual as equal} from 'node:util';
import type {NativeReference} from './interfaces.ts';
import {executionFailure,executionEstablished,executionFreeze,executionReferenceKey as key,
 validExecutionReference,type RuntimeOccurrence,type CompleteChange,type ChangeContribution,type ExecutionResult} from './execution.ts';

function member(o:RuntimeOccurrence){
 const [p]=o.participation;
 if(o.participation.length!==1||p.index!=='0'||p.role!=='member'||!('tag' in p.target)||p.target.tag!=='text')return;
 return p.target.value;
}
const text=(value:string)=>({tag:'text' as const,value});
/** Bind the owner, exact kind, old selection and requested selection. The
 * contribution identifier is separate from the nominal occurrence. */
export function assignmentContribution(id:string,operation:NativeReference,old:RuntimeOccurrence,next:string):ChangeContribution {
 const previous=member(old);
 if(previous===undefined)throw new TypeError('Expected one text-valued member at index 0');
 return {occurrence:id,operation,arguments:[key(old.reference),key(old.kind),previous,next].map(text),resourceUses:[]};
}
export function assignmentContinuity(kind:NativeReference,operation:NativeReference) {
 if(!validExecutionReference(kind)||!validExecutionReference(operation))throw new TypeError('Exact kind and operation required');
 const contract=executionFreeze({kind,operation});
 return (c:CompleteChange):ExecutionResult<boolean>=>{
  const reject=(message:string)=>executionFailure<boolean>('refuted',message,'assignment-continuity');
  const initial=c.before.data,extent=new Map(initial.occurrences.map(o=>[key(o.reference),o]));
  const edits=new Map<string,string>(),oldTargets=new Set<string>(),newTargets=new Set<string>();
  if(c.identities.length||!equal(c.before.knownOrigins,c.afterKnownOrigins)||c.after.occurrences.length!==extent.size)
   return reject('An assignment edit cannot create, replace or end an occurrence');
  if(!equal({...initial,occurrences:[]},{...c.after,occurrences:[]}))return reject('An unrelated part of the complete configuration changed');
  for(const part of c.description){
   const [owner,,,next]=part.arguments;
   if(owner?.tag!=='text'||next?.tag!=='text'||edits.has(owner.value))return reject('Each contribution must select one distinct exact owner');
   const o=extent.get(owner.value);
   if(!o||!equal(o.kind,contract.kind))return reject('Contribution has no starting owner of the admitted kind');
   if(o.participationStatus==='unresolved')return executionFailure('unresolved','Starting participation is incomplete','assignment-continuity');
   if(member(o)===undefined||!equal(part,assignmentContribution(part.occurrence,contract.operation,o,next.value)))
    return reject('Wrong assignment operation, kind, current member or contribution footprint');
   edits.set(owner.value,next.value);
  }
  if(!edits.size)return reject('This operation requires an identified assignment');
  // Match by owner. The position in storage and the participant are not identifiers.
  for(const actual of c.after.occurrences){
   const id=key(actual.reference),prior=extent.get(id);
   if(!prior||!extent.delete(id))return reject('The occurrence correspondence is not one-to-one');
   if(!equal(prior.kind,contract.kind)){
    if(!equal(prior,actual))return reject('An unrelated occurrence changed');
    continue;
   }
   if(prior.participationStatus==='unresolved'||actual.participationStatus==='unresolved')
    return executionFailure('unresolved','Distinctness requires complete participation','assignment-continuity');
   const from=member(prior),to=edits.get(id)??from;
   if(!prior.exists||prior.activity!=='active'||from===undefined||to===undefined)return reject('Expected an existing active assignment');
   if(oldTargets.has(from)||newTargets.has(to))return reject('Targets must be distinct across the whole assignment family');
   oldTargets.add(from);newTargets.add(to);
   const expected={...prior,participation:[{...prior.participation[0],target:{...prior.participation[0].target,value:to}}]};
   if(!equal(actual,expected))return reject('The authorised selection is the only variation for this owner');
  }
  return extent.size?reject('Incomplete assignment correspondence'):executionEstablished(true);
 };
}
