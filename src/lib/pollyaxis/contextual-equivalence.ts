/** I.10. A sufficient rule for formed semantic descriptions. Its conclusion
 * ranges over ALL common environments, substitutions for open references and
 * prepared identity bindings. No assertion about different environments or
 * about effects of source expressions that construct those descriptions. */
import {isDeepStrictEqual} from 'node:util';
import {formCollective,executionFailure as fail,executionEstablished as ok,executionFreeze,
 type CollectiveDescription,type ChangeContribution,type ExecutionResult,
 type ConfigurationData,type CompleteChange,type NativeExecutionMachine,type PreparedIdentity} from './execution.ts';

type Regrouping={
 rule:'I.6-associativity';
 judgement:'contextual-equivalence';
 extent:'all-formed-contexts-and-applicable-initial-configurations';
 common:readonly ChangeContribution[];
};

// Reject hidden, sparse, cyclic or accessor-backed data before reading a
// description. Traversal is iterative, including deeply nested compositions.
function data(root:unknown){
 const pending:{value:unknown;leave?:boolean}[]=[{value:root}],active=new Set<object>();
 while(pending.length){
  const {value,leave}=pending.pop()!;
  if(value===null||value===undefined||['boolean','bigint','string'].includes(typeof value))continue;
  if(typeof value==='number'&&Number.isFinite(value))continue;
  if(typeof value!=='object')return false;
  if(leave){active.delete(value);continue;}
  if(active.has(value))return false;
  const array=Array.isArray(value),proto=Object.getPrototypeOf(value);
  if(array?proto!==Array.prototype:proto!==Object.prototype&&proto!==null)return false;
  const keys=Reflect.ownKeys(value);
  if(array&&(keys.length!==value.length+1||keys.some((k,i)=>k!==(i===value.length?'length':String(i)))))return false;
  active.add(value);pending.push({value,leave:true});
  for(const k of keys){
   if(array&&k==='length')continue;
   const d=Object.getOwnPropertyDescriptor(value,k)!;
   if(typeof k!=='string'||!d.enumerable||!Object.hasOwn(d,'value'))return false;
   pending.push({value:d.value});
  }
 }
 return true;
}
export function proveContextualRegrouping(left:CollectiveDescription,right:CollectiveDescription):ExecutionResult<Regrouping>{
 try{
  if(!data(left)||!data(right))return fail('invalid','Expected finite explicit description data','I.10');
  const pending=[left,right];
  while(pending.length){
   const item=pending.pop()!;
   if(item&&typeof item==='object'&&'compose' in item){
    if(Object.keys(item).length!==1||!Array.isArray(item.compose)||!item.compose.length)
     return fail('invalid','A grouping contains only a nonempty list of descriptions','I.10');
    for(const child of item.compose)pending.push(child);
   }
  }
  const a=formCollective(left),b=formCollective(right);
  if(!a.value||!b.value)return fail('invalid',a.reason??b.reason??'Unformed description','I.10');
  // Congruence of the identified occurrence algebra. No sorting, digest
  // equality, extensional value substitution, enumeration or sampling.
  if(!isDeepStrictEqual(a.value,b.value))
   return fail('unresolved','Associativity supplies no proof for different contributions or arrangement','I.10');
  return ok(executionFreeze<Regrouping>({rule:'I.6-associativity',judgement:'contextual-equivalence',
   extent:'all-formed-contexts-and-applicable-initial-configurations',common:a.value}));
 }catch(error){return fail('engine-failure',String(error),'I.10');}
}

/** Apply the theorem only to its checked normal form in one common machine.
 * Preparation still checks closure and authenticates the shared birth offers.
 * Assessment and atomic commit are separate, required operations. */
export function prepareRegrouped(machine:NativeExecutionMachine,left:CollectiveDescription,right:CollectiveDescription,
 after:ConfigurationData,offers:readonly PreparedIdentity[]=[]):ExecutionResult<CompleteChange>{
 const result=proveContextualRegrouping(left,right);
 if(!result.value)return {status:result.status,reason:result.reason,obligations:result.obligations};
 return machine.prepare({compose:result.value.common},after,offers);
}
