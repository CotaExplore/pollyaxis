/** Independently supplied test authority. The trusted statements are explicit
 * fixture premises, not implementation-generated provider admission flags. */
import assert from 'node:assert/strict';
import {admitExecutionLaw,emptyConfiguration,executionDigest,executionEstablished,executionLawStatement,executionReferenceKey,NativeExecutionMachine,type ConfigurationData,type ExecutionChecker,type ExecutionConsumer,type ExecutionLaw,type ExecutionLawDescription,type ExecutionLawPurpose,type ExecutionProof} from './execution.ts';
import type {NativeReference} from './interfaces.ts';
import type {Formula} from './propositions.ts';
import type {ProofContext} from './proof-kernel.ts';
export function executionFixtureAuthority(scope='fixture:execution') {
 const roots=new Set<string>(),proof:ProofContext={scope,assumptions:{},trusted:{},allowedRoots:roots},checkers:Record<string,ExecutionChecker>={},laws:Record<string,ExecutionLaw>={},conditions:NativeReference[]=[];
 const consumer:ExecutionConsumer={scope,proof,checkers,laws};
 const ref=(origin:string):NativeReference=>({origin,revision:'1',scope});
 const trust=(root:string,statement:Formula):ExecutionProof=>{proof.trusted[root]=statement;roots.add(root);return {nodes:[{id:root,rule:'trusted',root,conclusion:statement,premises:[]}],target:root};};
 const admit=(description:ExecutionLawDescription,evaluate:ExecutionChecker['evaluate'])=>{
  checkers[executionReferenceKey(description.checker)]={reference:description.checker,sourceDigest:description.sourceDigest,evaluate};
  const result=admitExecutionLaw(description,trust(`independent:${description.reference.origin}`,executionLawStatement(description)),consumer);assert.equal(result.status,'established',result.reason);laws[executionReferenceKey(description.reference)]=result.value!;conditions.push(description.reference);return result.value!;
 };
 const law=(purpose:ExecutionLawPurpose,evaluate:ExecutionChecker['evaluate']=()=>executionEstablished(true),name:string=purpose)=>admit({reference:ref(`fixture:law:${name}`),checker:ref(`fixture:checker:${name}`),purpose,sourceDigest:executionDigest(['fixture',name]),consumerScopes:[scope],statement:{tag:'atom',origin:`fixture:full-relation:${name}`}},evaluate);
 const defaults=(checks:Partial<Record<ExecutionLawPurpose,ExecutionChecker['evaluate']>>={},purposes:ExecutionLawPurpose[]=['meaning','preservation','continuity','resources','observation','governance'])=>{for(const purpose of purposes)law(purpose,checks[purpose]);};
 const machine=(initial:Partial<ConfigurationData>={})=>new NativeExecutionMachine({...emptyConfiguration(),...initial,conditions:[...conditions,...(initial.conditions??[])]},consumer,`${scope}:configuration`);
 return {scope,proof,roots,consumer,checkers,laws,conditions,ref,trust,admit,law,defaults,machine};
}
