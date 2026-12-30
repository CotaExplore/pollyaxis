/** U-14, G.5 and G.9. The consumer, independently of the submitted
 * certificate, controls the set and meaning of the admitted roots. */
import {canonicalInterfaceDigest} from './interfaces.ts';
import {verifyProof,type ProofNode,type ProofResult} from './proof-kernel.ts';
import type {Formula} from './propositions.ts';
import {freeMetas,kindKey,hasUnknown,type TypeTerm} from './types.ts';
type Certificate={nodes:ProofNode[];target:string};
export type StructureEqualityOptions={
 structureEqualityCertificates?:Record<string,Certificate>;
 trusted?:Record<string,Formula>;
 allowedTrust?:ReadonlySet<string>;
};
export type StructureEqualityEvidence={
 goal:string;scope:string;endpoints:string[];use:string;certificate?:Certificate;proof?:ProofResult;
};
export function checkStructureEquality(a:TypeTerm,b:TypeTerm,scope:string,use:string,options:StructureEqualityOptions):StructureEqualityEvidence|undefined {
 if([a,b].some(t=>kindKey(t.kind)!=='Structure'||freeMetas(t).length||hasUnknown(t)))return;
 const endpoints=[a,b].map(canonicalInterfaceDigest).sort();
 const goal='StructureEquality:'+canonicalInterfaceDigest({scope,use,endpoints});
 const evidence:StructureEqualityEvidence={goal,scope,endpoints,use};
 const certificates=options.structureEqualityCertificates;
 if(!certificates||!Object.hasOwn(certificates,goal))return evidence;
 const certificate=certificates[goal];
 if(!certificate||!Array.isArray(certificate.nodes)||typeof certificate.target!=='string')return evidence;
 const proof=verifyProof(certificate.nodes,certificate.target,{tag:'atom',origin:goal},
  {scope,assumptions:{},trusted:options.trusted??{},allowedRoots:options.allowedTrust??new Set()});
 return {...evidence,certificate,proof};
}
