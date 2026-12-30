/** D.8.9: exact target content, selected theorem and independently scoped premises. */
import {createHash} from 'node:crypto';
import {formulaEqual,validateFormula,type Formula} from './propositions.ts';
import {verifyProof,type ProofContext,type ProofNode,type ProofResult} from './proof-kernel.ts';

export const RECURSION_CERTIFICATE_SCHEMA='pollyaxis.recursion-certificate/1';
export type RecursionFamily='unique'|'wellFounded'|'least'|'greatest'|'partial'|'productive'|'nested';
export type RecursionProfile='unique-affine'|'unique-finite'|'well-founded-list'|'least-finite'|'greatest-finite'|'partial-identity'|'productive-stream'|'productive-coalgebra'|'well-founded-ranked'|'unique-rational'|'unique-finite-product'|'least-finite-product'|'greatest-finite-product'|'mixed-finite-product'|'partial-continuous';
export type SourceRecursionProfile=RecursionProfile;
export type RecursionTarget={
 schema:'pollyaxis.recursion-target/1';extent:string[];family:RecursionFamily;profile:string;
 descriptor:unknown;definitions:Record<string,unknown>;headers:unknown[];dependencies:unknown[];
 captures:Record<string,unknown>;observations:unknown;checks:unknown[];equations:unknown;
};
export type RecursionTheoremReference={origin:string;revision:string};
export type RecursionPremiseProof={role:string;context:string;statement:Formula;nodes:ProofNode[];target:string};
export type RecursionRequiredPremise={role:string;context:string;statement:Formula};
export type RecursionCertificate={
 schema:typeof RECURSION_CERTIFICATE_SCHEMA;profile:string;family:RecursionFamily;
 target:RecursionTarget;targetDigest:string;theorem:RecursionTheoremReference;conclusion:unknown;
 premises:RecursionPremiseProof[];provenance:string[];
};
export type RecursionCertificateContext={
 theorem:RecursionTheoremReference;requiredPremises:readonly RecursionRequiredPremise[];
 contexts:Readonly<Record<string,ProofContext>>;consumerScopes:readonly string[];
};
export type RecursionCertificateResult={
 status:'established'|'invalid'|'unresolved'|'engine-failure';reason?:string;
 targetDigest:string;premises:{role:string;context:string;result:ProofResult}[];
 usedAssumptions:string[];usedTrust:string[];provenance:string[];
};
const lexical=(a:string,b:string)=>a<b?-1:a>b?1:0;
const unique=(xs:readonly string[])=>[...new Set(xs)].sort(lexical);
const plain=(x:unknown):x is Record<string,unknown>=>!!x&&typeof x==='object'&&!Array.isArray(x)&&(Object.getPrototypeOf(x)===Object.prototype||Object.getPrototypeOf(x)===null);

/** Constructor-sensitive canonical content. Arrays are sequences; sets/maps are unordered.
 * No object with conveniently named numerator/denominator fields becomes a rational.
 */
export function recursionContentKey(value:unknown):string {
 const active=new Set<object>();let count=0;
 const encode=(v:unknown,depth:number):unknown=>{
  if(++count>200000||depth>160)throw new RangeError('Recursive target content budget exceeded');
  if(v===null)return ['null'];
  if(typeof v==='string')return ['text',v];
  if(typeof v==='boolean')return ['boolean',v];
  if(typeof v==='bigint')return ['integer',String(v)];
  if(typeof v==='number'){if(!Number.isFinite(v))throw Error('Nonfinite number in recursive target');return ['number',Object.is(v,-0)?0:v];}
  if(typeof v!=='object')throw Error('Unsupported recursive target content');
  if(active.has(v))throw Error('Cyclic host object in recursive target');active.add(v);
  let result:unknown;
  if(Array.isArray(v))result=['sequence',v.map(x=>encode(x,depth+1))];
  else if(v instanceof Set){const items=[...v].map(x=>JSON.stringify(encode(x,depth+1)));result=['set',unique(items).map(x=>JSON.parse(x))];}
  else if(v instanceof Map){const items=[...v].map(([k,x])=>[JSON.stringify(encode(k,depth+1)),encode(x,depth+1)] as const).sort(([a],[b])=>lexical(a,b));if(items.some(([k],i)=>i>0&&items[i-1][0]===k))throw Error('Duplicate mathematical map key');result=['map',items.map(([k,x])=>[JSON.parse(k),x])];}
  else if(plain(v))result=['record',Object.keys(v).filter(k=>v[k]!==undefined).sort(lexical).map(k=>[k,encode(v[k],depth+1)])];
  else throw Error('Unknown host object in recursive target');
  active.delete(v);return result;
 };
 return JSON.stringify(encode(value,0));
}
export const recursionContentEqual=(a:unknown,b:unknown):boolean=>recursionContentKey(a)===recursionContentKey(b);
export const recursionTargetDigest=(target:RecursionTarget):string=>createHash('sha256').update(recursionContentKey(target)).digest('hex');

/** Explicit constructors preserve big integers and mathematical collections in public JSON. */
export function recursionJson(value:unknown):unknown {
 if(typeof value==='bigint')return {constructor:'integer',decimal:String(value)};
 if(Array.isArray(value))return value.map(recursionJson);
 if(value instanceof Set)return {constructor:'set',elements:[...value].sort((a,b)=>lexical(recursionContentKey(a),recursionContentKey(b))).map(recursionJson)};
 if(value instanceof Map)return {constructor:'map',entries:[...value].sort(([a],[b])=>lexical(recursionContentKey(a),recursionContentKey(b))).map(([a,b])=>[recursionJson(a),recursionJson(b)])};
 if(plain(value))return Object.fromEntries(Object.entries(value).filter(([,v])=>v!==undefined).map(([k,v])=>[k,recursionJson(v)]));
 return value;
}
export const recursionTheoremReference=(profile:SourceRecursionProfile):RecursionTheoremReference=>({origin:`pollyaxis.recursion::${profile}`,revision:'1'});

/** Exact law required of a separately admitted primitive/provider interpretation. */
export function recursionPremiseStatement(target:RecursionTarget,role:string,scope:string):Formula {
 return {tag:'predicate',origin:`pollyaxis.recursion::${role}`,revision:'1',scope,args:[{tag:'constant',origin:recursionContentKey(target),type:'pollyaxis.recursion::SourceTarget',scope}]};
}

/** Constructing an envelope grants no authority: verification still checks its complete target,
 * exact calculated theorem conclusion and every required scoped proof below.
 */
export function recursionCertificate(target:RecursionTarget,conclusion:unknown,premises:readonly RecursionPremiseProof[]=[]):RecursionCertificate {
 return {schema:RECURSION_CERTIFICATE_SCHEMA,profile:target.profile,family:target.family,target:structuredClone(target),targetDigest:recursionTargetDigest(target),theorem:recursionTheoremReference(target.profile as SourceRecursionProfile),conclusion:recursionJson(conclusion),premises:structuredClone([...premises]),provenance:[`pollyaxis.recursion::${target.profile}/1`]};
}

/** The expected conclusion comes from the selected exact checker, never from this envelope. */
export function verifyRecursionCertificate(target:RecursionTarget,conclusion:unknown,certificate:RecursionCertificate,context:RecursionCertificateContext):RecursionCertificateResult {
 const result:RecursionCertificateResult={status:'unresolved',targetDigest:'',premises:[],usedAssumptions:[],usedTrust:[],provenance:[]};
 const fail=(status:RecursionCertificateResult['status'],reason:string)=>({...result,status,reason});
 try {
  result.targetDigest=recursionTargetDigest(target);
  if(!certificate||certificate.schema!==RECURSION_CERTIFICATE_SCHEMA||!plain(certificate.target)||!Array.isArray(certificate.premises)||!Array.isArray(certificate.provenance)||certificate.provenance.some(x=>typeof x!=='string'||!x))return fail('invalid','Malformed recursion certificate envelope');
  const keys=['schema','profile','family','target','targetDigest','theorem','conclusion','premises','provenance'];
  if(Object.keys(certificate).some(k=>!keys.includes(k)))return fail('invalid','Unknown recursion certificate field');
  if(certificate.profile!==target.profile||certificate.family!==target.family)return fail('invalid','Certificate selects a different source interpretation');
  if(!recursionContentEqual(certificate.target,target))return fail('invalid','Certificate target content differs from the complete resolved source target');
  if(certificate.targetDigest!==result.targetDigest||certificate.targetDigest!==recursionTargetDigest(certificate.target))return fail('invalid','Certificate target digest differs from its actual content');
  if(!recursionContentEqual(certificate.theorem,context.theorem))return fail('unresolved','The selected interpretation theorem is not an admitted checker rule');
  if(!recursionContentEqual(certificate.conclusion,recursionJson(conclusion)))return fail('invalid','Certificate asserted conclusion differs from the checked theorem result');
  const required=new Map<string,RecursionRequiredPremise>();
  for(const p of context.requiredPremises){
   if(!p.role||!p.context||validateFormula(p.statement))return fail('invalid','Malformed independent recursion premise account');
   const old=required.get(p.role);if(old&&(!formulaEqual(old.statement,p.statement)||old.context!==p.context))return fail('invalid','Conflicting independent recursion premise records');required.set(p.role,p);
  }
  const seen=new Map<string,RecursionPremiseProof[]>();
  for(const p of certificate.premises){
   if(!p||typeof p.role!=='string'||typeof p.context!=='string'||validateFormula(p.statement)||!Array.isArray(p.nodes)||typeof p.target!=='string')return fail('invalid','Malformed recursion premise certificate');
   const expected=required.get(p.role);if(!expected)return fail('invalid',`Unrequested recursion premise ${p.role}`);
   if(expected.context!==p.context||!formulaEqual(expected.statement,p.statement))return fail('invalid',`Recursion premise ${p.role} changes its exact statement or scope`);
   const prior=seen.get(p.role)??[];prior.push(p);seen.set(p.role,prior);
  }
  for(const [role,expected] of required){
   const proofs=seen.get(role);if(!proofs?.length)return fail('unresolved',`Missing required recursion premise ${role}`);
   const consumer=context.contexts[expected.context];if(!consumer)return fail('unresolved',`No independent proof context for ${role}`);
   if(!context.consumerScopes.includes(consumer.scope))return fail('unresolved',`Recursion premise ${role} is outside the admitted consumer scope`);
   for(const proof of proofs){
    const checked=verifyProof(proof.nodes,proof.target,expected.statement,consumer);result.premises.push({role,context:expected.context,result:checked});
    if(checked.status!=='established')return fail(checked.category==='engine-failure'?'engine-failure':checked.status,`Recursion premise ${role}: ${checked.reason??checked.status}`);
    result.usedAssumptions.push(...checked.usedAssumptions);result.usedTrust.push(...checked.usedTrust);
   }
  }
  result.status='established';result.usedAssumptions=unique(result.usedAssumptions);result.usedTrust=unique(result.usedTrust);result.provenance=unique(certificate.provenance);return result;
 }catch(error){return fail(error instanceof RangeError?'unresolved':'invalid',(error as Error).message);}
}
