/** Appendix I.7–I.10: finite analyses and scoped affine certificates. These do
 * not supply commitment authority or a universal independence/substitution
 * theorem. Joint outcomes and both component relations are independent inputs.
 */
import {integerFibre,type IntegerFibre} from './integer-fibres.ts';
import {solveRelation,type RelationSchema,type RelationQuery} from './relations.ts';
import type {EqualityReference} from './propositions.ts';
import type {NativeReference,NativeValue} from './interfaces.ts';
import {validateDimensionalDatum} from './dimensions.ts';
import {compareRelationValues,relationDigest,relationFreeze,type RelationContext,type RelationObligation,type RelationResult,type RelationStatus} from './relations.ts';
import {verifyTransitionCorrespondence,type FiniteTransitionModel,type TransitionVerification} from './transition-correspondence.ts';

export type FiniteObservationField={name:string;type:string;equality?:EqualityReference};
export type FiniteObservationRow=Readonly<Record<string,NativeValue>>;
export type FiniteOutcomeRelation={
 reference:NativeReference;configuration:NativeReference;fields:readonly string[];
 rows:readonly FiniteObservationRow[];coverage:'complete'|'partial';
};
export type FiniteFactorisationRequest={
 configuration:NativeReference;boundary:readonly FiniteObservationField[];
 leftFields:readonly FiniteObservationField[];rightFields:readonly FiniteObservationField[];
 joint:FiniteOutcomeRelation;left:FiniteOutcomeRelation;right:FiniteOutcomeRelation;
};
export type FiniteAnalysisLimits={maxComparisons?:number;maxPairs?:number};
export type FiniteFactorisationConclusion={
 claim:'exact-finite-observation-factorisation';target:string;configuration:NativeReference;
 relations:{joint:NativeReference;left:NativeReference;right:NativeReference};
 boundary:readonly string[];leftFields:readonly string[];rightFields:readonly string[];
 jointNonempty:boolean;jointAdmissible:boolean;
 jointToComponents:'established'|'refuted'|'unresolved';componentsToJoint:'established'|'refuted'|'unresolved';
 counts:{jointRepresentations:number;leftRepresentations:number;rightRepresentations:number;compatiblePairs:number};
 jointOnly:readonly FiniteObservationRow[];productOnly:readonly FiniteObservationRow[];
 independentComponentsSupplied:true;strongIndependenceProved:false;
};
export type FiniteJointConclusion={
 claim:'finite-joint-admissibility';target:string;configuration:NativeReference;relation:NativeReference;
 outcome:'jointly-admissible'|'conflict'|'unresolved';jointAdmissible?:boolean;conflict?:boolean;witness?:FiniteObservationRow;
 serialAttempts:readonly {description:string;status:RelationStatus;reason?:string}[];
};
export type FiniteContextualCase={
 reference:NativeReference;left:FiniteTransitionModel;right:FiniteTransitionModel;
 leftToRight:Readonly<Record<string,string>>;rightToLeft:Readonly<Record<string,string>>;
};
export type FiniteContextualRequest={
 leftDescription:NativeReference;rightDescription:NativeReference;contexts:readonly FiniteContextualCase[];
 coverage:'complete'|'partial';
};
export type FiniteContextualConclusion={
 claim:'equivalence-in-declared-finite-contexts';target:string;
 leftDescription:NativeReference;rightDescription:NativeReference;
 contexts:readonly {reference:NativeReference;leftToRight:TransitionVerification;rightToLeft:TransitionVerification}[];
 completeContextCoverage:boolean;universalContextualEquivalence:false;completionTheorem:false;
};

const referenceKey=(r:NativeReference)=>JSON.stringify([r.origin,r.revision,r.scope]);
const validReference=(r:NativeReference)=>!!r&&[r.origin,r.revision,r.scope].every(v=>typeof v==='string'&&v.length>0);
const plain=(value:unknown):value is Record<string,unknown>=>!!value&&typeof value==='object'&&!Array.isArray(value)&&(Object.getPrototypeOf(value)===Object.prototype||Object.getPrototypeOf(value)===null);
const names=(fields:readonly FiniteObservationField[])=>fields.map(f=>f.name);
const failure=<T>(status:Exclude<RelationStatus,'established'>,reason:string,role:string,subject?:string):RelationResult<T>=>({status,reason,obligations:[{role,status,reason,...(subject?{subject}:{})}]});
class AnalysisFailure extends Error {
 status:Exclude<RelationStatus,'established'>;obligations:readonly RelationObligation[];
 constructor(status:Exclude<RelationStatus,'established'>,reason:string,obligations:readonly RelationObligation[]=[]){super(reason);this.status=status;this.obligations=obligations.length?obligations:[{role:'finite-analysis',status,reason}];}
}
const fail=(status:Exclude<RelationStatus,'established'>,reason:string):never=>{throw new AnalysisFailure(status,reason);};
const caught=<T>(error:unknown):RelationResult<T>=>error instanceof AnalysisFailure?{status:error.status,reason:error.message,obligations:error.obligations}:failure('engine-failure',String(error),'finite-analysis');
function validateFields(fields:readonly FiniteObservationField[]):void {
 if(!Array.isArray(fields)||fields.some(f=>!f||typeof f.name!=='string'||!f.name||typeof f.type!=='string'||!f.type)||new Set(names(fields)).size!==fields.length)fail('invalid','Finite observation fields require distinct names and exact descriptors');
 for(const field of fields)if(field.equality&&(!validReference(field.equality)||field.equality.type!==field.type||!['value','nominal'].includes(field.equality.kind)))fail('invalid','Finite observation equality differs from its exact field descriptor');
}
function validateRelation(relation:FiniteOutcomeRelation,fields:readonly FiniteObservationField[],configuration:NativeReference):void {
 if(!relation||!validReference(relation.reference)||!validReference(relation.configuration)||referenceKey(relation.configuration)!==referenceKey(configuration)||!Array.isArray(relation.fields)||!Array.isArray(relation.rows)||!['complete','partial'].includes(relation.coverage))fail('invalid','Finite relation has no exact reference, configuration, field extent or coverage');
 const expected=new Set(names(fields));
 if(relation.fields.length!==expected.size||new Set(relation.fields).size!==relation.fields.length||relation.fields.some(name=>!expected.has(name)))fail('invalid','Finite relation declares a different observation extent');
 for(const row of relation.rows){
  if(!exactData(row,names(fields)))fail('invalid','Every finite outcome must contain exactly its declared fields');
  for(const field of fields){const error=validateDimensionalDatum(row[field.name],field.type);if(error)fail('invalid',`Finite observation ${field.name}: ${error}`);}
 }
}
function budget(limits:FiniteAnalysisLimits):{comparison:()=>void;pair:()=>void} {
 const comparisons=limits.maxComparisons??100000,pairs=limits.maxPairs??100000;
 if(!Number.isSafeInteger(comparisons)||comparisons<0||!Number.isSafeInteger(pairs)||pairs<0)fail('invalid','Finite analysis budgets must be nonnegative safe integers');
 let comparisonCount=0,pairCount=0;
 return {comparison:()=>{if(++comparisonCount>comparisons)fail('unresolved','Finite observation comparison budget exhausted');},pair:()=>{if(++pairCount>pairs)fail('unresolved','Finite compatible-product budget exhausted');}};
}
function compareRows(left:FiniteObservationRow,right:FiniteObservationRow,fields:readonly FiniteObservationField[],context:RelationContext,spend:()=>void):RelationResult<boolean> {
 let unequal=false;const pending:RelationObligation[]=[];
 for(const field of fields){
  spend();const compared=compareRelationValues(left[field.name],right[field.name],context,field.equality);
  if(compared.status==='established'){if(!compared.value)unequal=true;}else pending.push(...compared.obligations);
 }
 const severe=pending.some(o=>o.status==='engine-failure')?'engine-failure':pending.some(o=>o.status==='invalid')?'invalid':undefined;
 if(severe)throw new AnalysisFailure(severe,'Finite row comparison failed',pending);
 return unequal?{status:'established',value:false,obligations:[]}:pending.length?{status:'unresolved',reason:'An admitted field equality remains unresolved',obligations:pending}:{status:'established',value:true,obligations:[]};
}
function hasRow(row:FiniteObservationRow,relation:FiniteOutcomeRelation,fields:readonly FiniteObservationField[],context:RelationContext,spend:()=>void):RelationResult<boolean> {
 const pending:RelationObligation[]=[];
 for(const candidate of relation.rows){const compared=compareRows(row,candidate,fields,context,spend);if(compared.status==='established'&&compared.value)return {status:'established',value:true,obligations:[]};if(compared.status!=='established')pending.push(...compared.obligations);}
 return pending.length?{status:'unresolved',reason:'Finite relation membership remains unresolved',obligations:pending}:{status:'established',value:false,obligations:[]};
}

/** Both reconstruction directions use the independently stated L and R. They
 * are never manufactured by projecting J. Empty equality is not feasibility.
 */
export function verifyFiniteFactorisation(request:FiniteFactorisationRequest,context:RelationContext,limits:FiniteAnalysisLimits={}):RelationResult<FiniteFactorisationConclusion> {
 try {
  if(!request||!validReference(request.configuration)||![request.boundary,request.leftFields,request.rightFields].every(Array.isArray))fail('invalid','Finite factorisation requires its exact starting configuration and declared field views');
  const fields=[...request.boundary,...request.leftFields,...request.rightFields];validateFields(fields);
  const left=[...request.boundary,...request.leftFields],right=[...request.boundary,...request.rightFields];
  validateRelation(request.joint,fields,request.configuration);validateRelation(request.left,left,request.configuration);validateRelation(request.right,right,request.configuration);
  const target=relationDigest(request),scope={target,configuration:request.configuration,relations:{joint:request.joint.reference,left:request.left.reference,right:request.right.reference},boundary:names(request.boundary),leftFields:names(request.leftFields),rightFields:names(request.rightFields)};
  if([request.joint,request.left,request.right].some(r=>r.coverage!=='complete'))return failure('unresolved','Complete independently supplied joint and component coverage is required','factorisation-coverage',target);
  const spend=budget(limits),jointOnly:FiniteObservationRow[]=[],productOnly:FiniteObservationRow[]=[],jointPending:RelationObligation[]=[],productPending:RelationObligation[]=[];let compatiblePairs=0;
  for(const row of request.joint.rows){
   const l=hasRow(row,request.left,left,context,spend.comparison),r=hasRow(row,request.right,right,context,spend.comparison);
   if(l.status==='established'&&!l.value||r.status==='established'&&!r.value)jointOnly.push(row);else if(l.status!=='established'||r.status!=='established')jointPending.push(...l.obligations,...r.obligations);
  }
  for(const l of request.left.rows)for(const r of request.right.rows){
   spend.pair();const compatible=compareRows(l,r,request.boundary,context,spend.comparison);
   if(compatible.status!=='established'){productPending.push(...compatible.obligations);continue;}if(!compatible.value)continue;
   compatiblePairs++;const combined=Object.fromEntries(fields.map(field=>[field.name,Object.hasOwn(l,field.name)?l[field.name]:r[field.name]]));
   const exists=hasRow(combined,request.joint,fields,context,spend.comparison);if(exists.status==='established'){if(!exists.value)productOnly.push(combined);}else productPending.push(...exists.obligations);
  }
  const pending=[...jointPending,...productPending];
  const value:FiniteFactorisationConclusion=relationFreeze({claim:'exact-finite-observation-factorisation',...scope,jointNonempty:request.joint.rows.length>0,jointAdmissible:request.joint.rows.length>0,jointToComponents:jointOnly.length?'refuted':jointPending.length?'unresolved':'established',componentsToJoint:productOnly.length?'refuted':productPending.length?'unresolved':'established',counts:{jointRepresentations:request.joint.rows.length,leftRepresentations:request.left.rows.length,rightRepresentations:request.right.rows.length,compatiblePairs},jointOnly,productOnly,independentComponentsSupplied:true,strongIndependenceProved:false});
  if(jointOnly.length||productOnly.length)return {status:'refuted',value,reason:'Independent component outcomes and the complete joint outcomes do not reconstruct each other',obligations:pending};
  return pending.length?{status:'unresolved',value,reason:'Finite factorisation retains unresolved observation equality',obligations:pending}:{status:'established',value,obligations:[]};
 }catch(error){return caught(error);}
}

/** A failed serial proposal is retained as evidence about that attempt alone.
 * Only the complete applicable joint relation can establish genuine conflict.
 */
export function assessFiniteJointAdmissibility(relation:FiniteOutcomeRelation,fields:readonly FiniteObservationField[],options:{serialAttempts?:readonly {description:string;status:RelationStatus;reason?:string}[]}={}):RelationResult<FiniteJointConclusion> {
 try {
  validateFields(fields);if(!relation||!validReference(relation.configuration))fail('invalid','Joint analysis requires an exact starting configuration');validateRelation(relation,fields,relation.configuration);
  const serialAttempts=options.serialAttempts??[];
  if(!Array.isArray(serialAttempts)||serialAttempts.some(a=>!a.description||!['established','refuted','invalid','unresolved','engine-failure'].includes(a.status)))fail('invalid','Serial attempt evidence has no declared description or judgement');
  const base={claim:'finite-joint-admissibility' as const,target:relationDigest([relation,fields]),configuration:relation.configuration,relation:relation.reference,serialAttempts};
  if(relation.rows.length)return {status:'established',value:relationFreeze({...base,outcome:'jointly-admissible',jointAdmissible:true,conflict:false,witness:relation.rows[0]}),obligations:[]};
  if(relation.coverage==='complete')return {status:'established',value:relationFreeze({...base,outcome:'conflict',jointAdmissible:false,conflict:true}),obligations:[]};
  return {status:'unresolved',value:relationFreeze({...base,outcome:'unresolved'}),reason:'Incomplete joint coverage establishes neither conflict nor an admissible witness',obligations:[{role:'joint-coverage',status:'unresolved',reason:'The complete applicable joint outcome relation is not known'}]};
 }catch(error){return caught(error);}
}

/** Check all admitted complete continuations in each supplied finite context,
 * in both substitution directions. Transition correspondence performs the full
 * configuration/event checks; completion remains its own separate obligation.
 */
export function compareFiniteContextualContinuations(request:FiniteContextualRequest):RelationResult<FiniteContextualConclusion> {
 try {
  if(!request||!validReference(request.leftDescription)||!validReference(request.rightDescription)||!Array.isArray(request.contexts)||!['complete','partial'].includes(request.coverage))fail('invalid','Contextual comparison requires exact descriptions and a declared finite context family');
  const ids=new Set<string>();
  for(const context of request.contexts){if(!context||!validReference(context.reference)||ids.has(referenceKey(context.reference)))fail('invalid','Finite contextual instances require distinct exact references');ids.add(referenceKey(context.reference));}
  const contexts=request.contexts.map(context=>({reference:context.reference,leftToRight:verifyTransitionCorrespondence(context.right,context.left,context.leftToRight,'complete'),rightToLeft:verifyTransitionCorrespondence(context.left,context.right,context.rightToLeft,'complete')}));
  const checked=contexts.flatMap(c=>[c.leftToRight,c.rightToLeft]),status:RelationStatus=checked.some(r=>r.status==='engine-failure')?'engine-failure':checked.some(r=>r.status==='invalid')?'invalid':checked.some(r=>r.status==='refuted')?'refuted':request.coverage==='partial'||checked.some(r=>r.status==='unresolved')?'unresolved':'established';
  const value:FiniteContextualConclusion=relationFreeze({claim:'equivalence-in-declared-finite-contexts',target:relationDigest(request),leftDescription:request.leftDescription,rightDescription:request.rightDescription,contexts,completeContextCoverage:request.coverage==='complete',universalContextualEquivalence:false,completionTheorem:false});
  const obligations:RelationObligation[]=contexts.flatMap(c=>[c.leftToRight,c.rightToLeft].filter(r=>r.status!=='established').map(r=>({role:'finite-contextual-continuation',status:r.status,reason:r.reason??'Declared contextual correspondence is not established',subject:referenceKey(c.reference)})));
  if(request.coverage==='partial')obligations.push({role:'context-family-coverage',status:'unresolved',reason:'The explicitly declared finite context family is only partially covered'});
  return {status,value,...(status==='established'?{}:{reason:status==='refuted'?'A supplied finite interpretation fails correspondence. This alone does not distinguish the descriptions.':'Declared contextual comparison is not established'}),obligations};
 }catch(error){return caught(error);}
}

/** U-21. A factor states simultaneous integral equations. The last column is
 * the right hand side. A private variable with the same name in two factors
 * binds ONE witness, local to their alternative. No constituent is executable.
 * The judgement covers only full assignments of this checked source target. */
export type IntegerFactor={columns:readonly string[];equations:readonly (readonly bigint[])[]};
export type IntegerDecomposition={
 target:string;scopeDigest:string;
 alternatives:readonly {hidden:readonly string[];factors:readonly IntegerFactor[]}[];
};
type Inclusion={from:number;into:number;offset:bigint[];columns:bigint[][]};
export type DecompositionConclusion={
 claim:'complete-integer-assignment-relation';target:string;scopeDigest:string;
 fields:readonly string[];proposal:IntegerDecomposition;
 original:IntegerFibre[];recombined:IntegerFibre[];
 forward:Inclusion[];backward:Inclusion[];
 difference?:{side:'source-only'|'decomposition-only';point:bigint[]};
 commitmentAuthority:false;universalContextualEquivalence:false;
};

function denseData(xs:unknown):boolean {
 if(!Array.isArray(xs)||Reflect.ownKeys(xs).length!==xs.length+1)return false;
 for(let i=0;i<xs.length;i++){
  const desc=Object.getOwnPropertyDescriptor(xs,i);
  if(!desc?.enumerable||!Object.hasOwn(desc,'value'))return false;
 }
 return true;
}
function exactData(x:unknown,keys:string[]){
 return plain(x)&&Reflect.ownKeys(x).length===keys.length&&keys.every(k=>{
  const d=Object.getOwnPropertyDescriptor(x,k);
  return d?.enumerable&&Object.hasOwn(d,'value');
 });
}
function recombine(fields:string[],p:IntegerDecomposition):IntegerFibre[]{
 if(!exactData(p,['target','scopeDigest','alternatives'])||!denseData(p.alternatives))
  return fail('invalid','Expected a scoped decomposition with explicit alternatives');
 const images:IntegerFibre[]=[];
 for(const branch of p.alternatives){
  if(!exactData(branch,['hidden','factors'])||!denseData(branch.hidden)||!denseData(branch.factors))
   return fail('invalid','Malformed branch');
  const vars=[...fields,...branch.hidden],used=new Set<string>(),rows:bigint[][]=[];
  if(vars.some(s=>typeof s!=='string'||!s)||new Set(vars).size!==vars.length)
   return fail('invalid','Hidden names must be fresh in this alternative');
  for(const f of branch.factors){
   if(!exactData(f,['columns','equations'])||!denseData(f.columns)||!denseData(f.equations)||
      new Set(f.columns).size!==f.columns.length)return fail('invalid','Malformed factor');
   const indices=f.columns.map((s:string)=>vars.indexOf(s));
   if(indices.includes(-1))return fail('invalid','Undeclared column or witness');
   for(const s of f.columns)used.add(s);
   for(const eq of f.equations){
    if(!denseData(eq)||eq.length!==indices.length+1||eq.some(v=>typeof v!=='bigint'))
     return fail('invalid','Expected exact integral coefficients and one right hand side');
    const row=Array<bigint>(vars.length+1).fill(0n);
    indices.forEach((j:number,i:number)=>{row[j]=eq[i];});
    row[vars.length]=eq[indices.length];rows.push(row);
   }
  }
  if(used.size!==vars.length)return fail('invalid','Each branch must account for every declared field and witness');
  const solution=integerFibre(vars.length,rows);
  const project=(v:bigint[])=>v.slice(0,fields.length);
  if(solution)images.push({base:project(solution.base),directions:solution.directions.map(project)});
 }
 return images;
}
function coordinates(b:IntegerFibre,v:bigint[],point:boolean){
 return integerFibre(b.directions.length,v.map((x,i)=>[...b.directions.map(d=>d[i]),x-(point?b.base[i]:0n)]))?.base;
}
/** A + U z is included in B + V w if V t = A-B and V W = U.
 * The certificate gives w=t+Wz for every integer parameter vector z. */
function inclusion(a:IntegerFibre,b:IntegerFibre,from:number,into:number):Inclusion|undefined {
 const offset=coordinates(b,a.base,true);
 if(!offset)return;
 const columns:bigint[][]=[];
 for(const d of a.directions){
  const column=coordinates(b,d,false);if(!column)return;
  columns.push(column);
 }
 return {from,into,offset,columns};
}
function cover(a:IntegerFibre[],b:IntegerFibre[],certs:Inclusion[]){
 for(const [i,source] of a.entries()){
  for(const [j,dest] of b.entries()){
   const proof=inclusion(source,dest,i,j);
   if(proof){certs.push(proof);break;}
  }
  if(certs.at(-1)?.from===i)continue;
  // Failure to fit a single component of a union need not imply a difference.
  for(const p of [source.base,...source.directions.map(d=>d.map((x,k)=>x+source.base[k]))]){
   if(!b.some(dest=>coordinates(dest,p,true)))return p;
  }
 }
 return undefined;
}
export function verifyIntegerDecomposition(schema:RelationSchema,query:RelationQuery,context:RelationContext,
 proposal:IntegerDecomposition):RelationResult<DecompositionConclusion>{
 try {
  if(!schema||!Array.isArray(schema.fields)||!plain(query)||!Object.hasOwn(Object.getOwnPropertyDescriptor(query,'observations')??{},'value'))
   return failure('invalid','A checked complete source question with stable observations is required','source');
  const {scope,domains,supplied,observations,claim,maxAssignments,maxResults}=query;
  if(claim!=='complete'||!denseData(observations))return failure('invalid','A complete source question is required','source');
  const fields=Array.from(observations),declared=new Set(schema.fields.map(f=>f.name));
  if(fields.length!==declared.size||new Set(fields).size!==fields.length||fields.some(f=>!declared.has(f)))
   return failure('invalid','The source question must expose every field exactly once','source');
  const answer=solveRelation(schema,{scope,domains,supplied,observations:fields,claim,maxAssignments,maxResults},context),sym=answer.symbolic;
  if(answer.status==='invalid'||answer.status==='engine-failure'||answer.status==='unresolved')
   return {status:answer.status,reason:answer.reason,obligations:answer.obligations};
  if(answer.outcome!=='complete'||!sym?.complete||sym.method!=='integer-affine/1')
   return failure('unresolved','No complete checked integer image','source');
  if(sym.requested.length!==fields.length||fields.some((name,i)=>sym.requested[i]!==name))
   return failure('engine-failure','Source projection changed during assessment','source');
  if(!exactData(proposal,['target','scopeDigest','alternatives'])||proposal.target!==schema.key||proposal.scopeDigest!==sym.scopeDigest)
   return failure('invalid','Proposal belongs to a different source or query scope','source');
  const original=sym.images.map(img=>({base:img.base.map(BigInt),directions:img.directions.map(d=>d.map(BigInt))}));
  const recombined=recombine(fields,proposal),forward:Inclusion[]=[],backward:Inclusion[]=[];
  const omitted=cover(original,recombined,forward),added=cover(recombined,original,backward);
  const summary:DecompositionConclusion={claim:'complete-integer-assignment-relation',target:schema.key,scopeDigest:sym.scopeDigest,
   fields,proposal,original,recombined,forward,backward,commitmentAuthority:false,universalContextualEquivalence:false};
  if(omitted||added){
   summary.difference={side:omitted?'source-only':'decomposition-only',point:(omitted??added)!};
   return {status:'refuted',value:relationFreeze(summary),reason:'A complete assignment distinguishes the relations',obligations:[]};
  }
  if(forward.length!==original.length||backward.length!==recombined.length)
   return {...failure<DecompositionConclusion>('unresolved','The union requires a finer coverage proof','coverage'),value:relationFreeze(summary)};
  return {status:'established',value:relationFreeze(summary),obligations:[]};
 }catch(error){return caught(error);}
}
