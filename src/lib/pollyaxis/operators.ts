/** Appendix E.6–E.8. Selection follows grouping and precedes invocation. */
import {entail,formulaEqual,formulaKey,truth,validateFormula,type Formula} from './propositions.ts';
import {normaliseProofFormula,verifyProof,type ProofContext,type ProofNode,type ProofResult,type RuleReference} from './proof-kernel.ts';

export type OperatorEvidenceStatus='established'|'refuted'|'unresolved'|'contradictory';
/** Exact identities supplied by the source checker, never display names or samples. */
export type OperatorScope={
 scope:string;occurrence:string;domain:string;assumptions:Record<string,Formula>;
 configuration?:string;dependencies?:Record<string,string>;
};
/** A complete meaning account is required only when equating distinct origins. */
export type OperatorMeaning={
 parameters:string[];result:string;definition:string;caller:string;observation:string;identities:string;
};
export type OperatorCandidate={
 origin:string;revision:string;signature:'solved'|'conflict'|'unresolved';applicability:Formula;
 invocation?:Formula;instance?:string;meaning?:OperatorMeaning;provenance?:string[];
};
/** An internal checked judgement. External certificates enter through resolveOperator. */
export type ScopedOperatorEvidence={
 id?:string;origin:string;revision:string;instance?:string;scope:OperatorScope;proposition:Formula;
 status:OperatorEvidenceStatus;provenance:string[];reason?:string;
 usedAssumptions?:string[];usedTrust?:string[];usedRules?:RuleReference[];
};
export type OperatorProof={nodes:ProofNode[];target:string};
export type OperatorApplicabilityProof={
 id:string;origin:string;revision:string;instance?:string;scope:OperatorScope;
 polarity:'positive'|'negative';proof:OperatorProof;provenance:string[];
};
export type OperatorEquivalenceCriterion='pure'|'contextual';
export type OperatorEquivalenceCertificate={
 id:string;left:string;right:string;leftTarget:string;rightTarget:string;scope:OperatorScope;
 criterion:OperatorEquivalenceCriterion;proof:OperatorProof;provenance:string[];
};
export type CheckedOperatorEquivalence={
 id:string;left:string;right:string;leftTarget:string;rightTarget:string;scope:OperatorScope;
 criterion:OperatorEquivalenceCriterion;status:'established'|'unresolved'|'invalid'|'engine-failure';
 provenance:string[];proof?:ProofResult;reason?:string;
};
export type OperatorCandidateResult={
 origin:string;revision:string;instance?:string;signature:OperatorCandidate['signature'];
 applicability:OperatorEvidenceStatus;proposition:Formula;invocation:Formula;
 evidence:ScopedOperatorEvidence[];ignoredEvidence:ScopedOperatorEvidence[];
 provenance:string[];excluded:boolean;reason?:string;target:string;
};
export type OperatorObligation={
 origin:string;revision:string;instance?:string;scope:OperatorScope;proposition:Formula;
 role:'signature'|'applicability'|'invocation';status:'unresolved';provenance:string[];
};
export type OperatorDiagnostic={
 code:string;status:'invalid'|'contradictory'|'ambiguous'|'unresolved'|'engine-failure';
 origins:string[];reason:string;
};
export type OperatorSelection={
 status:'selected'|'conditional'|'refuted'|'ambiguous'|'contradictory'|'unresolved'|'invalid'|'engine-failure';
 scope:OperatorScope;candidates:OperatorCandidateResult[];viableOrigins:string[];meaningClasses:string[][];
 selectedOrigin?:string;selectedOrigins:string[];obligations:OperatorObligation[];
 equivalence:CheckedOperatorEquivalence[];diagnostics:OperatorDiagnostic[];provenance:string[];
};
export type OperatorSelectionRequest={
 scope:OperatorScope;candidates:readonly OperatorCandidate[];evidence?:readonly ScopedOperatorEvidence[];
 equivalence?:readonly CheckedOperatorEquivalence[];generic?:boolean;namedOrigin?:string;
};

const canonical=(value:unknown):unknown=>Array.isArray(value)?value.map(canonical):value&&typeof value==='object'?Object.fromEntries(Object.entries(value).filter(([,v])=>v!==undefined).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,canonical(v)])):value;
const fingerprint=(value:unknown):string=>JSON.stringify(canonical(value));
const unique=(values:readonly string[]):string[]=>[...new Set(values)].sort();
export function operatorScopeKey(scope:OperatorScope):string {
 return fingerprint({scope:scope.scope,occurrence:scope.occurrence,domain:scope.domain,
  assumptions:Object.fromEntries(Object.entries(scope.assumptions).map(([name,f])=>[name,formulaKey(f)])),
  configuration:scope.configuration??null,dependencies:scope.dependencies??{}});
}
export function operatorTarget(candidate:OperatorCandidate):string {
 return fingerprint({origin:candidate.origin,revision:candidate.revision,instance:candidate.instance??null,
  applicability:formulaKey(candidate.applicability),invocation:formulaKey(candidate.invocation??truth),meaning:candidate.meaning??null});
}

function malformedScope(scope:OperatorScope):string|undefined {
 if(!scope||!['scope','occurrence','domain'].every(key=>typeof scope[key as keyof OperatorScope]==='string'&&!!scope[key as keyof OperatorScope])||!scope.assumptions||Array.isArray(scope.assumptions)||typeof scope.assumptions!=='object')return 'Missing exact occurrence, scope, domain or assumption context';
 if(Object.entries(scope.assumptions).some(([name,f])=>!name||validateFormula(f)))return 'Malformed applicability assumption context';
 if(scope.configuration!==undefined&&(typeof scope.configuration!=='string'||!scope.configuration))return 'Malformed configuration identity';
 if(scope.dependencies!==undefined&&(!scope.dependencies||typeof scope.dependencies!=='object'||Array.isArray(scope.dependencies)||Object.entries(scope.dependencies).some(([name,revision])=>!name||typeof revision!=='string'||!revision)))return 'Malformed dependency snapshot';
 return;
}

/** Full E.7 conclusion, pinned to both meanings and the complete consuming scope. */
export function operatorEquivalenceStatement(left:OperatorCandidate,right:OperatorCandidate,scope:OperatorScope,criterion:OperatorEquivalenceCriterion='pure'):Formula {
 const targets=[operatorTarget(left),operatorTarget(right)].sort();
 const argument={tag:'constant' as const,origin:fingerprint({targets,scope:operatorScopeKey(scope)}),type:'pollyaxis.kernel::OperatorMeaningPair',scope:scope.scope};
 const claim=(name:string):Formula=>({tag:'predicate',origin:`pollyaxis.kernel::operator${name}`,revision:'1',scope:scope.scope,args:[argument]});
 if(criterion==='contextual')return claim('ContextualEquivalence');
 return ['EqualApplicability','EqualCallerConditions','EqualObservationConditions','EquivalentResultDescriptions','EqualResultObservations','PreservedIdentitiesAndMultiplicity'].map(claim).reduce<Formula>((a,b)=>a.tag==='true'?b:{tag:'and',left:a,right:b},truth);
}

function emptySelection(scope:OperatorScope):OperatorSelection {
 return {status:'unresolved',scope,candidates:[],viableOrigins:[],meaningClasses:[],selectedOrigins:[],obligations:[],equivalence:[],diagnostics:[],provenance:[]};
}
const factStatus=(statuses:readonly OperatorEvidenceStatus[]):OperatorEvidenceStatus=>statuses.includes('contradictory')||statuses.includes('established')&&statuses.includes('refuted')?'contradictory':statuses.includes('established')?'established':statuses.includes('refuted')?'refuted':'unresolved';
function appendDiagnostic(result:OperatorSelection,code:string,status:OperatorDiagnostic['status'],origins:string[],reason:string):void {
 result.diagnostics.push({code,status,origins:unique(origins),reason});
}
function validMeaning(meaning:OperatorMeaning|undefined):boolean {
 return !!meaning&&Array.isArray(meaning.parameters)&&meaning.parameters.every(x=>typeof x==='string'&&!!x)&&['result','definition','caller','observation','identities'].every(k=>typeof meaning[k as keyof OperatorMeaning]==='string'&&!!meaning[k as keyof OperatorMeaning]);
}

/** Internal deterministic selection algebra over independently checked source judgements.
 * Signature incompatibility and false applicability are the only exclusion reasons.
 * No result expectation, invocation result or declaration ordering enters this function.
 */
export function selectOperatorMeanings(request:OperatorSelectionRequest):OperatorSelection {
 const result=emptySelection(request.scope),scopeError=malformedScope(request.scope);
 if(scopeError){result.status='invalid';appendDiagnostic(result,'E_OPERATOR_SCOPE','invalid',[],scopeError);return result;}
 const key=operatorScopeKey(request.scope),candidates=new Map<string,OperatorCandidate[]>();
 if(!Array.isArray(request.candidates)){result.status='invalid';appendDiagnostic(result,'E_OPERATOR_INPUT','invalid',[],'Operator candidates are unavailable');return result;}
 for(const c of request.candidates as readonly OperatorCandidate[]){
  if(!c||!c.origin||!c.revision||!['solved','conflict','unresolved'].includes(c.signature)||validateFormula(c.applicability)||c.invocation&&validateFormula(c.invocation)||c.instance!==undefined&&(typeof c.instance!=='string'||!c.instance)||c.provenance!==undefined&&(!Array.isArray(c.provenance)||c.provenance.some(x=>typeof x!=='string'||!x))||c.meaning!==undefined&&!validMeaning(c.meaning)){
   appendDiagnostic(result,'E_OPERATOR_CANDIDATE','invalid',c?.origin?[c.origin]:[],'Malformed operator identity, signature, proposition or meaning account');continue;
  }
  if(request.namedOrigin!==undefined&&c.origin!==request.namedOrigin)continue;
  const list=candidates.get(c.origin)??[];list.push(c);candidates.set(c.origin,list);
 }
 const evidence:ScopedOperatorEvidence[]=[];
 for(const e of request.evidence??[]){
  if(!e||!e.origin||!e.revision||malformedScope(e.scope)||validateFormula(e.proposition)||!['established','refuted','unresolved','contradictory'].includes(e.status)||!Array.isArray(e.provenance)||e.provenance.some(x=>typeof x!=='string'||!x)||e.status!=='unresolved'&&!e.provenance.length){
   appendDiagnostic(result,'E_OPERATOR_EVIDENCE','invalid',e?.origin?[e.origin]:[],'Malformed checked applicability judgement or missing provenance');continue;
  }
  evidence.push(e);
 }
 for(const [origin,aliases] of [...candidates].sort(([a],[b])=>a.localeCompare(b))){
  const c=aliases[0],target=operatorTarget(c);
  const exactAliases=aliases.every(a=>operatorTarget(a)===target);
  const signatures=unique(aliases.map(a=>a.signature));
  const signature=signatures.includes('solved')?'solved':signatures.includes('conflict')?'conflict':'unresolved';
  if(!exactAliases)appendDiagnostic(result,'E_OPERATOR_INSTANCE','invalid',[origin],'Aliases of one origin disagree on revision, instantiation, applicability or meaning');
  if(signatures.includes('solved')&&signatures.includes('conflict'))appendDiagnostic(result,'E_OPERATOR_SIGNATURE','invalid',[origin],'The same operator instance has incompatible signature judgements');
  const records=evidence.filter(e=>e.origin===origin),same:ScopedOperatorEvidence[]=[],ignored:ScopedOperatorEvidence[]=[];
  for(const e of records)(e.revision===c.revision&&(e.instance??null)===(c.instance??null)&&operatorScopeKey(e.scope)===key&&formulaEqual(e.proposition,c.applicability)?same:ignored).push(e);
  const statuses=same.map(e=>e.status);
  if(c.applicability.tag==='true')statuses.push('established');
  if(c.applicability.tag==='false')statuses.push('refuted');
  const applicability=factStatus(statuses),provenance=unique([...aliases.flatMap(a=>a.provenance??[]),...same.flatMap(e=>e.provenance),...(c.applicability.tag==='true'||c.applicability.tag==='false'?['pollyaxis.kernel::logical-constant/1']:[])]);
  const candidate:OperatorCandidateResult={origin,revision:c.revision,...(c.instance?{instance:c.instance}:{}),signature,applicability,proposition:c.applicability,invocation:c.invocation??truth,
   evidence:[...same].sort((a,b)=>fingerprint(a).localeCompare(fingerprint(b))),ignoredEvidence:[...ignored].sort((a,b)=>fingerprint(a).localeCompare(fingerprint(b))),
   provenance,excluded:signature==='conflict'||applicability==='refuted',target};
  if(signature==='conflict')candidate.reason='Established signature incompatibility';
  else if(applicability==='refuted')candidate.reason='Established false applicability';
  result.candidates.push(candidate);
  if(applicability==='contradictory')appendDiagnostic(result,'E_OPERATOR_CONTRADICTION','contradictory',[origin],'Applicable positive and negative evidence concern the same operator judgement');
  if(!candidate.excluded){
   if(signature==='unresolved')result.obligations.push({origin,revision:c.revision,...(c.instance?{instance:c.instance}:{}),scope:request.scope,proposition:c.applicability,role:'signature',status:'unresolved',provenance});
   if(applicability==='unresolved')result.obligations.push({origin,revision:c.revision,...(c.instance?{instance:c.instance}:{}),scope:request.scope,proposition:c.applicability,role:'applicability',status:'unresolved',provenance});
  }
 }
 const viable=result.candidates.filter(c=>!c.excluded),byOrigin=new Map(viable.map(c=>[c.origin,c]));
 result.viableOrigins=viable.map(c=>c.origin);
 const components=new Map(viable.map(c=>[c.origin,c.origin]));
 const root=(origin:string):string=>{let r=origin;while(components.get(r)!==r)r=components.get(r)!;return r;};
 const merge=(a:string,b:string)=>{const first=root(a),second=root(b);if(first!==second){const [before,after]=[first,second].sort();components.set(after,before);}};
 for(const e of request.equivalence??[]){
  if(!e||!e.id||!e.left||!e.right||!e.leftTarget||!e.rightTarget||malformedScope(e.scope)||!['pure','contextual'].includes(e.criterion)||!['established','unresolved','invalid','engine-failure'].includes(e.status)||!Array.isArray(e.provenance)||e.provenance.some(x=>typeof x!=='string'||!x)||e.status==='established'&&!e.provenance.length){
   appendDiagnostic(result,'E_OPERATOR_EQUIVALENCE','invalid',[], 'Malformed checked equivalence judgement');continue;
  }
  result.equivalence.push(e);
  const left=byOrigin.get(e.left),right=byOrigin.get(e.right);
  if(!left||!right||operatorScopeKey(e.scope)!==key)continue;
  if(left.target!==e.leftTarget||right.target!==e.rightTarget){appendDiagnostic(result,'E_OPERATOR_EQUIVALENCE_TARGET','invalid',[e.left,e.right],'Equivalence does not identify the current complete operator meanings');continue;}
  if(e.status==='engine-failure'){appendDiagnostic(result,'E_OPERATOR_EQUIVALENCE_ENGINE','engine-failure',[e.left,e.right],e.reason??'Equivalence checker failed');continue;}
  if(e.status==='invalid'){appendDiagnostic(result,'E_OPERATOR_EQUIVALENCE','invalid',[e.left,e.right],e.reason??'Equivalence certificate is invalid');continue;}
  if(e.status==='established')merge(e.left,e.right);
 }
 const classes=new Map<string,string[]>();
 for(const c of viable){const name=root(c.origin);classes.set(name,[...(classes.get(name)??[]),c.origin]);}
 result.meaningClasses=[...classes.values()].map(unique).sort((a,b)=>a[0].localeCompare(b[0]));
 result.equivalence.sort((a,b)=>fingerprint(a).localeCompare(fingerprint(b)));
 result.provenance=unique([...result.candidates.flatMap(c=>c.provenance),...result.equivalence.filter(e=>e.status==='established'&&byOrigin.has(e.left)&&byOrigin.has(e.right)&&operatorScopeKey(e.scope)===key).flatMap(e=>e.provenance)]);
 if(result.diagnostics.some(d=>d.status==='engine-failure'))result.status='engine-failure';
 else if(result.diagnostics.some(d=>d.status==='invalid'))result.status='invalid';
 else if(result.diagnostics.some(d=>d.status==='contradictory'))result.status='contradictory';
 else if(!viable.length)result.status='refuted';
 else if(result.meaningClasses.length>1){result.status='ambiguous';appendDiagnostic(result,'E_OPERATOR_AMBIGUOUS','ambiguous',result.viableOrigins,'More than one possible operator meaning remains');}
 else {
  const established=viable.filter(c=>c.signature==='solved'&&c.applicability==='established');
  if(established.length){result.status='selected';result.selectedOrigins=result.meaningClasses[0];result.selectedOrigin=established.map(c=>c.origin).sort()[0];result.obligations=result.obligations.filter(o=>o.origin===result.selectedOrigin);}
  else if(viable.length===1&&viable[0].signature==='solved'&&request.generic){result.status='conditional';result.selectedOrigins=[viable[0].origin];result.selectedOrigin=viable[0].origin;}
  else {result.status='unresolved';appendDiagnostic(result,'E_OPERATOR_APPLICABILITY','unresolved',result.viableOrigins,'The remaining meaning requires established applicability and a unique signature instantiation');}
 }
 return result;
}

function contextError(scope:OperatorScope,context:ProofContext):string|undefined {
 if(malformedScope(scope))return malformedScope(scope);
 if(!context||context.scope!==scope.scope||!context.assumptions||!(context.allowedRoots instanceof Set))return 'Independent proof context differs from the consuming operator scope';
 if(Object.values(context.assumptions).some(f=>validateFormula(f))||fingerprint(Object.fromEntries(Object.entries(context.assumptions).map(([name,f])=>[name,formulaKey(f)])))!==fingerprint(Object.fromEntries(Object.entries(scope.assumptions).map(([name,f])=>[name,formulaKey(f)]))))return 'Independent proof assumptions differ from the exact applicability context';
 return;
}
function proofProvenance(proof:ProofResult):string[] {
 return unique([...(proof.usedRules??[]).map(r=>`${r.origin}@${r.revision}:${r.checker}`),...proof.usedAssumptions.map(x=>`assumption:${x}`),...proof.usedTrust.map(x=>`trust:${x}`)]);
}
/** Certificates cannot confer their own authority or narrow the required domain. */
export function verifyOperatorEquivalence(certificate:OperatorEquivalenceCertificate,left:OperatorCandidate,right:OperatorCandidate,scope:OperatorScope,context:ProofContext):CheckedOperatorEquivalence {
 const outcome:CheckedOperatorEquivalence={id:certificate.id,left:certificate.left,right:certificate.right,leftTarget:certificate.leftTarget,rightTarget:certificate.rightTarget,scope:certificate.scope,criterion:certificate.criterion,status:'invalid',provenance:[]};
 const fail=(status:CheckedOperatorEquivalence['status'],reason:string)=>({...outcome,status,reason});
 const error=contextError(scope,context);
 if(error)return fail('invalid',error);
 if(!certificate.id||!['pure','contextual'].includes(certificate.criterion)||malformedScope(certificate.scope)||operatorScopeKey(certificate.scope)!==operatorScopeKey(scope))return fail('invalid','Equivalence scope, domain, configuration or dependencies differ');
 if(!certificate.proof||!Array.isArray(certificate.proof.nodes)||typeof certificate.proof.target!=='string'||!certificate.proof.target)return fail('invalid','Equivalence requires an exact checked derivation');
 if(left.origin!==certificate.left||right.origin!==certificate.right||operatorTarget(left)!==certificate.leftTarget||operatorTarget(right)!==certificate.rightTarget)return fail('invalid','Equivalence certificate does not bind the current source meanings and instantiations');
 if(!validMeaning(left.meaning)||!validMeaning(right.meaning))return fail('unresolved','Complete caller, observation, result, identity and definition accounts are required');
 if(!certificate.provenance?.length||certificate.provenance.some(x=>typeof x!=='string'||!x))return fail('invalid','Equivalence proof provenance is missing');
 const proof=verifyProof(certificate.proof.nodes,certificate.proof.target,operatorEquivalenceStatement(left,right,scope,certificate.criterion),context);
 return {...outcome,status:proof.category==='engine-failure'?'engine-failure':proof.status,proof,provenance:unique([...certificate.provenance,...proofProvenance(proof)]),...(proof.reason?{reason:proof.reason}:{})};
}

/** Propositional consequences are proved in the existing scoped kernel.
 * An abstract countervaluation never becomes false applicability.
 */
function decideCondition(proposition:Formula,scope:OperatorScope,context:ProofContext):{status:OperatorEvidenceStatus|'invalid'|'engine-failure';positive?:ProofResult;negative?:ProofResult;reason?:string} {
 const malformed=validateFormula(proposition)??contextError(scope,context);if(malformed)return {status:'invalid',reason:malformed};
 try{
  const nodes:ProofNode[]=[];
  for(const [name,conclusion] of Object.entries(context.assumptions).sort(([a],[b])=>a.localeCompare(b)))nodes.push({id:`assumption:${name}`,rule:'assumption',conclusion,premises:[],root:name});
  for(const name of [...context.allowedRoots].sort())if(Object.hasOwn(context.trusted,name))nodes.push({id:`trusted:${name}`,rule:'trusted',conclusion:context.trusted[name],premises:[],root:name});
  const normalise=(f:Formula)=>normaliseProofFormula(f,context.booleanValues,context.nativeConsumer);
  if(entail(nodes.map(n=>normalise(n.conclusion)),truth,{maxAtoms:context.maxAtoms}).status==='contradictory')return {status:'contradictory',reason:'The independent applicability context contains contradictory admitted premises'};
  const attempt=(conclusion:Formula)=>verifyProof([...nodes,{id:'operator:conclusion',rule:'finite-boolean',conclusion,premises:nodes.map(n=>n.id),root:null}],'operator:conclusion',conclusion,context);
  const positive=attempt(proposition),negative=attempt({tag:'not',arg:proposition});
  if(positive.category==='engine-failure'||negative.category==='engine-failure')return {status:'engine-failure',positive,negative,reason:positive.category==='engine-failure'?positive.reason:negative.reason};
  if(positive.status==='established'&&negative.status==='established')return {status:'contradictory',positive,negative};
  return {status:positive.status==='established'?'established':negative.status==='established'?'refuted':'unresolved',positive,negative};
 }catch(error){return {status:'engine-failure',reason:`Operator proof evaluation failed: ${(error as Error).message}`};}
}

export type OperatorResolutionRequest=Omit<OperatorSelectionRequest,'evidence'|'equivalence'>&{
 context:ProofContext;proofs?:readonly OperatorApplicabilityProof[];certificates?:readonly OperatorEquivalenceCertificate[];
 /** Already checked source judgements from MathematicsChecker, not certificate inputs. */
 checkedEvidence?:readonly ScopedOperatorEvidence[];
};
/** External proof admission and source selection share the same E.6 kernel. */
export function resolveOperator(request:OperatorResolutionRequest):OperatorSelection {
 const error=contextError(request.scope,request.context);
 if(error){const result=emptySelection(request.scope);result.status='invalid';appendDiagnostic(result,'E_OPERATOR_CONTEXT','invalid',[],error);return result;}
 const facts:ScopedOperatorEvidence[]=[...(request.checkedEvidence??[])],diagnostics:OperatorDiagnostic[]=[],equivalence:CheckedOperatorEquivalence[]=[];
 for(const candidate of request.candidates){
  if(request.namedOrigin!==undefined&&candidate.origin!==request.namedOrigin)continue;
  const decision=decideCondition(candidate.applicability,request.scope,request.context);
  if(decision.status==='invalid'||decision.status==='engine-failure'){diagnostics.push({code:'E_OPERATOR_PROOF_CONTEXT',status:decision.status,origins:[candidate.origin],reason:decision.reason??'Applicability proof context failed'});continue;}
  const proof=decision.status==='established'?decision.positive:decision.status==='refuted'?decision.negative:undefined;
  facts.push({id:`automatic:${candidate.origin}`,origin:candidate.origin,revision:candidate.revision,...(candidate.instance?{instance:candidate.instance}:{}),scope:request.scope,proposition:candidate.applicability,status:decision.status,provenance:proof?proofProvenance(proof):decision.status==='contradictory'?['pollyaxis.kernel::context-consistency/1']:[],...(proof?{usedAssumptions:proof.usedAssumptions,usedTrust:proof.usedTrust,usedRules:proof.usedRules}:{})});
 }
 for(const record of request.proofs??[]){
  const candidate=request.candidates.find(c=>c.origin===record.origin&&c.revision===record.revision&&(c.instance??null)===(record.instance??null));
  if(!candidate||request.namedOrigin!==undefined&&candidate.origin!==request.namedOrigin)continue;
  if(malformedScope(record.scope)||!record.id||!record.provenance?.length||record.provenance.some(p=>typeof p!=='string'||!p)||!['positive','negative'].includes(record.polarity)){diagnostics.push({code:'E_OPERATOR_APPLICABILITY_PROOF',status:'invalid',origins:[record.origin],reason:'Malformed applicability proof record'});continue;}
  if(operatorScopeKey(record.scope)!==operatorScopeKey(request.scope))continue;
  const proposition=record.polarity==='positive'?candidate.applicability:{tag:'not' as const,arg:candidate.applicability};
  const checked=verifyProof(record.proof.nodes,record.proof.target,proposition,request.context);
  if(checked.status==='invalid'||checked.category==='engine-failure')diagnostics.push({code:'E_OPERATOR_APPLICABILITY_PROOF',status:checked.category==='engine-failure'?'engine-failure':'invalid',origins:[record.origin],reason:checked.reason??'Applicability proof failed'});
  facts.push({id:record.id,origin:candidate.origin,revision:candidate.revision,...(candidate.instance?{instance:candidate.instance}:{}),scope:record.scope,proposition:candidate.applicability,status:checked.status==='established'?(record.polarity==='positive'?'established':'refuted'):'unresolved',provenance:unique([...record.provenance,...proofProvenance(checked)]),usedAssumptions:checked.usedAssumptions,usedTrust:checked.usedTrust,usedRules:checked.usedRules});
 }
 for(const certificate of request.certificates??[]){
  const left=request.candidates.find(c=>c.origin===certificate.left),right=request.candidates.find(c=>c.origin===certificate.right);
  if(left&&right)equivalence.push(verifyOperatorEquivalence(certificate,left,right,request.scope,request.context));
 }
 const result=selectOperatorMeanings({...request,evidence:facts,equivalence});
 result.diagnostics.push(...diagnostics);
 if(diagnostics.some(d=>d.status==='engine-failure'))result.status='engine-failure';
 else if(diagnostics.some(d=>d.status==='invalid'))result.status='invalid';
 if(result.status==='invalid'||result.status==='engine-failure'){delete result.selectedOrigin;result.selectedOrigins=[];}
 return result;
}

export type OperatorInvocationResult={
 status:'established'|'conditional'|'refuted'|'unresolved'|'contradictory'|'invalid'|'engine-failure';
 selection:OperatorSelection;origin?:string;proposition?:Formula;obligations:OperatorObligation[];provenance:string[];reason?:string;
};
/** Invocation failure has no path back to candidate collection or selection. */
export function checkOperatorInvocation(selection:OperatorSelection,context:ProofContext,proof?:OperatorProof):OperatorInvocationResult {
 const result:OperatorInvocationResult={status:'unresolved',selection,obligations:[...selection.obligations],provenance:[...selection.provenance]};
 if(selection.status==='invalid'||selection.status==='engine-failure'||selection.status==='contradictory')return {...result,status:selection.status,reason:'Operator meaning was not admitted'};
 if(selection.status==='refuted')return {...result,status:'refuted',reason:'No applicable operator meaning'};
 if(selection.status==='conditional')return {...result,status:'conditional',origin:selection.selectedOrigin,reason:'Conditional applicability remains a caller obligation'};
 if(selection.status!=='selected'||!selection.selectedOrigin)return {...result,reason:'Invocation requires a selected operator meaning'};
 const candidate=selection.candidates.find(c=>c.origin===selection.selectedOrigin);
 if(!candidate)return {...result,status:'invalid',reason:'Selected origin is absent from the retained candidate set'};
 result.origin=candidate.origin;result.proposition=candidate.invocation;
 const error=contextError(selection.scope,context);if(error)return {...result,status:'invalid',reason:error};
 let status:OperatorInvocationResult['status'];let reason:string|undefined;
 if(proof){
  const checked=verifyProof(proof.nodes,proof.target,candidate.invocation,context);
  status=checked.category==='engine-failure'?'engine-failure':checked.status;reason=checked.reason;result.provenance=unique([...result.provenance,...proofProvenance(checked)]);
 }else{
  const decision=decideCondition(candidate.invocation,selection.scope,context);status=decision.status;reason=decision.reason;
  for(const p of [decision.positive,decision.negative])if(p?.status==='established')result.provenance=unique([...result.provenance,...proofProvenance(p)]);
 }
 if(status==='unresolved')result.obligations.push({origin:candidate.origin,revision:candidate.revision,...(candidate.instance?{instance:candidate.instance}:{}),scope:selection.scope,proposition:candidate.invocation,role:'invocation',status:'unresolved',provenance:candidate.provenance});
 return {...result,status,...(reason?{reason}:{})};
}
