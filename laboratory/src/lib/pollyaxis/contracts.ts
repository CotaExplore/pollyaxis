import {entail,truth,falsity,atomsOf,formulaEqual,formulaKey,termFingerprint,type Formula,type Decision} from './propositions.ts';
import {verifyProof,type ProofNode,type ProofContext,type ProofResult} from './proof-kernel.ts';
import {demandUseKey,validateDemand,type Demand} from './observation-demand.ts';
/** Appendix D: inferred, complete and partial are distinct publication modes. */
export type ContractMode='inferred'|'complete'|'partial';
export type ContractResult={mode:ContractMode;published:Formula[];residual:Formula[];sufficiency:Decision;admitted:boolean};
const conjunction=(parts:Formula[]):Formula=>parts.reduce((a,b)=>({tag:'and',left:a,right:b}),truth);
export function checkContract(mode:ContractMode,written:Formula[],bodyNeeds:Formula[],options:{completeTheory?:boolean;maxAtoms?:number;signatureFacts?:Formula[];evidence?:Formula[]}={}):ContractResult {
 const background=[...(options.signatureFacts??[]),...(options.evidence??[])],consistency=entail(background,truth,{maxAtoms:options.maxAtoms});
 if(consistency.status==='contradictory')return {mode,published:mode==='inferred'?[...bodyNeeds]:mode==='partial'?[...written,...bodyNeeds]:[...written],residual:mode==='complete'?[]:[...bodyNeeds],sufficiency:consistency,admitted:false};
 if(mode==='inferred')return {mode,published:[...bodyNeeds],residual:[...bodyNeeds],sufficiency:{status:'established',method:'source-derived-inferred',atoms:[]},admitted:true};
 if(mode==='partial')return {mode,published:[...written,...bodyNeeds],residual:[...bodyNeeds],sufficiency:{status:'established',method:'source-derived-partial',atoms:[]},admitted:true};
 const body=conjunction(bodyNeeds);
 const closed=[...background,...written,...bodyNeeds].every(f=>atomsOf(f).size===0);
 // Written requirements restrict the caller domain. They are not assertions that
 // every caller satisfies them, and may deliberately describe an empty domain.
 const obligation:Formula={tag:'implies',left:conjunction(written),right:body};
 const sufficiency:Decision=bodyNeeds.length===0?{status:'established',method:'no-body-obligations',atoms:[]}:entail(background,obligation,{maxAtoms:options.maxAtoms,completeTheory:options.completeTheory??closed});
 return {mode,published:[...written],residual:[],sufficiency,admitted:sufficiency.status==='established'};
}

/** D.6.2/G.4: an offered callable must accept every use permitted by its view.
 * Mathematical preconditions and observation/completion contracts are independent.
 */
export type ObservationRelationReference={origin:string;revision:string;scope:string};
export type CallableObservationContract={
 scope:string;category:'fn'|'predicate'|'operation';captures:string[];identities:string[];resources:string[];
 observations:{name:string;relation:ObservationRelationReference;completion:ObservationRelationReference;demand:Demand}[];
};
export type CallableViewDecision={status:'established'|'refuted'|'unresolved'|'invalid'|'contradictory';preconditions:Decision;observation:'preserved'|'unresolved';reason?:string;proof?:ProofResult};

/** This projection includes availability as well as mathematical requirements. */
export function demandAvailabilityFormula(d:Demand):{formula:Formula;gaps:string[]} {
 const gaps=new Set<string>();
 const and=(items:Formula[])=>items.reduce<Formula>((a,b)=>a.tag==='true'?b:b.tag==='true'?a:{tag:'and',left:a,right:b},truth);
 const or=(items:Formula[])=>items.reduce<Formula>((a,b)=>a.tag==='false'?b:{tag:'or',left:a,right:b},falsity);
 const visit=(x:Demand,bound=new Set<string>()):Formula=>{
  if(x.tag==='none')return truth;
  if(x.tag==='observe'){
   if(x.term&&x.relation)return {tag:'predicate',origin:`Defined(${JSON.stringify(x.observation)})`,...x.relation,args:[x.term]};
   if(bound.has(x.origin))gaps.add(`Quantified observation lacks its typed subject: ${x.origin}`);
   return {tag:'atom',origin:`Defined(${JSON.stringify([x.origin,x.observation])})`};
  }
  if(x.tag==='condition'){
   if(!x.formula)gaps.add(`Unformed condition ${x.condition}`);
   if((!x.formula||x.formula.tag==='atom')&&[...bound].some(origin=>x.condition.includes(origin)))gaps.add(`Quantified condition lacks its typed subject: ${x.condition}`);
   return x.formula??{tag:'atom',origin:x.condition};
  }
  if(x.tag==='use'){
   if(x.kind!=='latent')gaps.add(`Unadmitted ${x.kind} observation ${x.origin}`);
   const available:Formula=x.terms&&x.relation?{tag:'predicate',origin:`AvailableUse(${JSON.stringify([x.origin,x.observation,x.genericArguments??[]])})`,...x.relation,args:x.terms}:{tag:'atom',origin:demandUseKey(x)};
   if(available.tag==='atom'&&[...bound].some(origin=>x.origin.includes(origin)||x.arguments.some(argument=>argument.includes(origin))))gaps.add(`Quantified invocation lacks typed observation arguments: ${x.origin}`);
   return and([available,x.requirement??truth]);
  }
  if(x.tag==='unresolved'){gaps.add(x.reason);return {tag:'atom',origin:`Unresolved(${x.reason})`};}
  if(x.tag==='guard'){
   if((!x.formula||x.formula.tag==='atom')&&[...bound].some(origin=>x.condition.includes(origin)))gaps.add(`Quantified guard lacks its typed subject: ${x.condition}`);
   return and([x.when?x.formula??{tag:'atom',origin:x.condition}:{tag:'not',arg:x.formula??{tag:'atom',origin:x.condition}},visit(x.body,bound)]);
  }
  if(x.tag==='forall'||x.tag==='exists'){
   const body=visit(x.body,new Set(bound).add(x.binder));if(x.tag==='forall'&&body.tag==='true')return truth;
   if(!x.variable||!x.reference){gaps.add(`Exact domain for ${x.domain} is unavailable`);return {tag:'atom',origin:`${x.tag}(${x.binder},${x.domain},${formulaKey(body)})`};}
   return {tag:x.tag,binder:x.variable,domain:x.reference,body};
  }
  return x.tag==='and'?and(x.items.map(item=>visit(item,bound))):or(x.items.map(item=>visit(item,bound)));
 };
 return {formula:visit(d),gaps:[...gaps]};
}
const strings=(x:unknown):x is string[]=>Array.isArray(x)&&x.every(v=>typeof v==='string');
const record=(x:unknown):x is Record<string,unknown>=>!!x&&typeof x==='object'&&!Array.isArray(x);
const relation=(x:unknown):x is ObservationRelationReference=>record(x)&&['origin','revision','scope'].every(k=>typeof x[k]==='string'&&x[k]!=='' )&&Object.keys(x).length===3;
function observationContract(x:unknown):x is CallableObservationContract {
 if(!record(x)||Object.keys(x).some(k=>!['scope','category','captures','identities','resources','observations'].includes(k))||typeof x.scope!=='string'||!x.scope||!['fn','predicate','operation'].includes(String(x.category))||!strings(x.captures)||!strings(x.identities)||!strings(x.resources)||!Array.isArray(x.observations)||!x.observations.length)return false;
 const seen=new Set<string>();
 for(const q of x.observations){if(!record(q)||Object.keys(q).some(k=>!['name','relation','completion','demand'].includes(k))||typeof q.name!=='string'||!q.name||seen.has(q.name)||!relation(q.relation)||!relation(q.completion)||validateDemand(q.demand))return false;seen.add(q.name);}
 return true;
}
const sameSet=(a:string[],b:string[])=>a.length===new Set(a).size&&b.length===new Set(b).size&&a.length===b.length&&a.every(x=>b.includes(x));
const sameRelation=(a:ObservationRelationReference,b:ObservationRelationReference)=>a.origin===b.origin&&a.revision===b.revision&&a.scope===b.scope;
function contractIdentity(c:CallableObservationContract):unknown {
 const demand=(d:Demand):unknown=>{
  if(d.tag==='none')return ['none'];
  if(d.tag==='observe')return ['observe',d.origin,d.observation,d.term?termFingerprint(d.term):null,d.relation,d.site?.scope];
  if(d.tag==='condition')return ['condition',d.condition,d.role,d.formula?formulaKey(d.formula):null,d.site?.scope];
  if(d.tag==='guard')return ['guard',d.condition,d.when,d.formula?formulaKey(d.formula):null,d.test?[d.test.subject,[...d.test.origins].sort(),!!d.test.complement]:null,demand(d.body),d.site?.scope];
  if(d.tag==='forall'||d.tag==='exists')return [d.tag,d.binder,d.domain,d.variable,d.reference,demand(d.body),d.site?.scope];
  if(d.tag==='use')return ['use',demandUseKey(d),d.kind,d.requirement?formulaKey(d.requirement):null,d.terms?.map(termFingerprint),d.relation,d.site?.scope];
  if(d.tag==='unresolved')return ['unresolved',d.reason];
  return [d.tag,!!d.exhaustiveChoice,d.items.map(x=>JSON.stringify(demand(x))).sort()];
 };
 return {scope:c.scope,category:c.category,captures:[...c.captures].sort(),identities:[...c.identities].sort(),resources:[...c.resources].sort(),observations:c.observations.map(q=>({name:q.name,relation:[q.relation.origin,q.relation.revision,q.relation.scope],completion:[q.completion.origin,q.completion.revision,q.completion.scope],demand:demand(q.demand)})).sort((a,b)=>a.name.localeCompare(b.name))};
}
/** The consumer constructs this proposition from the exact view and actual interfaces. */
export function observationPreservationGoal(view:CallableObservationContract,actual:CallableObservationContract):Formula {
 return {tag:'atom',origin:`ObservationPreservation(${JSON.stringify([contractIdentity(view),contractIdentity(actual)])})`};
}
export function checkCallableView(viewConditions:Formula[],actualConditions:Formula[],
  observations:{view:unknown;actual:unknown;preservationCertificate?:boolean;preservation?:{nodes:ProofNode[];target:string}},
  assumptions:Formula[]=[],options:{maxAtoms?:number;completeTheory?:boolean;observationContext?:ProofContext}={}):CallableViewDecision {
 const antecedent=[...assumptions,...viewConditions];
 const closed=[...antecedent,...actualConditions].every(f=>atomsOf(f).size===0);
 const preconditions=entail(assumptions,{tag:'implies',left:conjunction(viewConditions),right:conjunction(actualConditions)},{maxAtoms:options.maxAtoms??16,completeTheory:options.completeTheory??closed});
 let observation:'preserved'|'unresolved'='unresolved',reason:string|undefined,proof:ProofResult|undefined;
 // A shared observation identifier is an admitted interface reference, not a record
 // whose fields can assert that its own preservation has already been checked.
 if(typeof observations.view==='string'&&observations.view.length&&observations.view===observations.actual)observation='preserved';
 else if(observationContract(observations.view)&&observationContract(observations.actual)){
  const view=observations.view,actual=observations.actual;
  const sameEnvelope=view.scope===actual.scope&&view.category===actual.category&&sameSet(view.captures,actual.captures)&&sameSet(view.identities,actual.identities)&&sameSet(view.resources,actual.resources);
  let preserved=sameEnvelope;
  for(const promised of view.observations){
   const offered=actual.observations.find(q=>q.name===promised.name);
   if(!offered||!sameRelation(promised.relation,offered.relation)||!sameRelation(promised.completion,offered.completion)){preserved=false;continue;}
   const v=demandAvailabilityFormula(promised.demand),a=demandAvailabilityFormula(offered.demand);
   if(v.gaps.length||a.gaps.length||entail(assumptions,{tag:'implies',left:conjunction([...viewConditions,v.formula]),right:a.formula},{maxAtoms:options.maxAtoms??16}).status!=='established')preserved=false;
  }
  if(preserved)observation='preserved';
  else if(observations.preservation&&options.observationContext){
   proof=options.observationContext.scope!==view.scope?{status:'invalid',reason:'Observation preservation proof has the wrong consumer scope',usedAssumptions:[],usedTrust:[]}:verifyProof(observations.preservation.nodes,observations.preservation.target,observationPreservationGoal(view,actual),options.observationContext);
   // A conditional proof may depend only on caller facts already provided here.
   const escaping=proof.usedAssumptions.some(name=>!antecedent.some(f=>formulaEqual(f,options.observationContext!.assumptions[name])));
   if(proof.status==='established'&&!escaping)observation='preserved';
   else if(escaping){reason='Observation proof depends on an assumption outside the view caller context';proof={...proof,status:'invalid',reason};}
   else reason=proof.reason;
  }
 }else reason='An admitted observation identifier or a complete observation interface is required';
 const status:CallableViewDecision['status']=proof?.status==='invalid'?'invalid':preconditions.status==='contradictory'?'contradictory':preconditions.status==='refuted'?'refuted':preconditions.status==='established'&&observation==='preserved'?'established':'unresolved';
 return {status,preconditions,observation,proof,reason:reason??(status==='unresolved'?'Caller implication or full observation/completion preservation has not been established':undefined)};
}

/** D.3. Joint formation proves the admissibility of all clause occurrences.
 * It does not supply any of their truth values as facts to the caller. */
export type ClauseFormationTarget={
 origin:string;scope:string;phase:'static-required';role:'clause-formation';signature:string;
 sources:{id:string;sha256:string}[];
 dependencies:{origin:string;revision:string;digest:string}[];
 signatureFacts:Formula[];
 clauses:{
  source:{id:string;start:number;end:number};
  admissions:{source:string;start:number;end:number;origin:string;signatureFacts:Formula[]}[];
  proposition:Formula;requirements:Formula[];
 }[];
};
export type ClauseFormationCertificate={nodes:ProofNode[];target:string};
export type ClauseFormationEvidence={target:ClauseFormationTarget;goal:Formula;certificate:ClauseFormationCertificate;proof:ProofResult};

export function clauseFormationGoal(target:ClauseFormationTarget):Formula {
 // Sorting retains multiplicity and source identity without imposing a dependency
 // order on the clauses, the admission sites or their formation prerequisites.
 const keys=(facts:Formula[])=>facts.map(fact=>formulaKey(fact)).sort();
 const clauses=target.clauses.map(clause=>JSON.stringify([
  clause.source.id,clause.source.start,clause.source.end,formulaKey(clause.proposition),keys(clause.requirements),
  clause.admissions.map(site=>JSON.stringify([site.source,site.start,site.end,site.origin,keys(site.signatureFacts)])).sort(),
 ])).sort();
 const identity=[target.origin,target.scope,target.phase,target.role,target.signature,
  target.sources.map(source=>JSON.stringify([source.id,source.sha256])).sort(),
  target.dependencies.map(item=>JSON.stringify([item.origin,item.revision,item.digest])).sort(),
  keys(target.signatureFacts),clauses];
 return {tag:'atom',origin:`ClauseFormation(${JSON.stringify(identity)})`};
}

export function checkClauseFormation(target:ClauseFormationTarget,certificate:ClauseFormationCertificate,context:ProofContext):ProofResult {
 const invalid=(reason:string):ProofResult=>({status:'invalid',category:'invalidity',usedAssumptions:[],usedTrust:[],reason});
 if(target.phase!=='static-required'||target.role!=='clause-formation'||target.scope!==context.scope||!target.clauses.length)return invalid('Clause formation must be established in its original static scope');
 if(!certificate||!Array.isArray(certificate.nodes)||typeof certificate.target!=='string')return invalid('Missing simultaneous formation proof');
 const proof=verifyProof(certificate.nodes,certificate.target,clauseFormationGoal(target),{...context,assumptions:{}});
 return proof.usedAssumptions.length?invalid('Simultaneous formation requires an independent theorem'):proof;
}
