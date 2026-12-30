import {entail,truth,formulaEqual,formulaKey,formulaScopes,freeVariables,termVariables,termFingerprint,termEqual,domainEqual,domainKey,substituteFormula,substituteTerm,SubstitutionError,validateFormula,validateTerm,validateDomain,validateEquality,decideRational,type Formula,type Term,type VariableTerm,type DomainReference,type EqualityReference,type RationalTheory} from './propositions.ts';
import {evaluateNativeProposition,nativeEqualityInterface,type NativeConsumer,type InterfaceEnvironment} from './interfaces.ts';

/** Appendix F: finite grounded derivations. This checker does not grant source names authority. */
export type ProofRule='assumption'|'trusted'|'truth'|'and-intro'|'and-left'|'and-right'|'implies-elim'|'implies-intro'|'or-left'|'or-right'|'or-elim'|'not-intro'|'finite-boolean'
 | 'not-elim'|'forall-intro'|'forall-elim'|'exists-intro'|'exists-elim'|'eq-refl'|'eq-symm'|'eq-trans'|'eq-congruence'|'eq-substitute'|'rational'|'finite-domain'|'induction'|'coinduction'|'derived';
export type RuleReference={origin:string;revision:string;checker:string};
export type EqualityInterface={reference:EqualityReference;substitution:boolean;congruence:Record<string,{revision:string;scope?:string;parameterEqualities:EqualityReference[]}>;
 substitutionPredicates?:Record<string,{revision:string;scope:string;parameterEqualities:EqualityReference[]}>;membershipDomains?:DomainReference[]};
export type DomainCoverage={domain:DomainReference;elements:Term[];provenance:string;assumptions:Record<string,Formula>;trust:Record<string,Formula>};
export type WellFoundedRelation={origin:string;revision:string;scope:string;domain:DomainReference;first:VariableTerm;second:VariableTerm;relation:Formula};
export type CoinductionInterface={origin:string;revision:string;scope:string;variable:VariableTerm;domain:DomainReference;candidate:Formula;property:Formula;postfixed:Formula};
export type BooleanValueInterface={origin:string;revision:string;scope:string;type:string};
/** Explicitly admitted schematic roots retain their parameter and premise interface. */
export type TrustedSchema={origin:string;revision:string;scope:string;consumerScopes:ReadonlySet<string>;parameters:VariableTerm[];typeParameters:string[];assumptions:Record<string,Formula>;conclusion:Formula};
export type DerivedRule={origin:string;revision:string;scope:string;parameters:VariableTerm[];assumptions:Record<string,Formula>;conclusion:Formula;nodes:ProofNode[];target:string;
 signatureFacts?:Formula[];derivedRules?:Record<string,DerivedRule>;context?:Omit<ProofContext,'scope'|'assumptions'|'trusted'|'allowedRoots'|'derivedRules'>;genericParameters?:string[];typeSubstitution?:Record<string,string>;domainSubstitution?:{source:DomainReference;target:DomainReference}[]};
export type ProofData={variable?:VariableTerm;witness?:Term;membershipAssumption?:string;bodyAssumption?:string;binder?:VariableTerm;template?:Formula;equality?:EqualityReference;coverage?:string;witnesses?:Term[];family?:string;hypothesis?:string;rule?:string;substitutions?:Record<string,Term>};
export type ProofNode={id:string;rule:ProofRule;conclusion:Formula;premises:string[];root:string|null;discharges?:string[];data?:ProofData;ruleReference?:RuleReference;scope?:string;provenance?:string[]};
export type ProofContext={assumptions:Record<string,Formula>;trusted:Record<string,Formula>;allowedRoots:ReadonlySet<string>;scope:string;
 variables?:Record<string,VariableTerm>;allowedScopes?:ReadonlySet<string>;equalities?:Record<string,EqualityInterface>;domains?:Record<string,DomainCoverage>;rationalTheories?:Record<string,RationalTheory>;wellFoundedRelations?:Record<string,WellFoundedRelation>;coinduction?:Record<string,CoinductionInterface>;derivedRules?:Record<string,DerivedRule>;ruleOrigins?:Partial<Record<ProofRule,RuleReference>>;booleanValues?:BooleanValueInterface;nativeConsumer?:NativeConsumer;trustedSchemas?:Record<string,TrustedSchema>;maxNodes?:number;maxAtoms?:number};
export type ProofResult={status:'established'|'invalid'|'unresolved';reason?:string;category?:'invalidity'|'unsupported'|'refutation'|'incomplete'|'engine-failure';countermodel?:Record<string,boolean>;conclusion?:Formula;usedAssumptions:string[];usedTrust:string[];usedRules?:RuleReference[];trustStatements?:Record<string,Formula[]>;trustedSchemas?:Record<string,TrustedSchema>;scope?:string};
export const KERNEL_RULE_REVISION='1';
export const kernelRuleReference=(rule:ProofRule):RuleReference=>({origin:`pollyaxis.kernel::${rule}`,revision:KERNEL_RULE_REVISION,checker:'pollyaxis.scoped-proof/1'});
/** A schema authority is a root; its open conclusion is never a new instance root. */
export function trustedSchemaStatement(schema:TrustedSchema):Formula {
 const identity=JSON.stringify([schema.origin,schema.revision,schema.scope,[...schema.consumerScopes].sort(),schema.parameters.map(termFingerprint),[...schema.typeParameters].sort(),Object.entries(schema.assumptions).sort(([a],[b])=>a.localeCompare(b)).map(([label,f])=>[label,formulaKey(f)]),formulaKey(schema.conclusion)]);
 return {tag:'predicate',origin:'pollyaxis.kernel::trustedSchemaAuthority',revision:'1',scope:schema.scope,args:[{tag:'constant',origin:identity,type:'pollyaxis.kernel::TrustedSchema',scope:schema.scope}]};
}
/** This interpretation recognises only the exact admitted native equality declaration. */
export function equalityStatement(formula:Formula,environment?:InterfaceEnvironment):Extract<Formula,{tag:'equal'}>|undefined {
 if(formula.tag==='equal')return formula;
 if(formula.tag!=='predicate'||!environment)return;
 const equality=nativeEqualityInterface(formula.origin,environment)?.reference;
 if(equality&&formula.revision===equality.revision&&formula.scope===equality.scope&&formula.args.length===2&&formula.args.every(t=>t.type===equality.type))return {tag:'equal',equality,first:formula.args[0],second:formula.args[1]};
}
/** Interpretation is supplied by the consumer's admitted Boolean interface. */
export function normaliseProofFormula(formula:Formula,model?:BooleanValueInterface,nativeConsumer?:NativeConsumer,used?:RuleReference[]):Formula {
 if(formula.tag==='predicate'&&model&&formula.origin===model.origin&&formula.revision===model.revision&&formula.scope===model.scope&&formula.args.length===1){const term=formula.args[0];if(term.type===model.type&&term.tag==='literal'&&typeof term.value==='boolean'){
  used?.push({origin:model.origin,revision:model.revision,checker:'pollyaxis.boolean-value/1'});
  return term.value?truth:{tag:'false'};
 }}
 if((formula.tag==='predicate'||formula.tag==='equal')&&nativeConsumer){
  const relation=equalityStatement(formula,nativeConsumer.environment),nativeEquality=relation&&nativeEqualityInterface(relation.equality.origin,nativeConsumer.environment)?.reference;
  const predicate=formula.tag==='predicate'?formula:relation&&nativeEquality&&sameEquality(nativeEquality,relation.equality)?{tag:'predicate' as const,origin:nativeEquality.origin,revision:nativeEquality.revision,scope:nativeEquality.scope,args:[relation.first,relation.second]}:undefined;
  const evaluated=predicate&&evaluateNativeProposition(predicate,nativeConsumer);
  if(evaluated?.status==='engine-failure')throw Error(evaluated.reason??'Native proposition interpretation failed');
  if(evaluated?.status==='refuted'&&evaluated.category==='invalidity')throw new SubstitutionError(evaluated.reason??'Malformed native proposition');
  if(evaluated?.status==='established'&&evaluated.value?.tag==='boolean'&&evaluated.obligations.every(o=>o.status==='established')){used?.push(...evaluated.usedInterfaces.map(reference=>({origin:reference.origin,revision:reference.revision,checker:'pollyaxis.native-meaning/1'})));return evaluated.value.value?truth:{tag:'false'};}
  if(relation&&formula.tag==='predicate'){used?.push({origin:relation.equality.origin,revision:relation.equality.revision,checker:'pollyaxis.native-meaning/1'});return relation;}
 }
 if(formula.tag==='not')return {...formula,arg:normaliseProofFormula(formula.arg,model,nativeConsumer,used)};
 if('left' in formula)return {...formula,left:normaliseProofFormula(formula.left,model,nativeConsumer,used),right:normaliseProofFormula(formula.right,model,nativeConsumer,used)};
 if(formula.tag==='forall'||formula.tag==='exists')return {...formula,body:normaliseProofFormula(formula.body,model,nativeConsumer,used)};
 return formula;
}
/** Type substitution maps are produced by the independent declaring-scope type checker. */
export function instantiateDerivedFormula(rule:DerivedRule,formula:Formula,bindings:ReadonlyMap<string,Term>,used?:RuleReference[]):Formula {
 const result=instantiateStatement(rule,formula,bindings);
 return normaliseProofFormula(result,rule.context?.booleanValues,rule.context?.nativeConsumer,used);
}
/** Structural instantiation only. Neither a grant of trust nor a derivation. */
export function instantiateStatement(rule:Pick<DerivedRule,'typeSubstitution'|'domainSubstitution'|'context'>,formula:Formula,bindings:ReadonlyMap<string,Term>):Formula {
 const types=rule.typeSubstitution??{},type=(key:string)=>Object.hasOwn(types,key)?types[key]:key;
 const term=(t:Term):Term=>t.tag==='application'?{...t,type:type(t.type),args:t.args.map(term)}:{...t,type:type(t.type)};
 const domain=(d:DomainReference):DomainReference=>({...d,elementType:type(d.elementType),...(d.term?{term:term(d.term)}:{})});
 const visit=(f:Formula):Formula=>{
  if(f.tag==='not')return {...f,arg:visit(f.arg)};
  if('left' in f)return {...f,left:visit(f.left),right:visit(f.right)};
  if(f.tag==='predicate')return {...f,args:f.args.map(term)};
  if(f.tag==='member')return {...f,domain:domain(f.domain),term:term(f.term)};
  if(f.tag==='equal')return {...f,equality:{...f.equality,type:type(f.equality.type)},first:term(f.first),second:term(f.second)};
  if(f.tag==='compare')return {...f,first:term(f.first),second:term(f.second)};
  if(f.tag==='forall'||f.tag==='exists')return {...f,binder:term(f.binder) as VariableTerm,domain:domain(f.domain),body:visit(f.body)};
  return f;
 };
 const originals=new Map<string,DomainReference>(),replacements=new Map<string,DomainReference>(),descriptions=new Map<string,DomainReference>();
 for(const entry of rule.domainSubstitution??[]){
  if(validateDomain(entry.source)||validateDomain(entry.target)||!entry.source.term||!entry.target.term)throw new SubstitutionError('Malformed instantiated domain interface');
  const substituted={...domain(entry.source),term:substituteTerm(term(entry.source.term),bindings)};
  if(!termEqual(substituted.term,entry.target.term)||substituted.elementType!==entry.target.elementType)throw new SubstitutionError('Instantiated domain changes its actual typed source term');
  if(termEqual(entry.source.term,substituted.term)&&entry.source.elementType===substituted.elementType&&!domainEqual(entry.source,entry.target))throw new SubstitutionError('A closed nominal domain cannot be replaced by a different domain');
  const previous=replacements.get(domainKey(substituted));
  if(previous&&!domainEqual(previous,entry.target))throw new SubstitutionError('Conflicting authority for one instantiated domain');
  originals.set(domainKey(entry.source),entry.target);
  replacements.set(domainKey(substituted),entry.target);
  descriptions.set(termFingerprint(describeDomain(substituted)),entry.target);
 }
 const mappedDomain=(before:DomainReference,after:DomainReference,bound:ReadonlySet<string>)=>{
  const original=originals.get(domainKey(before));
  if(original&&before.term&&[...termVariables(before.term)].some(k=>bound.has(k)&&bindings.has(k)))throw new SubstitutionError('A domain map cannot substitute a bound relation variable');
  const target=original??replacements.get(domainKey(after));
  return target?{...target,term:after.term}:after;
 };
 // Match a whole original authority, never marker-shaped terms inside its free payload.
 const mapDescription=(t:Term):Term=>{
  if(t.tag!=='application'||t.revision!=='2'||t.origin===JSON.stringify(['pollyaxis.kernel::scopedDescription','free-term']))return t;
  const target=descriptions.get(termFingerprint(t));
  return target?describeDomain(target):{...t,args:t.args.map(mapDescription)};
 };
 const remap=(before:Formula,after:Formula,bound:ReadonlySet<string>=new Set()):Formula=>{
  if(after.tag==='not'&&before.tag==='not')return {...after,arg:remap(before.arg,after.arg,bound)};
  if('left' in after&&'left' in before)return {...after,left:remap(before.left,after.left,bound),right:remap(before.right,after.right,bound)};
  if(after.tag==='member'&&before.tag==='member')return {...after,domain:mappedDomain(before.domain,after.domain,bound)};
  if((after.tag==='forall'||after.tag==='exists')&&(before.tag==='forall'||before.tag==='exists'))return {...after,domain:mappedDomain(before.domain,after.domain,bound),body:remap(before.body,after.body,new Set(bound).add(before.binder.origin))};
  if(after.tag==='predicate'&&after.revision==='2'&&after.args.length){
   if(after.origin==='pollyaxis.kernel::wellFounded'){
    for(const family of Object.values(rule.context?.wellFoundedRelations??{})){
     if(!formulaEqual(before,wellFoundedStatement(family)))continue;
     const full=relationFormula(family),mapped=remap(full,substituteFormula(visit(full),bindings));
     if(mapped.tag!=='forall'||mapped.body.tag!=='forall')throw new SubstitutionError('Malformed relation description');
     return wellFoundedStatement({...family,domain:mapped.domain,first:mapped.binder,second:mapped.body.binder,relation:mapped.body.body});
    }
    return {...after,args:after.args.map(mapDescription)};
   }
   if(after.origin==='pollyaxis.kernel::finiteDomainCoverage'&&after.args.length>=2){
    const target=descriptions.get(termFingerprint(after.args[0]));
    if(target)return {...after,scope:target.scope,args:[describeDomain(target),{...after.args[1],scope:target.scope},...after.args.slice(2)]};
   }
  }
  return after;
 };
 const actual=substituteFormula(visit(formula),bindings);
 const result=replacements.size?remap(formula,actual):actual;
 const invalid=validateFormula(result);if(invalid)throw new SubstitutionError(invalid);
 if(rule.context?.allowedScopes&&[...formulaScopes(result)].some(s=>!rule.context!.allowedScopes!.has(s)))throw new SubstitutionError('Unadmitted instantiated statement scope');
 return result;
}
const equalityKey=(r:EqualityReference)=>JSON.stringify([r.origin,r.revision,r.scope,r.type,r.kind]);
const sameEquality=(a:EqualityReference,b:EqualityReference)=>equalityKey(a)===equalityKey(b);
const member=(domain:DomainReference,term:Term):Formula=>({tag:'member',domain,term});
const instantiate=(q:Extract<Formula,{tag:'forall'|'exists'}>,witness:Term)=>substituteFormula(q.body,new Map([[q.binder.origin,witness]]));
/**
 * Typed structural descriptions for theorem premises. Only immutable nominal
 * metadata lives in a marker. Free source terms remain traversable, so neither
 * substitution nor eigenvariable checks can lose a dependency in an opaque key.
 */
type BindingPositions=ReadonlyMap<string,number>;
const description=(tag:string,metadata:unknown[],scope:string,type:string,args:Term[]):Term=>({
 tag:'application',origin:JSON.stringify(['pollyaxis.kernel::scopedDescription',tag,...metadata]),revision:'2',type,scope,args
});
function describeTerm(t:Term,bound:BindingPositions,scope:string):Term {
 if(t.tag==='variable'&&bound.has(t.origin))return description('bound-variable',[bound.get(t.origin)],scope,t.type,[]);
 if(t.tag==='application'&&[...termVariables(t)].some(o=>bound.has(o)))return description('application',[t.origin,t.revision,t.scope],scope,t.type,t.args.map(a=>describeTerm(a,bound,scope)));
 return description('free-term',[],scope,'pollyaxis.kernel::FreeTerm',[t]);
}
function describeDomain(d:DomainReference,bound:BindingPositions=new Map()):Term {
 return description('domain',[d.origin,d.revision],d.scope,d.elementType,d.term?[describeTerm(d.term,bound,d.scope)]:[]);
}
function describeFormula(f:Formula,scope:string,bound:BindingPositions=new Map()):Term {
 const term=(t:Term)=>describeTerm(t,bound,scope);
 const child=(p:Formula)=>describeFormula(p,scope,bound);
 const build=(args:Term[]=[],metadata:unknown[]=[],type='pollyaxis.kernel::Proposition')=>description(f.tag,metadata,scope,type,args);
 switch(f.tag){
  case 'true':case 'false':return build();
  case 'atom':return build([],[f.origin]);
  case 'not':return build([child(f.arg)]);
  case 'and':case 'or':case 'implies':return build([child(f.left),child(f.right)]);
  case 'predicate':return build(f.args.map(term),[f.origin,f.revision,f.scope]);
  case 'member':return build([describeDomain(f.domain,bound),term(f.term)]);
  case 'equal':return build([term(f.first),term(f.second)],[f.equality.origin,f.equality.revision,f.equality.scope,f.equality.kind],f.equality.type);
  case 'compare':return build([term(f.first),term(f.second)],[f.relation]);
  case 'forall':case 'exists':return build([describeDomain(f.domain,bound),describeFormula(f.body,scope,new Map(bound).set(f.binder.origin,bound.size))],[],f.binder.type);
 }
}
const relationFormula=(r:WellFoundedRelation):Formula=>({tag:'forall',binder:r.first,domain:r.domain,body:{tag:'forall',binder:r.second,domain:r.domain,body:r.relation}});
/** The description identifies the relation. It is not a claim that every pair is related. */
export const wellFoundedStatement=(r:WellFoundedRelation):Formula=>({
 tag:'predicate',origin:'pollyaxis.kernel::wellFounded',revision:'2',scope:r.scope,
 args:[description('relation',[r.origin,r.revision],r.scope,'pollyaxis.kernel::Relation',[describeFormula(relationFormula(r),r.scope)])]
});
/** Keep both the admitted law's identity and its substitutable mathematical content. */
export const coinductionStatement=(r:CoinductionInterface):Formula=>({
 tag:'and',left:{tag:'predicate',origin:'pollyaxis.kernel::coinductionLaw',revision:'1',scope:r.scope,
  args:[{tag:'application',origin:r.origin,revision:r.revision,scope:r.scope,type:'pollyaxis.kernel::CoinductionLaw',args:[]}]},
 right:{tag:'implies',left:r.postfixed,right:{tag:'forall',binder:r.variable,domain:r.domain,body:{tag:'implies',left:r.candidate,right:r.property}}}
});
export const domainCoverageStatement=(coverage:DomainCoverage):Formula=>({
 tag:'predicate',origin:'pollyaxis.kernel::finiteDomainCoverage',revision:'2',scope:coverage.domain.scope,
 args:[describeDomain(coverage.domain),{tag:'constant',origin:coverage.provenance,type:'pollyaxis.kernel::DomainCoverageAuthority',scope:coverage.domain.scope},...coverage.elements]
});
export function verifyProof(nodes:ProofNode[],target:string,expected:Formula,context:ProofContext):ProofResult {
 try{return verifyDerivation(nodes,target,expected,context,new Set());}
 catch(error){return error instanceof SubstitutionError?{status:'invalid',category:'invalidity',reason:error.message,usedAssumptions:[],usedTrust:[]}:{status:'unresolved',category:'engine-failure',reason:`Proof checker implementation failed: ${(error as Error).message}`,usedAssumptions:[],usedTrust:[]};}
}
function verifyDerivation(nodes:ProofNode[],target:string,expected:Formula,context:ProofContext,activeRules:Set<string>,consumerScope=context.scope):ProofResult {
 const failure=(status:'invalid'|'unresolved',reason:string,category:ProofResult['category']=status==='invalid'?'invalidity':'incomplete'):ProofResult=>({status,reason,category,usedAssumptions:[],usedTrust:[]});
 const invalid=(reason:string)=>failure('invalid',reason);
 const unresolved=(reason:string,category:ProofResult['category']='incomplete')=>failure('unresolved',reason,category);
 const normalise=(formula:Formula,used?:RuleReference[])=>normaliseProofFormula(formula,context.booleanValues,context.nativeConsumer,used);
 const scoped=(formula:Formula)=>!context.allowedScopes||[...formulaScopes(formula)].every(scope=>context.allowedScopes!.has(scope));
 const compare=(a:Formula,b:Formula,used?:RuleReference[])=>scoped(a)&&scoped(b)&&formulaEqual(normalise(a,used),normalise(b,used));
 const ruleKey=(r:RuleReference)=>JSON.stringify([r.origin,r.revision,r.checker]);
 if(!Array.isArray(nodes)||!context||typeof context.scope!=='string'||!context.scope||!context.assumptions||!context.trusted||!(context.allowedRoots instanceof Set))return invalid('Malformed proof or independent consumer context');
 if(nodes.length>(context.maxNodes??10000))return unresolved('Proof node budget exceeded');
 if(context.nativeConsumer&&context.nativeConsumer.scope!==context.scope)return invalid('Native proposition interpretation differs from the proof declaration scope');
 const malformed=validateFormula(expected);if(malformed)return malformed.includes('budget')?unresolved(malformed):invalid(`Target formation: ${malformed}`);
 if(!scoped(expected))return invalid('Unadmitted target scope');
 for(const [label,formula] of [...Object.entries(context.assumptions),...Object.entries(context.trusted)]){const error=validateFormula(formula);if(error?.includes('budget'))return unresolved(error);if(!label||error)return invalid(`Root formation ${label}: ${error??'empty label'}`);}
 type Support={assumptions:Set<string>;trust:Set<string>;rules:Map<string,RuleReference>;trustStatements:Map<string,Formula[]>;trustedSchemas:Map<string,TrustedSchema>};
 const statementUnion=(sources:Iterable<readonly [string,Formula[]]>[]):Map<string,Formula[]>=>{const result=new Map<string,Formula[]>();for(const source of sources)for(const [label,formulas] of source){const entries=new Map([...(result.get(label)??[]),...formulas].map(f=>[formulaKey(f),f]));result.set(label,[...entries.values()]);}return result;};
 const ids=new Map<string,ProofNode>(),checked=new Map<string,Support>(),active=new Set<string>(),errors=new Map<string,ProofResult>();
 const allowedFields=new Set(['id','rule','conclusion','premises','root','discharges','data','ruleReference','scope','provenance']);
 for(const n of nodes){
  if(!n||typeof n!=='object'||Object.keys(n).some(k=>!allowedFields.has(k))||typeof n.id!=='string'||!n.id||ids.has(n.id)||typeof n.rule!=='string'||!Array.isArray(n.premises)||!n.premises.every(x=>typeof x==='string')||n.root!==null&&typeof n.root!=='string')return invalid('Malformed, duplicate or empty proof node');
  if(n.discharges&&(!Array.isArray(n.discharges)||!n.discharges.every(x=>typeof x==='string')||new Set(n.discharges).size!==n.discharges.length))return invalid(`Malformed discharge list at ${n.id}`);
  if(n.scope!==undefined&&n.scope!==context.scope)return invalid(`Incompatible proof scope at ${n.id}`);
  if(n.provenance&&(!Array.isArray(n.provenance)||!n.provenance.every(x=>typeof x==='string'&&x.length>0)))return invalid(`Malformed rule provenance at ${n.id}`);
  const error=validateFormula(n.conclusion)??validateProofData(n.data);if(error)return error.includes('budget')?unresolved(error):invalid(`Formation at ${n.id}: ${error}`);
  const permittedData:Partial<Record<ProofRule,string[]>>={
   'forall-intro':['variable','membershipAssumption'],'forall-elim':['witness'],'exists-intro':['witness'],
   'exists-elim':['variable','bodyAssumption','membershipAssumption'],'eq-substitute':['binder','template'],
   'finite-domain':['coverage','witness'],'induction':['family','variable','binder','hypothesis','membershipAssumption'],
   'coinduction':['family','witness'],'derived':['rule','substitutions']};
  if(n.data&&Object.keys(n.data).some(k=>!(permittedData[n.rule]??[]).includes(k)))return invalid(`Unexpected data for ${n.rule} at ${n.id}`);
  if(!scoped(n.conclusion))return invalid(`Unadmitted statement scope at ${n.id}`);
  if(context.allowedScopes&&n.data){
   const terms=[n.data.variable,n.data.witness,n.data.binder,...(n.data.witnesses??[]),...Object.values(n.data.substitutions??{})].filter((t):t is Term=>!!t);
   const allowed=(t:Term):boolean=>context.allowedScopes!.has(t.scope)&&(t.tag!=='application'||t.args.every(allowed));
   if(terms.some(t=>!allowed(t))||n.data.template&&[...formulaScopes(n.data.template)].some(s=>!context.allowedScopes!.has(s)))return invalid(`Unadmitted typed rule-data scope at ${n.id}`);
  }
  ids.set(n.id,n);
 }
 const equality=(reference:EqualityReference):EqualityInterface|undefined=>{const e=context.equalities?.[reference.origin];return e&&sameEquality(e.reference,reference)?e:undefined;};
 const contains=(f:Formula|undefined,v:VariableTerm)=>f!==undefined&&freeVariables(f).has(v.origin);
 const fresh=(v:VariableTerm,excluded:Set<string>,support:Support,conclusion:Formula):boolean=>{
  if(context.variables&&Object.hasOwn(context.variables,v.origin)||contains(conclusion,v))return false;
  for(const label of support.assumptions)if(!excluded.has(label)&&contains(context.assumptions[label],v))return false;
  for(const label of support.trust)if((support.trustStatements.get(label)??[context.trusted[label]]).some(f=>contains(f,v)))return false;
  return true;
 };
 const visit=(id:string):ProofResult|null=>{
  if(checked.has(id))return null;if(errors.has(id))return errors.get(id)!;
  const n=ids.get(id);if(!n)return invalid(`Unknown premise ${id}`);
  if(active.has(id))return invalid(`Rootless or unsupported cyclic derivation at ${id}`);
  active.add(id);
  const finish=(result:ProofResult|null):ProofResult|null=>{active.delete(id);if(result)errors.set(id,result);return result;};
  const supports:Support[]=[];let unavailable:ProofResult|null=null;
  for(const p of n.premises){const err=visit(p);if(err){if(err.status==='invalid'||!unavailable)unavailable=err;}else supports.push(checked.get(p)!);}
  if(unavailable)return finish(unavailable);
  let assumptions=new Set(supports.flatMap(s=>[...s.assumptions]));
  let trust=new Set(supports.flatMap(s=>[...s.trust]));
  let rules=new Map(supports.flatMap(s=>[...s.rules]));
  let trustStatements=statementUnion(supports.map(s=>s.trustStatements));
  const interpretations:RuleReference[]=[];
  const same=(a:Formula,b:Formula)=>compare(a,b,interpretations);
  let trustedSchemas=new Map<string,TrustedSchema>();
  for(const schema of supports.flatMap(s=>[...s.trustedSchemas])){const previous=trustedSchemas.get(schema[0]);if(previous&&!same(trustedSchemaStatement(previous),trustedSchemaStatement(schema[1])))return finish(invalid('A trust label denotes conflicting schema authorities'));trustedSchemas.set(...schema);}
  const support:Support={assumptions,trust,rules,trustStatements,trustedSchemas};
  const premises=n.premises.map(p=>ids.get(p)!.conclusion),data=n.data??{},discharged=n.discharges??[];
  const law=(origin:string,revision:string,checker:string)=>interpretations.push({origin,revision,checker});
  const permitted=context.ruleOrigins?.[n.rule]??kernelRuleReference(n.rule);
  if(n.ruleReference&&(n.ruleReference.origin!==permitted.origin||n.ruleReference.revision!==permitted.revision||n.ruleReference.checker!==permitted.checker))return finish(invalid(`Rule origin, revision or checker mismatch at ${id}`));
  if([permitted.origin,permitted.revision,permitted.checker].some(field=>typeof field!=='string'||!field))return finish(invalid(`Malformed admitted rule identity at ${id}`));
  rules.set(ruleKey(permitted),permitted);
  if(discharged.length&&!['implies-intro','or-elim','not-intro','forall-intro','exists-elim','induction'].includes(n.rule))return finish(invalid(`Unexpected discharged assumptions at ${id}`));
  if(!['assumption','trusted'].includes(n.rule)&&n.root!==null)return finish(invalid(`Derived rule has a root label at ${id}`));
  let ok=false;
  try {switch(n.rule){
   case 'assumption':ok=!premises.length&&n.root!==null&&Object.hasOwn(context.assumptions,n.root)&&same(context.assumptions[n.root],n.conclusion);if(ok)assumptions.add(n.root!);break;
   case 'trusted':{
    ok=!premises.length&&n.root!==null&&context.allowedRoots.has(n.root)&&Object.hasOwn(context.trusted,n.root)&&same(context.trusted[n.root],n.conclusion);
    const schema=n.root&&context.trustedSchemas?.[n.root];
    if(ok&&schema){
     if(!schema.origin||!schema.revision||schema.scope!==context.scope||!(schema.consumerScopes instanceof Set)||schema.parameters.some(p=>validateTerm(p)||p.tag!=='variable')||new Set(schema.parameters.map(p=>p.origin)).size!==schema.parameters.length||schema.typeParameters.some(p=>typeof p!=='string'||!p)||validateFormula(schema.conclusion)||Object.values(schema.assumptions).some(f=>validateFormula(f)))return finish(invalid('Malformed independent trusted schema authority'));
     if(!schema.consumerScopes.has(consumerScope))return finish(unresolved('Trusted schema is outside its admitted consumer scope','unsupported'));
     ok=same(schema.conclusion,n.conclusion)&&Object.entries(schema.assumptions).every(([label,f])=>Object.hasOwn(context.assumptions,label)&&same(context.assumptions[label],f));
     if(ok){Object.keys(schema.assumptions).forEach(label=>assumptions.add(label));trustedSchemas.set(n.root!,schema);}
    }
    if(ok){trust.add(n.root!);trustStatements.set(n.root!,[context.trusted[n.root!]]);}break;
   }
   case 'truth':ok=!premises.length&&same(n.conclusion,truth);break;
   case 'and-intro':ok=premises.length===2&&same(n.conclusion,{tag:'and',left:premises[0],right:premises[1]});break;
   case 'and-left':case 'and-right':ok=premises.length===1&&premises[0].tag==='and'&&same(n.conclusion,n.rule==='and-left'?premises[0].left:premises[0].right);break;
   case 'implies-elim':ok=premises.length===2&&premises[0].tag==='implies'&&same(premises[0].left,premises[1])&&same(premises[0].right,n.conclusion);break;
   case 'implies-intro':case 'not-intro':{
    const label=discharged[0];ok=premises.length===1&&discharged.length===1&&Object.hasOwn(context.assumptions,label)&&
     (n.rule==='implies-intro'?same(n.conclusion,{tag:'implies',left:context.assumptions[label],right:premises[0]}):premises[0].tag==='false'&&same(n.conclusion,{tag:'not',arg:context.assumptions[label]}));
    if(ok)assumptions.delete(label);break;
   }
   case 'not-elim':ok=premises.length===2&&n.conclusion.tag==='false'&&((premises[0].tag==='not'&&same(premises[0].arg,premises[1]))||(premises[1].tag==='not'&&same(premises[1].arg,premises[0])));break;
   case 'or-left':case 'or-right':ok=premises.length===1&&n.conclusion.tag==='or'&&same(n.rule==='or-left'?n.conclusion.left:n.conclusion.right,premises[0]);break;
   case 'or-elim':{
    const [left,right]=discharged;ok=premises.length===3&&discharged.length===2&&left!==right&&premises[0].tag==='or'&&same(premises[1],n.conclusion)&&same(premises[2],n.conclusion)&&
     Object.hasOwn(context.assumptions,left)&&Object.hasOwn(context.assumptions,right)&&same(context.assumptions[left],premises[0].left)&&same(context.assumptions[right],premises[0].right)&&!supports[1].assumptions.has(right)&&!supports[2].assumptions.has(left);
    // The disjunction's support is outside both branch scopes and is never discharged here.
    if(ok)assumptions=new Set([...supports[0].assumptions,...[...supports[1].assumptions].filter(a=>a!==left),...[...supports[2].assumptions].filter(a=>a!==right)]);break;
   }
   case 'finite-boolean':{
    const result=entail(premises.map(p=>normalise(p,interpretations)),normalise(n.conclusion,interpretations),{completeTheory:true,maxAtoms:context.maxAtoms});
    if(result.status==='refuted')return finish({...failure('invalid','Boolean countermodel refutes the proposed inference','refutation'),countermodel:result.countermodel});
    if(result.status==='contradictory')return finish(invalid(result.reason??'Contradictory Boolean premises'));
    if(result.status==='unresolved')return finish(unresolved(result.reason??'Boolean proof search is incomplete'));
    ok=result.status==='established';break;
   }
   case 'forall-intro':{
    const q=n.conclusion,v=data.variable,label=data.membershipAssumption;
    if(q.tag!=='forall'||!v||premises.length!==1)break;
    const allowed=new Set(label?[label]:[]);
    ok=v.type===q.domain.elementType&&same(premises[0],instantiate(q,v))&&fresh(v,allowed,support,q)&&
      (!label||Object.hasOwn(context.assumptions,label)&&same(context.assumptions[label],member(q.domain,v)))&&discharged.every(x=>x===label);
    if(ok&&label)assumptions.delete(label);break;
   }
   case 'forall-elim':{
    const q=premises[0],v=data.witness;ok=premises.length===2&&q.tag==='forall'&&!!v&&v.type===q.domain.elementType&&same(premises[1],member(q.domain,v))&&same(n.conclusion,instantiate(q,v));break;
   }
   case 'exists-intro':{
    const q=n.conclusion,v=data.witness;ok=premises.length===2&&q.tag==='exists'&&!!v&&v.type===q.domain.elementType&&same(premises[0],member(q.domain,v))&&same(premises[1],instantiate(q,v));break;
   }
   case 'exists-elim':{
    const q=premises[0],v=data.variable,body=data.bodyAssumption,membership=data.membershipAssumption;
    if(premises.length!==2||q.tag!=='exists'||!v||!body||!membership||body===membership)break;
    const labels=new Set([body,membership]);
    ok=v.type===q.domain.elementType&&same(premises[1],n.conclusion)&&Object.hasOwn(context.assumptions,body)&&Object.hasOwn(context.assumptions,membership)&&
      same(context.assumptions[body],instantiate(q,v))&&same(context.assumptions[membership],member(q.domain,v))&&fresh(v,labels,support,n.conclusion)&&!contains(q,v)&&
      !supports[0].assumptions.has(body)&&!supports[0].assumptions.has(membership)&&discharged.every(x=>labels.has(x));
    if(ok)assumptions=new Set([...supports[0].assumptions,...[...supports[1].assumptions].filter(x=>!labels.has(x))]);break;
   }
   case 'eq-refl':case 'eq-symm':case 'eq-trans':case 'eq-congruence':{
    const q=equalityStatement(n.conclusion,context.nativeConsumer?.environment);if(!q)break;const iface=equality(q.equality);if(!iface)return finish(unresolved('Declared equality rule is unavailable','unsupported'));
    law(iface.reference.origin,iface.reference.revision,'pollyaxis.equality-laws/1');
    if(n.rule==='eq-refl'){ok=!premises.length&&termEqual(q.first,q.second);break;}
    if(n.rule==='eq-symm'){const p=premises[0]&&equalityStatement(premises[0],context.nativeConsumer?.environment);ok=premises.length===1&&!!p&&sameEquality(p.equality,q.equality)&&termEqual(q.first,p.second)&&termEqual(q.second,p.first);break;}
    if(n.rule==='eq-trans'){const [a,b]=premises.map(p=>equalityStatement(p,context.nativeConsumer?.environment));ok=premises.length===2&&!!a&&!!b&&sameEquality(a.equality,q.equality)&&sameEquality(b.equality,q.equality)&&termEqual(a.second,b.first)&&termEqual(q.first,a.first)&&termEqual(q.second,b.second);break;}
    if(q.first.tag!=='application'||q.second.tag!=='application'||q.first.origin!==q.second.origin||q.first.revision!==q.second.revision||q.first.scope!==q.second.scope)break;
    const declaration=iface.congruence[q.first.origin];if(!declaration||declaration.revision!==q.first.revision||(declaration.scope??iface.reference.scope)!==q.first.scope)return finish(unresolved('Operation has no admitted equality congruence','unsupported'));
    law(q.first.origin,declaration.revision,'pollyaxis.equality-congruence/1');
    ok=q.first.args.length===q.second.args.length&&premises.length===q.first.args.length&&declaration.parameterEqualities.length===premises.length&&premises.every((statement,i)=>{const p=equalityStatement(statement,context.nativeConsumer?.environment);return !!p&&sameEquality(p.equality,declaration.parameterEqualities[i])&&termEqual(p.first,q.first.tag==='application'?q.first.args[i]:q.first)&&termEqual(p.second,q.second.tag==='application'?q.second.args[i]:q.second);});break;
   }
   case 'eq-substitute':{
    const p=premises[0]&&equalityStatement(premises[0],context.nativeConsumer?.environment),v=data.binder,template=data.template;if(premises.length!==2||!p||!v||!template)break;
    const iface=equality(p.equality);if(!iface?.substitution)return finish(unresolved('Declared equality has no admitted substitution law','unsupported'));
    law(iface.reference.origin,iface.reference.revision,'pollyaxis.equality-laws/1');
    ok=v.type===p.equality.type&&same(premises[1],substituteFormula(template,new Map([[v.origin,p.first]])))&&same(n.conclusion,substituteFormula(template,new Map([[v.origin,p.second]])));
    if(ok&&!admitsFormulaSubstitution(template,v,p.equality,context,interpretations))return finish(unresolved('The declared equality has no substitution law for this predicate, domain or nominal identity context','unsupported'));break;
   }
   case 'rational':{
    const q=n.conclusion;if(q.tag!=='equal'&&q.tag!=='compare')break;
    if(q.tag==='equal'&&!equality(q.equality))return finish(unresolved('Arithmetic equality interface is unavailable','unsupported'));
    const theory=context.rationalTheories?.[q.first.type];if(!theory)return finish(unresolved('Exact rational theory is unavailable','unsupported'));
    if(theory.origin!==undefined&&(typeof theory.origin!=='string'||!theory.origin)||theory.revision!==undefined&&(typeof theory.revision!=='string'||!theory.revision))break;
    const result=decideRational(q,theory,premises);
    if(result.status==='unresolved')return finish(unresolved(result.reason??'Rational inference is unresolved'));
    if(result.status==='refuted')return finish(failure('invalid',result.reason??'Exact arithmetic refutes the claimed conclusion','refutation'));ok=result.status==='established';
    if(ok){law(theory.origin??'pollyaxis.kernel::exactRational',theory.revision??KERNEL_RULE_REVISION,'pollyaxis.exact-rational/1');if(q.tag==='equal')law(q.equality.origin,q.equality.revision,'pollyaxis.equality-laws/1');const operations=(term:Term)=>{if(term.tag==='application'){const operation=theory.operations[term.origin];if(operation)law(term.origin,operation.revision,'pollyaxis.rational-operation/1');term.args.forEach(operations);}};operations(q.first);operations(q.second);}break;
   }
   case 'finite-domain':{
    const q=n.conclusion,coverage=data.coverage&&context.domains?.[data.coverage];
    if(q.tag!=='forall'&&q.tag!=='exists')break;
    if(!coverage)return finish(unresolved('Complete finite domain coverage is unavailable','unsupported'));
    if(!domainEqual(q.domain,coverage.domain)||typeof coverage.provenance!=='string'||!coverage.provenance||validateDomain(coverage.domain)||(q.tag==='forall'&&data.witness))break;
    if(coverage.elements.some(t=>validateTerm(t)||t.type!==q.domain.elementType)||coverage.elements.some((t,i)=>coverage.elements.slice(0,i).some(u=>termEqual(t,u))))break;
    if(Object.entries(coverage.assumptions).some(([a,f])=>!Object.hasOwn(context.assumptions,a)||!same(context.assumptions[a],f))||Object.entries(coverage.trust).some(([a,f])=>!context.allowedRoots.has(a)||!Object.hasOwn(context.trusted,a)||!same(context.trusted[a],f)))break;
    if(!premises.length||!same(premises[0],domainCoverageStatement(coverage)))break;
    if(q.tag==='forall')ok=premises.length===coverage.elements.length+1&&coverage.elements.every((t,i)=>same(premises[i+1],instantiate(q,t)));
    else {const v=data.witness;ok=!!v&&coverage.elements.some(t=>termEqual(t,v))&&premises.length===2&&same(premises[1],instantiate(q,v));}
    if(ok){
     Object.keys(coverage.assumptions).forEach(x=>assumptions.add(x));
     for(const [label,statement] of Object.entries(coverage.trust)){
      const schema=context.trustedSchemas?.[label];
      if(schema){
       if(schema.scope!==context.scope||!schema.consumerScopes.has(consumerScope)||!same(schema.conclusion,statement)||Object.entries(schema.assumptions).some(([a,f])=>!Object.hasOwn(context.assumptions,a)||!same(context.assumptions[a],f)))return finish(unresolved('Domain coverage requires an unavailable scoped trust-schema premise','unsupported'));
       Object.keys(schema.assumptions).forEach(a=>assumptions.add(a));trustedSchemas.set(label,schema);
      }
      trust.add(label);trustStatements=statementUnion([trustStatements,[[label,[context.trusted[label]]]]]);
     }
     law(coverage.domain.origin,coverage.domain.revision,'pollyaxis.finite-domain-coverage/1');
    }break;
   }
   case 'induction':{
    const q=n.conclusion,v=data.variable,label=data.hypothesis,membership=data.membershipAssumption;
    const r=data.family&&context.wellFoundedRelations?.[data.family];
    if(!r)return finish(unresolved('Well founded relation interface is unavailable','unsupported'));
    const relation=relationFormula(r);
    if([r.origin,r.revision,r.scope].some(key=>typeof key!=='string'||!key)||q.tag!=='forall'||!v||!label||!membership||label===membership||premises.length!==2||!domainEqual(q.domain,r.domain)||validateFormula(relation)||!scoped(relation)||!same(premises[0],wellFoundedStatement(r)))break;
    const predecessor=data.binder;
    if(!predecessor||predecessor.origin===v.origin||predecessor.type!==q.domain.elementType||v.type!==q.domain.elementType||validateFormula(r.relation)||r.first.origin===r.second.origin)break;
    if(contains(relation,v)||contains(relation,predecessor)||contains(q,predecessor))break;
    const rel=substituteFormula(r.relation,new Map([[r.first.origin,predecessor],[r.second.origin,v]]));
    const ih:Formula={tag:'forall',binder:predecessor,domain:q.domain,body:{tag:'implies',left:rel,right:instantiate(q,predecessor)}};
    const labels=new Set([label,membership]);
    ok=Object.hasOwn(context.assumptions,label)&&Object.hasOwn(context.assumptions,membership)&&same(context.assumptions[label],ih)&&same(context.assumptions[membership],member(q.domain,v))&&same(premises[1],instantiate(q,v))&&fresh(v,labels,support,q)&&
      !supports[0].assumptions.has(label)&&!supports[0].assumptions.has(membership)&&discharged.every(x=>labels.has(x));
    if(ok){assumptions=new Set([...supports[0].assumptions,...[...supports[1].assumptions].filter(x=>!labels.has(x))]);law(r.origin,r.revision,'pollyaxis.well-founded-induction/1');}break;
   }
   case 'coinduction':{
    const iface=data.family&&context.coinduction?.[data.family],v=data.witness;
    if(!iface)return finish(unresolved('Coinductive observation rule is unavailable','unsupported'));
    if(!v||premises.length!==4||v.type!==iface.domain.elementType||validateFormula(coinductionStatement(iface)))break;
    ok=same(premises[0],coinductionStatement(iface))&&same(premises[1],iface.postfixed)&&same(premises[2],member(iface.domain,v))&&same(premises[3],substituteFormula(iface.candidate,new Map([[iface.variable.origin,v]])))&&same(n.conclusion,substituteFormula(iface.property,new Map([[iface.variable.origin,v]])));if(ok)law(iface.origin,iface.revision,'pollyaxis.coinduction/1');break;
   }
   case 'derived':{
    const rule=data.rule&&context.derivedRules?.[data.rule];if(!rule)return finish(unresolved('Derived proof rule is unavailable','unsupported'));
    if(activeRules.has(rule.origin))return finish(invalid('Circular derived rule authority'));
    const labels=Object.keys(rule.assumptions),bindings=new Map(Object.entries(data.substitutions??{}));
    if(!rule.origin||!rule.revision||!rule.scope||!Array.isArray(rule.parameters)||new Set(rule.parameters.map(v=>v.origin)).size!==rule.parameters.length||rule.parameters.some(v=>validateTerm(v)||v.tag!=='variable')||Object.entries(rule.typeSubstitution??{}).some(([a,b])=>!a||typeof b!=='string'||!b))return finish(invalid('Malformed derived proof schema'));
    if(rule.signatureFacts&&(!Array.isArray(rule.signatureFacts)||rule.signatureFacts.some(f=>validateFormula(f))))return finish(invalid('Malformed retained proof admission premise'));
    // A declared T must never authorise another descriptor such as TT.
    const mentionsGeneric=(type:string,origin:string)=>{
     const key='$'+origin;
     for(let i=type.indexOf(key);i>=0;i=type.indexOf(key,i+1)){
      if((i===0||'<,(>'.includes(type[i-1]))&&(i+key.length===type.length||'<,>) '.includes(type[i+key.length])))return true;
     }
     return false;
    };
    if(rule.genericParameters&&(!Array.isArray(rule.genericParameters)||rule.genericParameters.some(p=>typeof p!=='string'||!p)||new Set(rule.genericParameters).size!==rule.genericParameters.length)||Object.keys(rule.typeSubstitution??{}).some(type=>!rule.genericParameters?.some(origin=>mentionsGeneric(type,origin))))return finish(invalid('Type instantiation may only replace declared generic descriptors'));
    if(rule.context&&['scope','assumptions','trusted','allowedRoots','derivedRules'].some(k=>Object.hasOwn(rule.context!,k)))return finish(invalid('Derived rule context cannot supply roots or replace its premise interface'));
    if(premises.length!==labels.length||bindings.size!==rule.parameters.length||rule.parameters.some(v=>!bindings.has(v.origin)||bindings.get(v.origin)!.type!==(rule.typeSubstitution?.[v.type]??v.type)))break;
    const next=new Set(activeRules).add(rule.origin);
    const variables={...context.variables,...rule.context?.variables};for(const parameter of rule.parameters)delete variables[parameter.origin];
    for(const [label,schema] of Object.entries(rule.context?.trustedSchemas??{})){const previous=context.trustedSchemas?.[label];if(previous&&!same(trustedSchemaStatement(previous),trustedSchemaStatement(schema)))return finish(invalid('A derived proof cannot replace an independently admitted trust schema'));}
    const localContext={...context,...rule.context,scope:rule.scope,assumptions:rule.assumptions,variables,derivedRules:{...context.derivedRules,...rule.derivedRules}};
    const derivation=verifyDerivation(rule.nodes,rule.target,rule.conclusion,localContext,next,consumerScope);
    if(derivation.status!=='established')return finish(derivation);
    for(const label of derivation.usedTrust){
     const original=context.trusted[label],instance=instantiateStatement(rule,original,bindings);
     if(formulaEqual(original,instance))continue;
     const schema=localContext.trustedSchemas?.[label];
     if(!schema||!schema.consumerScopes.has(consumerScope)||!same(schema.conclusion,original)||rule.parameters.some(v=>freeVariables(original).has(v.origin)&&!schema.parameters.some(p=>termEqual(p,v)))||Object.keys(rule.typeSubstitution??{}).some(t=>!schema.typeParameters.includes(t)))return finish(unresolved('Instantiated derived trust premise requires independent consumer schema authority','unsupported'));
    }
    ok=labels.every((label,i)=>{
     const dependencies=derivation.usedAssumptions.includes(label)?interpretations:undefined;
     return compare(premises[i],instantiateDerivedFormula(rule,rule.assumptions[label],bindings,dependencies),dependencies);
    })&&same(n.conclusion,instantiateDerivedFormula(rule,rule.conclusion,bindings,interpretations));
    if(ok){
     const used=labels.flatMap((label,i)=>derivation.usedAssumptions.includes(label)?[supports[i]]:[]);
     assumptions=new Set(used.flatMap(s=>[...s.assumptions]));trust=new Set([...derivation.usedTrust,...used.flatMap(s=>[...s.trust])]);
     trustStatements=statementUnion([...used.map(s=>s.trustStatements),Object.entries(derivation.trustStatements??{}).map(([label,statements])=>[label,statements.map(f=>instantiateStatement(rule,f,bindings))] as const)]);
     trustedSchemas=new Map([...used.flatMap(s=>[...s.trustedSchemas]),...Object.entries(derivation.trustedSchemas??{})]);
     rules=new Map(used.flatMap(s=>[...s.rules]));rules.set(ruleKey(permitted),permitted);
     derivation.usedRules?.forEach(r=>rules.set(ruleKey(r),r));const origin={origin:rule.origin,revision:rule.revision,checker:'pollyaxis.checked-derivation/1'};rules.set(ruleKey(origin),origin);
    }break;
   }
   default:return finish(unresolved(`Unsupported proof rule ${String(n.rule)}`,'unsupported'));
  }}catch(error){if(error instanceof SubstitutionError)return finish(invalid(`Invalid ${n.rule} substitution or data at ${id}: ${error.message}`));throw error;}
  if(!ok)return finish(invalid(`Invalid ${n.rule} inference at ${id}`));
  normalise(n.conclusion,interpretations);interpretations.forEach(reference=>rules.set(ruleKey(reference),reference));
  checked.set(id,{assumptions,trust,rules,trustStatements,trustedSchemas});return finish(null);
 };
 // Formation and rule validity are checked for every record, including unused records.
 let incomplete:ProofResult|null=null;
 for(const id of ids.keys()){const error=visit(id);if(error?.status==='invalid')return error;if(error&&!incomplete)incomplete=error;}
 if(incomplete)return incomplete;
 const finalInterpretations:RuleReference[]=[];
 const goal=ids.get(target);if(!goal||!compare(goal.conclusion,expected,finalInterpretations))return invalid('Conclusion target mismatch');
 const support=checked.get(target)!;
 const basis=[...[...support.trust].flatMap(name=>support.trustStatements.get(name)??[context.trusted[name]]),...[...support.assumptions].map(name=>context.assumptions[name])].map(f=>{
  if(!scoped(f))throw new SubstitutionError('Unadmitted support scope');
  return normalise(f,finalInterpretations);
 });
 for(const reference of finalInterpretations)support.rules.set(ruleKey(reference),reference);
 const elementary:Formula[]=[];const conjuncts=(f:Formula)=>{if(f.tag==='and'){conjuncts(f.left);conjuncts(f.right);}else elementary.push(f);};basis.forEach(conjuncts);
 const contradiction='Contradictory applicable roots or undischarged assumptions';
 if(elementary.some(f=>f.tag==='false'||f.tag==='not'&&elementary.some(g=>formulaEqual(f.arg,g))))return invalid(contradiction);
 // Distinct, consistent literals have an explicit model regardless of their count.
 // An inconclusive search on a more complex basis cannot establish consistency.
 const atomic=(f:Formula)=>f.tag!=='true'&&f.tag!=='false'&&f.tag!=='not'&&!('left' in f);
 if(!elementary.every(f=>f.tag==='true'||atomic(f)||(f.tag==='not'&&atomic(f.arg)))){
  const consistency=entail(basis,truth,{maxAtoms:20});
  if(consistency.status==='contradictory')return invalid(contradiction);
  if(consistency.status!=='established')return unresolved(consistency.reason??'Root consistency is unestablished');
 }
 return {status:'established',conclusion:expected,usedAssumptions:[...support.assumptions].sort(),usedTrust:[...support.trust].sort(),usedRules:[...support.rules.values()].sort((a,b)=>a.origin.localeCompare(b.origin)),trustStatements:Object.fromEntries([...support.trustStatements].sort(([a],[b])=>a.localeCompare(b)).map(([label,statements])=>[label,[...statements].sort((a,b)=>formulaKey(a).localeCompare(formulaKey(b)))])),trustedSchemas:Object.fromEntries([...support.trustedSchemas].sort(([a],[b])=>a.localeCompare(b))),scope:context.scope};
}

function validateProofData(data:ProofData|undefined):string|null {
 if(data===undefined)return null;
 if(!data||typeof data!=='object'||Array.isArray(data))return 'Malformed typed rule data';
 const fields=['variable','witness','membershipAssumption','bodyAssumption','binder','template','equality','coverage','witnesses','family','hypothesis','rule','substitutions'];
 if(Object.keys(data).some(k=>!fields.includes(k)))return 'Unknown typed rule data field';
 for(const key of ['variable','witness','binder'] as const){const t=data[key];if(t!==undefined){const err=validateTerm(t);if(err)return err;if(key!=='witness'&&t.tag!=='variable')return 'Rule binder is not a variable';}}
 for(const key of ['membershipAssumption','bodyAssumption','coverage','family','hypothesis','rule'] as const)if(data[key]!==undefined&&(typeof data[key]!=='string'||!data[key]))return 'Empty typed rule reference';
 if(data.template){const err=validateFormula(data.template);if(err)return err;}
 if(data.equality){const err=validateEquality(data.equality);if(err)return err;}
 if(data.witnesses){if(!Array.isArray(data.witnesses))return 'Malformed witness array';for(const t of data.witnesses){const err=validateTerm(t);if(err)return err;}}
 if(data.substitutions){if(typeof data.substitutions!=='object'||Array.isArray(data.substitutions))return 'Malformed typed substitution';for(const [origin,t] of Object.entries(data.substitutions)){if(!origin)return 'Empty substitution origin';const err=validateTerm(t);if(err)return err;}}
 return null;
}

/** Equality laws apply to the exact predicate and term positions declared by that equality.
 * Equality of current values never substitutes into nominal identity by implication alone.
 */
function admitsFormulaSubstitution(formula:Formula,variable:VariableTerm,source:EqualityReference,context:ProofContext,used:RuleReference[]=[]):boolean {
 const interfaceFor=(e:EqualityReference)=>{const i=context.equalities?.[e.origin];return i&&sameEquality(i.reference,e)?i:undefined;};
 const term=(t:Term,expected:EqualityReference):boolean=>{
  if(!termVariables(t).has(variable.origin))return true;
  if(t.tag==='variable')return t.origin===variable.origin&&sameEquality(source,expected);
  if(t.tag!=='application')return false;
  const law=interfaceFor(expected)?.congruence[t.origin];
  if(law){used.push({origin:expected.origin,revision:expected.revision,checker:'pollyaxis.equality-laws/1'},{origin:t.origin,revision:law.revision,checker:'pollyaxis.equality-congruence/1'});}
  return !!law&&law.revision===t.revision&&(law.scope??expected.scope)===t.scope&&law.parameterEqualities.length===t.args.length&&t.args.every((a,i)=>term(a,law.parameterEqualities[i]));
 };
 const visit=(f:Formula):boolean=>{
  if(!freeVariables(f).has(variable.origin))return true;
  if(f.tag==='not')return visit(f.arg);
  if('left' in f)return visit(f.left)&&visit(f.right);
  if(f.tag==='predicate'){
   const law=interfaceFor(source)?.substitutionPredicates?.[f.origin];
   if(law)used.push({origin:f.origin,revision:law.revision,checker:'pollyaxis.predicate-substitution/1'});
   return !!law&&law.revision===f.revision&&law.scope===f.scope&&law.parameterEqualities.length===f.args.length&&f.args.every((a,i)=>term(a,law.parameterEqualities[i]));
  }
  if(f.tag==='equal'){if(interfaceFor(f.equality))used.push({origin:f.equality.origin,revision:f.equality.revision,checker:'pollyaxis.equality-laws/1'});return !!interfaceFor(f.equality)&&term(f.first,f.equality)&&term(f.second,f.equality);}
  if(f.tag==='compare'){
   const equality=context.rationalTheories?.[f.first.type]?.equality;return !!equality&&term(f.first,equality)&&term(f.second,equality);
  }
  if(f.tag==='member'){const admitted=(!f.domain.term||!termVariables(f.domain.term).has(variable.origin))&&!!interfaceFor(source)?.membershipDomains?.some(d=>domainEqual(d,f.domain))&&term(f.term,source);if(admitted)used.push({origin:f.domain.origin,revision:f.domain.revision,checker:'pollyaxis.domain-substitution/1'});return admitted;}
  if(f.tag==='forall'||f.tag==='exists')return (!f.domain.term||!termVariables(f.domain.term).has(variable.origin))&&visit(f.body);
  return false;
 };
 return visit(formula);
}

/** Appendix F.8: least grounded closure; cyclic rules without admitted roots establish nothing. */
export function groundedClosure(roots:ReadonlySet<string>,rules:ReadonlyArray<{conclusion:string;premises:readonly string[]}>):Set<string>{
 const result=new Set(roots);let changed=true;
 while(changed){changed=false;for(const r of rules){if(!result.has(r.conclusion)&&r.premises.every(p=>result.has(p))){result.add(r.conclusion);changed=true;}}}
 return result;
}
