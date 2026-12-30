import {groundedClosure,verifyProof,trustedSchemaStatement,type ProofNode,type ProofContext,type ProofResult,type RuleReference} from './proof-kernel.ts';
import {formulaEqual,formulaKey,formulaScopes,domainKey,validateFormula,validateDomain,entail,truth,type Formula,type Decision,type DomainReference,type Term} from './propositions.ts';

/** Finite domain coverage is a supplied proof premise, not inferred from a sample. */
export type FiniteDomain<T=unknown>={origin:string;revision:string;scope:string;complete:boolean;values:readonly T[];equality:(a:T,b:T)=>boolean};
export type QuantifierDecision={status:'established'|'refuted'|'unresolved';method:'complete-finite-domain';domain:{origin:string;revision:string;scope:string;size:number;complete:boolean};counterexample?:unknown;reason?:string;failure?:'implementation'};
export function decideFiniteQuantifier<T>(quantifier:'forall'|'exists',domain:FiniteDomain<T>,expected:{origin:string;revision:string;scope:string},predicate:(item:T)=>Decision):QuantifierDecision{
 const basis={origin:domain.origin,revision:domain.revision,scope:domain.scope,size:domain.values.length,complete:domain.complete};
 const unresolved=(reason:string):QuantifierDecision=>({status:'unresolved',method:'complete-finite-domain',domain:basis,reason});
 if(expected.origin!==domain.origin||expected.revision!==domain.revision||expected.scope!==domain.scope)return unresolved('Domain identity is not established for this exact query');
 let results:{value:T;decision:Decision}[];
 try {
  for(let i=0;i<domain.values.length;i++)for(let j=0;j<i;j++)if(domain.equality(domain.values[i],domain.values[j]))return unresolved('Enumerated domain contains duplicate elements under its declared equality');
  results=domain.values.map(v=>({value:v,decision:predicate(v)}));
 }catch(error){return {...unresolved(`Domain checking implementation failed: ${(error as Error).message}`),failure:'implementation'};}
 if(results.some(x=>x.decision.status==='contradictory'))return unresolved('Contradictory applicable instance evidence');
 if(quantifier==='forall'){
  const failed=results.find(x=>x.decision.status==='refuted');if(failed)return {status:'refuted',method:'complete-finite-domain',domain:basis,counterexample:failed.value};
  return domain.complete&&results.every(x=>x.decision.status==='established')?{status:'established',method:'complete-finite-domain',domain:basis}:unresolved(domain.complete?'At least one required instance has unresolved evidence':'Complete domain coverage is not established');
 }
 const found=results.find(x=>x.decision.status==='established');if(found)return {status:'established',method:'complete-finite-domain',domain:basis,counterexample:found.value};
 return domain.complete&&results.every(x=>x.decision.status==='refuted')?{status:'refuted',method:'complete-finite-domain',domain:basis}:unresolved(domain.complete?'An unresolved instance prevents a closed-world nonexistence claim':'Complete domain coverage is not established');
}
export const ruleReferenceKey=(rule:RuleReference):string=>JSON.stringify([rule.origin,rule.revision,rule.checker]);
export const definitionReferenceKey=(origin:string,revision:string):string=>JSON.stringify([origin,revision]);
export type EvidenceDependencies={domains?:DomainReference[];identities?:string[];scopes?:string[];statements?:Formula[];signatureFacts?:Formula[];definitions?:Record<string,string>;ruleRevision?:string;ruleReferences?:RuleReference[];trust?:string[];trustStatements?:Record<string,Formula>};
export type ScopedFact=EvidenceDependencies&{id:string;formula:Formula;scope:string;rule:string;assumptions:string[];provenance:string;applicable:boolean};
export type ScopedInference=EvidenceDependencies&{id:string;conclusion:string;premises:string[];rule:string;scope:string;applicable:boolean;formula?:Formula;assumptions?:string[];provenance?:string};
export type EvidenceWitness={root?:string;provenance?:string;rule?:string;instance?:string;premises:string[];assumptions?:string[];dependencies?:EvidenceDependencies};
export type EvidenceSnapshot={scope:string;established:string[];witnesses:Record<string,EvidenceWitness>;contradictions:string[];unresolved:string[];
 statements?:Record<string,Formula>;supports?:Record<string,EvidenceWitness[]>;assumptions?:Record<string,Formula>;configuration?:string;invalid?:string[]};
export type EvidenceContext={assumptions?:Record<string,Formula>;statements?:Record<string,Formula>;configuration?:string};
/** Implements 9.3.2's least grounded closure for one compatible assumption context. */
export function evaluateEvidence(scope:string,universe:ReadonlySet<string>,roots:ScopedFact[],rules:ScopedInference[],context:EvidenceContext={}):EvidenceSnapshot {
 const invalid:string[]=[],statements:Record<string,Formula>=Object.assign(Object.create(null),context.statements);
 const permitted=(assumptions:readonly string[])=>assumptions.every(a=>Object.hasOwn(context.assumptions??{},a));
 const validRoots=roots.filter(x=>x.applicable&&x.scope===scope&&universe.has(x.id)&&permitted(x.assumptions)).sort((a,b)=>(a.id+'\0'+a.provenance+'\0'+a.rule).localeCompare(b.id+'\0'+b.provenance+'\0'+b.rule));
 const validRules=rules.filter(x=>x.applicable&&x.scope===scope&&universe.has(x.conclusion)&&x.premises.every(p=>universe.has(p))&&permitted(x.assumptions??[])).sort((a,b)=>a.id.localeCompare(b.id));
 const addStatement=(id:string,f:Formula)=>{const error=validateFormula(f);if(error)invalid.push(`${id}: ${error}`);else if(Object.hasOwn(statements,id)&&!formulaEqual(statements[id],f))invalid.push(`${id}: conflicting statement identities`);else statements[id]=f;};
 for(const item of [...validRoots,...validRules]){
  if(!item.rule||!item.id||(!('premises' in item)||item.provenance!==undefined)&&(!item.provenance||typeof item.provenance!=='string')||item.domains?.some(d=>validateDomain(d))||item.identities?.some(i=>typeof i!=='string'||!i)||item.scopes?.some(i=>typeof i!=='string'||!i)||item.statements?.some(f=>validateFormula(f))||item.signatureFacts?.some(f=>validateFormula(f))||item.trust?.some(i=>typeof i!=='string'||!i)||Object.values(item.trustStatements??{}).some(f=>validateFormula(f))||item.ruleReferences?.some(r=>!r||!['origin','revision','checker'].every(k=>typeof r[k as keyof RuleReference]==='string'&&r[k as keyof RuleReference].length>0)||Object.keys(r).length!==3)||Object.entries(item.definitions??{}).some(([origin,revision])=>!origin||typeof revision!=='string'||!revision))invalid.push('Malformed evidence rule, domain, definition, identity or trust dependency');
 }
 for(const [id,f] of Object.entries(statements))addStatement(id,f);
 for(const [id,f] of Object.entries(context.assumptions??{})){const error=validateFormula(f);if(error)invalid.push(`Assumption ${id}: ${error}`);}
 validRoots.forEach(x=>addStatement(x.id,x.formula));validRules.forEach(x=>{if(x.formula)addStatement(x.conclusion,x.formula);});
 const duplicateInstances=new Set<string>();for(const r of validRules){if(duplicateInstances.has(r.id))invalid.push(`Duplicate inference identity ${r.id}`);duplicateInstances.add(r.id);}
 if(invalid.length)return structuredClone({scope,established:[],witnesses:{},supports:{},statements:Object.fromEntries(Object.entries(statements).filter(([,f])=>!validateFormula(f))),assumptions:Object.fromEntries(Object.entries(context.assumptions??{}).filter(([,f])=>!validateFormula(f))),...(context.configuration?{configuration:context.configuration}:{}),invalid:[...new Set(invalid)].sort(),contradictions:[],unresolved:[...universe].sort()});
 const rootIds=new Set(validRoots.map(x=>x.id));
 const proved=groundedClosure(rootIds,validRules);
 const witnesses:EvidenceSnapshot['witnesses']=Object.create(null),supports:Record<string,EvidenceWitness[]>=Object.create(null);
 const dependencies=(x:EvidenceDependencies):EvidenceDependencies=>({...(x.domains?{domains:x.domains}:{}),...(x.identities?{identities:x.identities}:{}),...(x.scopes?{scopes:[...new Set(x.scopes)].sort()}:{}),...(x.statements?{statements:[...new Map(x.statements.map(f=>[formulaKey(f),f])).values()].sort((a,b)=>formulaKey(a).localeCompare(formulaKey(b)))}:{}),...(x.signatureFacts?{signatureFacts:[...new Map(x.signatureFacts.map(f=>[formulaKey(f),f])).values()].sort((a,b)=>formulaKey(a).localeCompare(formulaKey(b)))}:{}),...(x.definitions?{definitions:x.definitions}:{}),...(x.ruleRevision?{ruleRevision:x.ruleRevision}:{}),...(x.ruleReferences?{ruleReferences:[...new Map(x.ruleReferences.map(r=>[ruleReferenceKey(r),r])).values()].sort((a,b)=>ruleReferenceKey(a).localeCompare(ruleReferenceKey(b)))}:{}),...(x.trust?{trust:[...x.trust].sort()}:{}),...(x.trustStatements?{trustStatements:x.trustStatements}:{})});
 for(const x of validRoots){const witness:EvidenceWitness={root:x.provenance,rule:x.rule,premises:[],assumptions:[...x.assumptions].sort(),dependencies:dependencies(x)};(supports[x.id]??=[]).push(witness);witnesses[x.id]??=witness;}
 const inference=(r:ScopedInference):EvidenceWitness=>({
  rule:r.rule,instance:r.id,...(r.provenance!==undefined?{provenance:r.provenance}:{}),
  premises:[...new Set(r.premises)].sort(),assumptions:[...(r.assumptions??[])].sort(),dependencies:dependencies(r)
 });
 let changed=true;while(changed){changed=false;for(const r of validRules)if(proved.has(r.conclusion)&&!Object.hasOwn(witnesses,r.conclusion)&&r.premises.every(p=>Object.hasOwn(witnesses,p))){witnesses[r.conclusion]=inference(r);changed=true;}}
 for(const r of validRules)if(proved.has(r.conclusion)&&r.premises.every(p=>proved.has(p)))(supports[r.conclusion]??=[]).push(inference(r));
 // Contradictory roots are reported as an incompatible context, not explosion.
 const contradictions=new Set<string>();const known=[...proved].filter(id=>statements[id]);
 for(let i=0;i<known.length;i++)for(let j=i+1;j<known.length;j++){
  const a=statements[known[i]],b=statements[known[j]];if((a.tag==='not'&&formulaEqual(a.arg,b))||(b.tag==='not'&&formulaEqual(b.arg,a)))contradictions.add([known[i],known[j]].sort().join('<->'));
 }
 const conditional=new Set([...validRoots.flatMap(r=>r.assumptions),...validRules.filter(r=>r.premises.every(p=>proved.has(p))).flatMap(r=>r.assumptions??[])]);
 if(!contradictions.size&&entail([...known.map(id=>statements[id]),...[...conditional].map(a=>context.assumptions![a])],truth,{maxAtoms:20}).status==='contradictory')contradictions.add('Incompatible applicable statement context');
 if(contradictions.size||invalid.length)proved.clear();
 return structuredClone({scope,established:[...proved].sort(),witnesses,supports,statements,assumptions:{...context.assumptions},...(context.configuration?{configuration:context.configuration}:{}),invalid:[...new Set(invalid)].sort(),contradictions:[...contradictions].sort(),unresolved:[...universe].filter(x=>!proved.has(x)).sort()});
}
export type EvidenceTransfer={sourceScope:string;targetScope:string;original:string;target:string;premiseMap:Record<string,string>;ruleProvenance:string[];admitted:boolean;claim:string;
 change?:{before:string;description:string;after:string};scopeMap?:Record<string,string>;ruleMap?:Record<string,string>;identityMap?:Record<string,string>;domainMap?:Record<string,DomainReference>;definitionMap?:Record<string,{origin:string;revision:string}>};
export type CollectiveEvidenceChange={before:string;description:string;after:string;scope:string;relation:Formula};
export type TransferVerification={change:CollectiveEvidenceChange;context:ProofContext;changeProof:{nodes:ProofNode[];target:string};proof:{nodes:ProofNode[];target:string}};
export type TransferResult={status:'established'|'unresolved'|'invalid';reason?:string;conclusion?:Formula;usedAssumptions:string[];usedTrust:string[];sourceProvenance?:string[];proof?:ProofResult;change?:CollectiveEvidenceChange};
const ordered=(x:unknown):unknown=>Array.isArray(x)?x.map(ordered):x&&typeof x==='object'?Object.fromEntries(Object.entries(x as Record<string,unknown>).sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>[k,ordered(v)])):x;
const fingerprint=(x:unknown):string=>JSON.stringify(ordered(x));
const conjunction=(xs:Formula[]):Formula=>xs.reduce<Formula>((a,b)=>a.tag==='true'?b:{tag:'and',left:a,right:b},truth);
/** Exact whole-change assertion checked by the consuming configuration interface. */
export function completeChangeStatement(change:CollectiveEvidenceChange):Formula {
 return {tag:'predicate',origin:'pollyaxis.kernel::completeEvidenceChange',revision:'1',scope:change.scope,args:[change.before,change.description,change.after,formulaKey(change.relation)].map(origin=>({tag:'constant',origin,type:'pollyaxis.kernel::ConfigurationReference',scope:change.scope}))};
}
function supportOf(snapshot:EvidenceSnapshot,id:string):{leaves:Set<string>;rules:Set<string>;ruleReferences:Map<string,RuleReference>;definitions:Map<string,{origin:string;revision:string}>;identities:Set<string>;scopes:Set<string>;domains:Map<string,DomainReference>;assumptions:Set<string>;trust:Set<string>;provenance:Set<string>;nodes:Record<string,EvidenceWitness>;statements:Record<string,string>}|undefined {
 const leaves=new Set<string>(),rules=new Set<string>(),ruleReferences=new Map<string,RuleReference>(),definitions=new Map<string,{origin:string;revision:string}>(),identities=new Set<string>(),scopes=new Set<string>([snapshot.scope]),domains=new Map<string,DomainReference>(),assumptions=new Set<string>(),trust=new Set<string>(),provenance=new Set<string>(),nodes:Record<string,EvidenceWitness>=Object.create(null),statements:Record<string,string>=Object.create(null),active=new Set<string>();
 const visit=(name:string):boolean=>{
  if(Object.hasOwn(nodes,name))return true;if(active.has(name))return false;const w=Object.hasOwn(snapshot.witnesses,name)?snapshot.witnesses[name]:undefined;if(!w||!Object.hasOwn(snapshot.statements??{},name)||!snapshot.statements?.[name]||!snapshot.established.includes(name)||
   (!w.root&&!w.instance)||!w.rule||w.assumptions?.some(a=>!Object.hasOwn(snapshot.assumptions??{},a)))return false;active.add(name);
  for(const p of w.premises)if(!visit(p))return false;
  if(w.provenance)provenance.add(w.provenance);
  if(w.root){leaves.add(name);provenance.add(w.root);}if(w.rule)rules.add(w.rule+(w.dependencies?.ruleRevision?`@${w.dependencies.ruleRevision}`:''));w.dependencies?.trust?.forEach(x=>trust.add(x));
  w.dependencies?.ruleReferences?.forEach(r=>{const key=ruleReferenceKey(r);rules.add(key);ruleReferences.set(key,r);});Object.entries(w.dependencies?.definitions??{}).forEach(([origin,revision])=>definitions.set(definitionReferenceKey(origin,revision),{origin,revision}));
  w.assumptions?.forEach(a=>assumptions.add(a));w.dependencies?.identities?.forEach(a=>identities.add(a));w.dependencies?.scopes?.forEach(a=>scopes.add(a));w.dependencies?.domains?.forEach(d=>domains.set(domainKey(d),d));
  // F.8 requires every actual reference even if a compact witness has no
  // independent index for a dependency present in its typed proposition.
  const define=(origin:string,revision:string)=>definitions.set(definitionReferenceKey(origin,revision),{origin,revision});
  const term=(t:Term)=>{
   scopes.add(t.scope);
   if(t.tag==='constant')identities.add(t.origin);
   if(t.tag==='application'){define(t.origin,t.revision);t.args.forEach(term);}
  };
  const domain=(d:DomainReference)=>{domains.set(domainKey(d),d);scopes.add(d.scope);if(d.term)term(d.term);};
  const inspect=(f:Formula):void=>{
   if(f.tag==='not')inspect(f.arg);
   else if('left' in f){inspect(f.left);inspect(f.right);}
   else if(f.tag==='predicate'){define(f.origin,f.revision);f.args.forEach(term);}
   else if(f.tag==='member'){domain(f.domain);term(f.term);}
   else if(f.tag==='forall'||f.tag==='exists'){domain(f.domain);inspect(f.body);}
   else if(f.tag==='equal'||f.tag==='compare'){
    if(f.tag==='equal'){define(f.equality.origin,f.equality.revision);if(f.equality.kind==='nominal')identities.add(f.equality.origin);}
    term(f.first);term(f.second);
   }
  };
  const scoped=(f:Formula)=>{formulaScopes(f,scopes);inspect(f);};
  scoped(snapshot.statements[name]);w.dependencies?.statements?.forEach(scoped);w.dependencies?.signatureFacts?.forEach(scoped);
  Object.values(w.dependencies?.trustStatements??{}).forEach(scoped);
  w.assumptions?.forEach(a=>scoped(snapshot.assumptions![a]));w.dependencies?.domains?.forEach(domain);
  statements[name]=formulaKey(snapshot.statements[name]);
  nodes[name]=w;active.delete(name);return true;
 };
 return visit(id)?{leaves,rules,ruleReferences,definitions,identities,scopes,domains,assumptions,trust,provenance,nodes,statements}:undefined;
}
function statementAt(snapshot:EvidenceSnapshot,id:string):Formula|undefined {
 if(!id||typeof id!=='string')return;
 const assumption=id.startsWith('assumption:'),key=assumption?id.slice(11):id;
 const records=assumption?snapshot.assumptions:snapshot.statements;
 return records&&Object.hasOwn(records,key)?records[key]:undefined;
}

function trustStatus(w:EvidenceWitness,context:ProofContext):TransferResult['status'] {
 for(const label of w.dependencies?.trust??[]){
  if(!context.allowedRoots.has(label)||!Object.hasOwn(context.trusted,label))return 'invalid';
  const schema=Object.hasOwn(context.trustedSchemas??{},label)?context.trustedSchemas![label]:undefined;
  if(schema&&(!schema.consumerScopes.has(context.scope)||!formulaEqual(schema.conclusion,context.trusted[label])))return 'invalid';
  const recorded=w.dependencies?.trustStatements;
  if(!recorded||!Object.hasOwn(recorded,label))return 'unresolved';
  if(!formulaEqual(recorded[label],schema?trustedSchemaStatement(schema):context.trusted[label]))return 'invalid';
 }
 return 'established';
}

// Identity reuse requires a *common derivation*, not merely two closures
// containing the same proposition. Compute the closure of the common edges
// again from scratch so that two separately grounded cycles cannot survive
// withdrawal of both of their distinct sources of support.
function sharedSupport(source:EvidenceSnapshot,target:EvidenceSnapshot,id:string,context?:ProofContext){
 const admitted=new Set(target.established),witnesses:EvidenceSnapshot['witnesses']=Object.create(null);
 const candidates=(snapshot:EvidenceSnapshot,name:string)=>{
  const primary=Object.hasOwn(snapshot.witnesses,name)?snapshot.witnesses[name]:undefined;
  if(!primary)return [];
  const all=Object.hasOwn(snapshot.supports??{},name)?snapshot.supports![name]:[primary];
  return all.some(w=>fingerprint(w)===fingerprint(primary))?all:[];
 };
 const edges=new Map<string,EvidenceWitness[]>();
 for(const name of source.established){
  if(!admitted.has(name)||!Object.hasOwn(source.statements??{},name)||!Object.hasOwn(target.statements??{},name)||
     !formulaEqual(source.statements![name],target.statements![name]))continue;
  const possible=new Set(candidates(target,name).map(fingerprint));
  const common=candidates(source,name).filter(w=>{
   if(!possible.has(fingerprint(w)))return false;
   if(!context)return true;
   if(trustStatus(w,context)!=='established')return false;
   if(!context.allowedScopes)return true;
   // Check the local edge here. Each predecessor has this same independent
   // test before it may enter the closure. No truncated edge is added to it.
   const local=supportOf({...source,witnesses:{[name]:{...w,premises:[]}}},name);
   return !!local&&[...local.scopes].every(scope=>context.allowedScopes!.has(scope));
  });
  edges.set(name,common);
 }
 let changed=true;
 while(changed){
  changed=false;
  for(const [name,choices] of edges){
   if(Object.hasOwn(witnesses,name))continue;
   const chosen=choices.find(w=>w.premises.every(p=>Object.hasOwn(witnesses,p)));
   if(chosen){witnesses[name]=chosen;changed=true;}
  }
 }
 return supportOf({...source,witnesses},id);
}

// Distinct scoped literals have an explicit model. In the presence of
// connectives, an inconclusive search grants no permission to combine.
export function evidenceCompatibility(facts:Formula[]):TransferResult['status'] {
 const positive=new Set<string>(),negative=new Set<string>();
 let complex=false;
 const add=(f:Formula):boolean=>{
  if(f.tag==='and')return add(f.left)&&add(f.right);
  if(f.tag==='true')return true;
  if(f.tag==='false')return false;
  const atom=f.tag==='not'?f.arg:f,key=formulaKey(atom);
  if('left' in atom||atom.tag==='not'||atom.tag==='true'||atom.tag==='false')complex=true;
  if(f.tag==='not'){negative.add(key);return !positive.has(key);}
  positive.add(key);return !negative.has(key);
 };
 if(!facts.every(add))return 'invalid';
 if(!complex)return 'established';
 const decision=entail(facts,truth,{maxAtoms:20});
 return decision.status==='contradictory'?'invalid':decision.status==='established'?'established':'unresolved';
}
/** This proposition preserves the exact scope, domain, identity, rule and provenance map.
 * It is established by an admitted transfer theorem, never by record.admitted.
 */
export function transferApplicabilityStatement(record:EvidenceTransfer,source:EvidenceSnapshot,target:EvidenceSnapshot,change:CollectiveEvidenceChange):Formula {
 const support=supportOf(source,record.original);
 return {tag:'predicate',origin:'pollyaxis.kernel::evidenceTransferApplicability',revision:'1',scope:change.scope,args:[{
  tag:'constant',type:'pollyaxis.kernel::EvidenceTransfer',scope:change.scope,
  origin:fingerprint({before:change.before,description:change.description,after:change.after,sourceScope:source.scope,targetScope:target.scope,original:record.original,target:record.target,
   source:source.statements?.[record.original]&&formulaKey(source.statements[record.original]),result:target.statements?.[record.target]&&formulaKey(target.statements[record.target]),
   premises:Object.entries(record.premiseMap).sort().map(([a,b])=>[a,b,statementAt(source,a)&&formulaKey(statementAt(source,a)!),statementAt(target,b)&&formulaKey(statementAt(target,b)!)]),
   scopeMap:record.scopeMap,ruleMap:record.ruleMap,identityMap:record.identityMap,domainMap:record.domainMap,definitionMap:record.definitionMap,provenance:[...record.ruleProvenance].sort(),support:support&&{nodes:support.nodes,statements:support.statements}})}]};
}
/** F.8: the theorem concerns the complete proposed change and all actual supporting premises. */
export function transferTheorem(record:EvidenceTransfer,source:EvidenceSnapshot,target:EvidenceSnapshot,change:CollectiveEvidenceChange):Formula|undefined {
 const original=source.statements?.[record.original],result=target.statements?.[record.target];if(!original||!result)return undefined;
 const antecedent=[completeChangeStatement(change),original],consequent=[transferApplicabilityStatement(record,source,target,change),result];
 for(const [a,b] of Object.entries(record.premiseMap).sort()){
  const before=statementAt(source,a),after=statementAt(target,b);if(!before||!after)return undefined;antecedent.push(before);consequent.push(after);
 }
 return {tag:'implies',left:conjunction(antecedent),right:conjunction(consequent)};
}
export function verifyEvidenceTransfer(record:EvidenceTransfer,source:EvidenceSnapshot,target:EvidenceSnapshot,verification?:TransferVerification):TransferResult {
 const result=(status:TransferResult['status'],reason:string):TransferResult=>({status,reason,usedAssumptions:[],usedTrust:[]});
 if(source.scope!==record.sourceScope||target.scope!==record.targetScope||!record.original||!record.target)return result('invalid','Transfer source or target scope mismatch');
 if(record.admitted===false)return result('unresolved','Transfer is not offered for admission');
 if(source.invalid?.length||target.invalid?.length||source.contradictions.length||target.contradictions.length)return result('invalid','An incompatible evidence context cannot justify transfer');
 if(!source.established.includes(record.original))return result('unresolved','The original statement has no applicable grounded derivation');
 const original=source.statements?.[record.original],conclusion=target.statements?.[record.target],support=supportOf(source,record.original);
 if(!original||!conclusion||!support)return result('unresolved','Exact statement, assumptions or support provenance is unavailable');
 const identityMaps=Object.entries(record.scopeMap??{}).every(([a,b])=>a===b)&&Object.entries(record.ruleMap??{}).every(([a,b])=>a===b)&&Object.entries(record.identityMap??{}).every(([a,b])=>a===b)&&Object.entries(record.domainMap??{}).every(([a,b])=>a===domainKey(b))&&Object.entries(record.definitionMap??{}).every(([a,b])=>a===definitionReferenceKey(b.origin,b.revision));
 const unchanged=!record.change&&identityMaps&&source.scope===target.scope&&source.configuration===target.configuration&&record.original===record.target&&formulaEqual(original,conclusion)&&
  Object.entries(record.premiseMap).every(([a,b])=>a===b)&&target.established.includes(record.target)&&fingerprint(source.assumptions)===fingerprint(target.assumptions);
 if(unchanged){
  const retained=sharedSupport(source,target,record.original,verification?.context);
  if(retained){
   if(verification?.context.allowedScopes&&[...retained.scopes].some(scope=>!verification.context.allowedScopes!.has(scope)))
    return result('invalid','A reused supporting scope is outside the independent consumer policy');
   return {status:'established',conclusion,usedAssumptions:[...retained.assumptions].sort(),usedTrust:[...retained.trust].sort(),sourceProvenance:[...retained.provenance].sort()};
  }
 }
 if(unchanged&&verification?.context.allowedScopes&&[...support.scopes].some(scope=>!verification.context.allowedScopes!.has(scope)))
  return result('invalid','No common derivation remains under the allowed scopes');
 if(verification)for(const witness of Object.values(support.nodes)){
  const admission=trustStatus(witness,verification.context);
  if(admission!=='established')return result(admission,admission==='invalid'?'Source trust root, meaning or scope is not admitted':'The original trust statement is unavailable for consumer comparison');
 }
 if(!verification)return result('unresolved','Changed evidence requires an independently checked complete-change certificate');
 const {change,context}=verification;
 if(!record.change||record.change.before!==change.before||record.change.description!==change.description||record.change.after!==change.after||source.configuration!==change.before||target.configuration!==change.after||change.scope!==context.scope||validateFormula(change.relation))return result('invalid','Transfer does not identify the exact starting configuration, complete description and resulting configuration');
 if(record.scopeMap?.[source.scope]!==target.scope||Object.keys(record.scopeMap??{}).length!==support.scopes.size||[...support.scopes].some(scope=>!Object.hasOwn(record.scopeMap??{},scope)||!record.scopeMap?.[scope]||typeof record.scopeMap[scope]!=='string'))return result('invalid','Transfer omits or changes an actual supporting scope without a scope map');
 if(context.allowedScopes&&Object.values(record.scopeMap??{}).some(scope=>!context.allowedScopes!.has(scope)))return result('invalid','A transferred supporting scope is outside the independent consumer policy');
 // A source proof may represent the named assumption by an identically
 // named leaf. Such a slot represents one premise only if both agree.
 for(const leaf of support.leaves){
  if(leaf.startsWith('assumption:')&&(!statementAt(source,leaf)||!formulaEqual(statementAt(source,leaf)!,source.statements![leaf])))
   return result('invalid','An assumption and a different leaf cannot share a premise slot');
 }
 const required=new Set([...support.leaves,...[...support.assumptions].map(a=>`assumption:${a}`)]);
 if(Object.keys(record.premiseMap).length!==required.size||[...required].some(a=>!Object.hasOwn(record.premiseMap,a)||!statementAt(source,a)||!statementAt(target,record.premiseMap[a])))return result('invalid','Transfer does not account for every actually used premise');
 if(Object.keys(record.ruleMap??{}).length!==support.rules.size||[...support.rules].some(r=>!Object.hasOwn(record.ruleMap??{},r)||typeof record.ruleMap?.[r]!=='string'||!record.ruleMap[r])||[...support.rules].some(r=>!record.ruleProvenance.includes(r)))return result('invalid','Transfer does not preserve the used rule provenance');
 if(Object.keys(record.identityMap??{}).length!==support.identities.size||[...support.identities].some(i=>!Object.hasOwn(record.identityMap??{},i)||typeof record.identityMap?.[i]!=='string'||!record.identityMap[i]))return result('invalid','Transfer omits an actual nominal identity dependency');
 if(Object.keys(record.domainMap??{}).length!==support.domains.size||[...support.domains.keys()].some(d=>!record.domainMap?.[d])||Object.values(record.domainMap??{}).some(d=>validateDomain(d)))return result('invalid','Transfer omits or malforms an exact domain dependency');
 if(Object.keys(record.definitionMap??{}).length!==support.definitions.size||[...support.definitions.keys()].some(d=>!record.definitionMap?.[d])||Object.values(record.definitionMap??{}).some(d=>!d||Object.keys(d).length!==2||typeof d.origin!=='string'||!d.origin||typeof d.revision!=='string'||!d.revision))return result('invalid','Transfer omits or malforms an exact definition dependency');
 const theorem=transferTheorem(record,source,target,change);if(!theorem)return result('invalid','The exact transfer proposition cannot be formed');
 const changed=verifyProof(verification.changeProof.nodes,verification.changeProof.target,completeChangeStatement(change),context);
 if(changed.status!=='established')return {...result(changed.status,changed.reason??'Complete change evidence is unresolved'),proof:changed};
 const proof=verifyProof(verification.proof.nodes,verification.proof.target,theorem,context);
 if(proof.status!=='established')return {...result(proof.status,proof.reason??'Transfer theorem is unresolved'),proof};
 const usedRules=new Set(proof.usedRules?.map(r=>r.origin+'@'+r.revision)),exactRules=new Set(proof.usedRules?.map(ruleReferenceKey));
 if(Object.entries(record.ruleMap??{}).some(([source,replacement])=>support.ruleReferences.has(source)?!exactRules.has(replacement):!usedRules.has(replacement)&&!exactRules.has(replacement)))return result('invalid','A claimed replacement rule or checker is absent from the checked transfer derivation');
 // Combining a valid certificate with a separately valid context can
 // create a fresh conflict. Check all target consequences (F.8), without
 // treating unsupported target declarations as established propositions.
 const targetFacts=target.established.flatMap(id=>Object.hasOwn(target.statements??{},id)?[target.statements![id]]:[]);
 const targetLabels=new Set(target.established.flatMap(id=>
  (target.supports?.[id]??[target.witnesses[id]]).flatMap(w=>w?.assumptions??[])));
 for(const label of targetLabels){
  if(!Object.hasOwn(target.assumptions??{},label))return result('unresolved','An applicable target assumption is unavailable');
  targetFacts.push(target.assumptions![label]);
 }
 const images=Object.values(record.premiseMap).map(b=>statementAt(target,b)!);
 const applicable=evidenceCompatibility([...targetFacts,conclusion,...images]);
 if(applicable!=='established')return result(applicable,applicable==='invalid'?'Transfer contradicts the applicable target context':'Target compatibility is unresolved');
 const assumptions=[...new Set([...changed.usedAssumptions,...proof.usedAssumptions])];
 if(assumptions.some(a=>support.assumptions.has(a)&&!formulaEqual(source.assumptions![a],context.assumptions[a])))
  return result('invalid','An assumption identifier would erase different source and transfer statements');
 const joint=evidenceCompatibility([...assumptions.map(a=>context.assumptions[a]),...Object.values(changed.trustStatements??{}).flat(),...Object.values(proof.trustStatements??{}).flat()]);
 if(joint!=='established')return result(joint,joint==='invalid'?'Contradictory change and theorem support':'Joint proof compatibility is unresolved');
 return {status:'established',conclusion,usedAssumptions:[...new Set([...support.assumptions,...changed.usedAssumptions,...proof.usedAssumptions])].sort(),usedTrust:[...new Set([...support.trust,...changed.usedTrust,...proof.usedTrust])].sort(),sourceProvenance:[...support.provenance].sort(),proof,change};
}
export function checkTransfer(record:EvidenceTransfer,source:EvidenceSnapshot,target:EvidenceSnapshot,verification?:TransferVerification):'established'|'unresolved'|'invalid'{
 return verifyEvidenceTransfer(record,source,target,verification).status;
}
