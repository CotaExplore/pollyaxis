/** D.4.4 finite execution witnesses. A witness contains choices and coverage only.
 * The independently admitted demand, never the witness, supplies every condition,
 * identity and argument request. Unsupported families retain their original AST. */
import {providerFormalIndex as formalIndex,substituteDemand,validateDemand,type Demand,type DemandProvider,type AdmittedDemandRoute} from './observation-demand.ts';
import {domainKey,freeVariables,termFingerprint,termVariables,validateDomain,validateTerm,type Formula,type Term} from './propositions.ts';
import {standardOrigin,standardInterfaces,evaluateNativeTerm} from './interfaces.ts';

export type ProviderEquationWitness=
 | {tag:'none'|'observe'|'condition'}
 | {tag:'guard';body:ProviderEquationWitness}
 | {tag:'and';items:ProviderEquationWitness[]}
 | {tag:'or';branch:number;body:ProviderEquationWitness}
 | {tag:'forall';domain:number;items:ProviderEquationWitness[]}
 | {tag:'exists';domain:number;member:number;body:ProviderEquationWitness};
type Request=AdmittedDemandRoute['requires'][number];
type Plan={witness:ProviderEquationWitness;route:AdmittedDemandRoute;constructors:{argument:number;origins:string[];complement:boolean;when:boolean}[];literalObservations:{term:Term;observation:string}[]};
type Checked={status:'established';plan:Plan}|{status:'invalid'|'unresolved';reason:string};
type Quantifier=Extract<Demand,{tag:'forall'|'exists'}>;

export function validateProviderEquationDomains(provider:DemandProvider):string|undefined {
 const domains=provider.equationDomains;if(domains===undefined)return;
 if(!Array.isArray(domains))return 'Provider equation domains are not a finite list';
 const seen=new Set<string>();
 for(const domain of domains){
  if(!domain||domain.complete!==true||validateDomain(domain.reference)||!Array.isArray(domain.values)||domain.reference.term&&termVariables(domain.reference.term).size)return 'Provider equation domain requires exact closed complete coverage';
  const key=domainKey(domain.reference);if(seen.has(key))return 'Ambiguous provider equation domain coverage';seen.add(key);
  const members=new Set<string>();
  for(const member of domain.values){
   if(validateTerm(member)||member.type!==domain.reference.elementType||termVariables(member).size)return 'Provider equation domain member is open or ill typed';
   const fingerprint=termFingerprint(member);if(members.has(fingerprint))return 'Duplicate provider equation domain member';members.add(fingerprint);
  }
 }
}

function domainIndex(provider:DemandProvider,node:Quantifier):number {
 const reference=node.reference;
 if(!reference||!node.variable||node.variable.type!==reference.elementType||provider.parameters?.includes(node.binder))return -1;
 return provider.equationDomains?.findIndex(d=>domainKey(d.reference)===domainKey(reference))??-1;
}
function instantiate(node:Quantifier,term:Term):Demand {
 return substituteDemand(node.body,new Map([[node.binder,term]]));
}
let standard:ReturnType<typeof standardInterfaces>|undefined;
function admittedLiteral(term:Term,observation:string):boolean {
 if(term.tag!=='literal'&&term.tag!=='rational')return false;
 if(evaluateNativeTerm(term,{environment:standard??=standardInterfaces(),scope:term.scope})?.status!=='established')return false;
 if(observation==='Boolean'||observation==='proposition')return term.tag==='literal'&&typeof term.value==='boolean'&&term.type==='@'+standardOrigin('Core','Boolean');
 return ['complete','value','descriptor'].includes(observation);
}
function checkDemand(provider:DemandProvider,requested:string):string|undefined {
 if(!provider.equations||!Object.hasOwn(provider.equations,requested))return 'No provider equation for this observation';
 if(provider.parameters&&(!Array.isArray(provider.parameters)||new Set(provider.parameters).size!==provider.parameters.length))return 'Ambiguous provider parameter identities';
 return validateDemand(provider.equations[requested])??validateProviderEquationDomains(provider);
}

/** Reconstruct the selected route directly from the original tree. This check
 * does not trust a proposed route, a search limit or a previously found plan. */
export function verifyProviderEquationWitness(provider:DemandProvider,requested:string,witness:unknown):Checked {
 const invalid=checkDemand(provider,requested);if(invalid)return {status:'invalid',reason:invalid};
 return replay(provider,requested,witness);
}
function replay(provider:DemandProvider,requested:string,witness:unknown):Checked {
 let guardDepth=0;
 const independent:Request[]=[],requires:Request[]=[],guardRequests:Request[]=[],formation:(string|Formula)[]=[],preconditions:(string|Formula)[]=[],guards:Formula[]=[];
 const constructors:Plan['constructors']=[],literalObservations:Plan['literalObservations']=[];
 const rejected=(reason:string):Checked=>({status:'invalid',reason});
 const gap=(reason:string):Checked=>({status:'unresolved',reason});
 const add=(requests:Request[],request:Request)=>{if(!requests.some(r=>r.argument===request.argument&&r.observation===request.observation))requests.push(request);};
 const visit=(node:Demand,proof:unknown):Checked|undefined=>{
  if(!proof||typeof proof!=='object'||Array.isArray(proof))return rejected('Malformed witness');
  const p=proof as Record<string,unknown>,shape=(...keys:string[])=>p.tag===node.tag&&Object.keys(p).length===keys.length+1&&['tag',...keys].every(k=>Object.hasOwn(p,k));
  if(node.tag==='none'||node.tag==='observe'||node.tag==='condition'){
   if(!shape())return rejected('A witness may not replace an equation leaf');
   if(node.tag==='none')return;
   if(node.tag==='condition'){(node.role==='formation'?formation:preconditions).push(node.formula??node.condition);return;}
   const argument=formalIndex(provider,node.origin);
   if(argument>=0){
    if(node.term&&(node.term.tag!=='variable'||node.term.origin!==provider.parameters![argument]))return gap('Observation term differs from its formal identity');
    const request={argument,observation:node.observation};add(requires,request);if(!guardDepth)add(independent,request);return;
   }
   if(node.term&&node.origin==='term:'+JSON.stringify(node.term)&&admittedLiteral(node.term,node.observation)){
    literalObservations.push({term:node.term,observation:node.observation});return;
   }
   return gap('Observation has no exact formal argument or admitted literal observation');
  }
  if(node.tag==='and'){
   if(!shape('items')||!Array.isArray(p.items)||p.items.length!==node.items.length)return rejected('Conjunct witness has different arity');
   for(const [i,part] of node.items.entries()){const failed=visit(part,p.items[i]);if(failed)return failed;}return;
  }
  if(node.tag==='or'){
   if(!shape('branch','body')||typeof p.branch!=='number'||!Number.isSafeInteger(p.branch)||p.branch<0||p.branch>=node.items.length)return rejected('Disjunct outside original family');
   return visit(node.items[p.branch],p.body);
  }
  if(node.tag==='guard'){
   if(!shape('body'))return rejected('Malformed guard witness');
   if(node.test){
    const argument=formalIndex(provider,node.test.subject);
    if(argument<0)return gap('Constructor guard has no exact formal argument');
    constructors.push({argument,origins:node.test.origins,complement:!!node.test.complement,when:node.when});
   }else if(node.formula)guards.push(node.when?node.formula:{tag:'not',arg:node.formula});
   else return gap('Guard has no independently admitted test');
   guardDepth++;try{return visit(node.body,p.body);}finally{guardDepth--;}
  }
  if(node.tag==='forall'||node.tag==='exists'){
   const index=domainIndex(provider,node);if(index<0)return gap('Missing exact typed finite domain coverage');
   if(p.domain!==index)return rejected('Witness selected a different domain');
   const members=provider.equationDomains![index].values;
   if(node.tag==='forall'){
    if(!shape('domain','items')||!Array.isArray(p.items)||p.items.length!==members.length)return rejected('Universal coverage is incomplete');
    for(const [i,term] of members.entries()){const failure=visit(instantiate(node,term),p.items[i]);if(failure)return failure;}return;
   }
   if(!shape('domain','member','body')||typeof p.member!=='number'||!Number.isSafeInteger(p.member)||p.member<0||p.member>=members.length)return rejected('Witness is not an admitted member');
   return visit(instantiate(node,members[p.member]),p.body);
  }
  return gap(node.tag==='unresolved'?node.reason:'Symbolic use needs an independently admitted observation interpretation');
 };
 try{
  const failure=visit(provider.equations![requested],witness);if(failure)return failure;
 }catch(error){return gap(String(error));}
 // Formation is checked after the entire witness. A sufficient observation may
 // precede or follow a guard in an unordered conjunction, but cannot be invented.
 for(const test of constructors){
  const request=independent.find(r=>r.argument===test.argument&&r.observation==='constructor-tag');
  if(!request)return gap('Constructor guard formation lacks the exact tag observation');add(guardRequests,request);
 }
 for(const condition of [...guards,...formation,...preconditions]){
  if(typeof condition==='string')continue;
  for(const variable of freeVariables(condition)){
   const argument=provider.parameters?.indexOf(variable)??-1;
   const neededForGuard=guards.includes(condition)||formation.includes(condition);
   const request=(neededForGuard?independent:requires).find(r=>r.argument===argument&&['complete','value','Boolean','proposition','callable','identity'].includes(r.observation));
   if(!request)return gap('Provider condition formation lacks the selected argument observation');
   if(neededForGuard)add(guardRequests,request);
  }
 }
 const guard=guards.length?guards.reduce((left,right):Formula=>({tag:'and',left,right})):undefined;
 const route:AdmittedDemandRoute={sourceOrigin:provider.origin,resultObservation:requested,requires,guardRequests,formation,preconditions,...(guard?{guard}:{})};
 return {status:'established',plan:{witness:witness as ProviderEquationWitness,route,constructors,literalObservations}};
}

/** Budget counts tree expansions and products. A truncated search can still
 * establish one witness, but never proves that no route exists. */
export function searchProviderEquationWitnesses(provider:DemandProvider,requested:string,maxInstances=4096):{plans:Plan[];complete:boolean;gaps:string[]} {
 const plans:Plan[]=[],gaps=new Set<string>(),invalid=checkDemand(provider,requested);
 if(invalid)return {plans,complete:false,gaps:[invalid]};
 let steps=0;
 const spend=()=>{if(Number.isSafeInteger(maxInstances)&&++steps<=maxInstances)return true;gaps.add('Witness search budget exhausted');return false;};
 function product(groups:ProviderEquationWitness[][]):ProviderEquationWitness[][] {
  let paths:ProviderEquationWitness[][]=[[]];
  for(const group of groups){
   const next:ProviderEquationWitness[][]=[];
   outer:for(const path of paths)for(const item of group){if(!spend())break outer;next.push([...path,item]);}
   if(!next.length)return [];paths=next;
  }
  return paths;
 }
 function expand(node:Demand):ProviderEquationWitness[]{
  if(!spend())return [];
  switch(node.tag){
   case 'none':case 'observe':case 'condition':return [{tag:node.tag}];
   case 'and':return product(node.items.map(expand)).map(items=>({tag:'and',items}));
   case 'or':return node.items.flatMap((child,branch)=>expand(child).map((body):ProviderEquationWitness=>({tag:'or',branch,body})));
   case 'guard':return expand(node.body).map(body=>({tag:'guard',body}));
   case 'forall':case 'exists':{
    const domain=domainIndex(provider,node);if(domain<0){gaps.add('Missing exact typed finite domain coverage');return [];}
    const members=provider.equationDomains![domain].values,instances:ProviderEquationWitness[][]=[];
    for(const term of members){
     if(steps>=maxInstances){gaps.add('Witness search budget exhausted');if(node.tag==='forall')return [];break;}
     try{instances.push(expand(instantiate(node,term)));}catch(error){gaps.add(String(error));instances.push([]);}
    }
    if(node.tag==='forall')return product(instances).map(items=>({tag:'forall',domain,items}));
    return instances.flatMap((group,member)=>group.map((body):ProviderEquationWitness=>({tag:'exists',domain,member,body})));
   }
   case 'unresolved':gaps.add(node.reason);return [];
   case 'use':gaps.add('Symbolic use needs an independently admitted observation interpretation');return [];
  }
 }
 for(const witness of expand(provider.equations![requested])){
  const checked=replay(provider,requested,witness);
  if(checked.status==='established')plans.push(checked.plan);else gaps.add(checked.reason);
 }
 return {plans,complete:gaps.size===0,gaps:[...gaps]};
}
