/** Appendix D.4.4: symbolic observation requirements are not execution order. */
import type {SyntaxNode} from './ast.ts';
import type {BindingGraph} from './bindings.ts';
import {nativeInterfaceAuthority,type InterfaceEnvironment,standardOrigin} from './interfaces.ts';
import {dimensionalSourceRequirements} from './dimensions.ts';
import {termKey,substitute,type TypeTerm} from './types.ts';
import {truth,falsity,entail,formulaKey,freeVariables,substituteFormula,substituteTerm,SubstitutionError,validateFormula,validateDomain,validateTerm,type Formula,type Term,type VariableTerm,type DomainReference} from './propositions.ts';
export type DemandSite={source:string;scope:string;start:number;end:number};
export type DemandRelation={revision:string;scope:string};
/** Eligibility identifies an adopted rule; it is not runtime admission. The
 * consumer must check the exact finite position and its complete certificate. */
export type DemandGoverningRule={interface:string;clause:string;role:string;classification:'static-required';runtimeRule?:'15.3.1:membership'|'15.3.1:identity'|'15.3.1:correspondence'};
export type Demand = {tag:'none'}
 |{tag:'observe';origin:string;observation:string;term?:Term;relation?:DemandRelation;site?:DemandSite}
 |{tag:'and';items:Demand[];exhaustiveChoice?:boolean}
 |{tag:'or';items:Demand[];exhaustiveChoice?:boolean}
 |{tag:'guard';condition:string;when:boolean;body:Demand;formula?:Formula;test?:{kind:'constructor';subject:string;origins:string[];complement?:boolean};site?:DemandSite;protectedUse?:DemandSite}
 |{tag:'condition';condition:string;role:'formation'|'invocation'|'capture'|'check';formula?:Formula;governing?:DemandGoverningRule;site?:DemandSite;protectedUse?:DemandSite}
 |{tag:'forall';binder:string;domain:string;body:Demand;variable?:VariableTerm;reference?:DomainReference;site?:DemandSite}
 |{tag:'exists';binder:string;domain:string;body:Demand;variable?:VariableTerm;reference?:DomainReference;site?:DemandSite}
 |{tag:'use';origin:string;observation:string;arguments:string[];genericArguments?:string[];kind:'latent'|'recursive'|'provider';requirement?:Formula;terms?:Term[];relation?:DemandRelation;site?:DemandSite;protectedUse?:DemandSite}
 |{tag:'unresolved';reason:string;sourceStart:number};
/** Each substituted argument retains the lexical environment at its source use. */
export type DemandArgument={node:SyntaxNode;bindings:DemandBindings;type?:TypeTerm;projection?:{constructor:string;index:number};application?:{callable:DemandArgument;arguments:DemandArgument[]};active?:ReadonlySet<string>};
export type DemandBindings=ReadonlyMap<string,DemandArgument>;
/** A checked interpretation supplies an observation interface, not a promise that
 * a complete value returns. Partial bottom therefore retains a latent use. */
export type RecursiveDemandInterface={relation:DemandRelation;requirement:Formula;arguments:readonly {argument:number;observation:string}[];replaceBody?:boolean};
export type DemandOptions={quantifiedCall?:(node:SyntaxNode,bindings:DemandBindings,origin:string)=>Formula|undefined;operationCapture?:(node:SyntaxNode,bindings:DemandBindings)=>boolean;descriptor?:(node:SyntaxNode,bindings:DemandBindings)=>TypeTerm|undefined;condition?:(node:SyntaxNode,bindings:DemandBindings)=>Formula|undefined;term?:(node:SyntaxNode,bindings:DemandBindings)=>Term|undefined;quantifier?:(node:SyntaxNode,bindings:DemandBindings)=>{variable:VariableTerm;reference:DomainReference;empty?:boolean}|undefined;nativeRequirement?:(node:SyntaxNode,bindings:DemandBindings,origin:string,observation?:string)=>Formula|undefined;nativeRoleRequirement?:(node:SyntaxNode,bindings:DemandBindings,origin:string,observation:string,role:string,proposition:Formula)=>Formula|undefined;recursiveObservation?:(node:SyntaxNode,bindings:DemandBindings,origin:string,observation:string,arguments_:readonly DemandArgument[])=>RecursiveDemandInterface|undefined;initialBindings?:DemandBindings};
export type DemandResult={status:'complete'|'unresolved';equation:Demand;capabilities:string[]};
export type AdmittedDemandRoute={sourceOrigin:string;resultObservation:string;requires:{argument:number;observation:string}[];guard?:string|Formula;preconditions?:readonly (string|Formula)[];formation?:readonly (string|Formula)[];guardRequests?:{argument:number;observation:string}[];scope?:string};
/** Providers are independently admitted inputs, never declarations of their own authority.
 * An equation may retain a complete symbolic family instead of enumerating its routes.
 */
export type ProviderEquationDomain={reference:DomainReference;values:readonly Term[];complete:true};
export type DemandProvider={origin:string;routes:readonly AdmittedDemandRoute[];scope?:string;revision?:string;providerEntry?:string;parameters?:readonly string[];equations?:Readonly<Record<string,Demand>>;equationDomains?:readonly ProviderEquationDomain[]};
// The printed origin of a nominal constant or application is not a binder.
function formalObject(value:unknown):string|undefined {
 if(!value||typeof value!=='object'||Array.isArray(value))return;
 const object=value as Record<string,unknown>;
 if(typeof object.origin==='string'&&(Object.keys(object).length===1||object.tag==='variable'&&!validateTerm(object)))return object.origin;
}
export function providerFormalIndex(provider:DemandProvider,identity:string):number {
 const params=provider.parameters??[],direct=params.indexOf(identity);if(direct>=0)return direct;
 try{const origin=formalObject(JSON.parse(identity));return origin?params.indexOf(origin):-1;}catch{return -1;}
}
const nativeProviders=new WeakMap<DemandProvider,{module:string;name:string}>();
/** Only independently locked standard interfaces obtain these native equations.
 * A copied object or a displayed standard name does not carry this admission.
 */
export function standardDemandProviders(environment:InterfaceEnvironment):DemandProvider[] {
 const result:DemandProvider[]=[];
 for(const module of environment.modules){
  if(!['Text','Bytes','Integer','Rational','List','FiniteSet','FiniteMap','Dimensions'].includes(module.name))continue;
  for(const binding of module.bindings){
   const authority=nativeInterfaceAuthority(binding.origin,environment);if(typeof authority==='string')continue;
   const provider:DemandProvider=Object.freeze({origin:binding.origin,revision:authority.module.revision,scope:`interface:${authority.module.origin}@${authority.module.revision}`,routes:Object.freeze([])});
   nativeProviders.set(provider,{module:authority.module.name,name:authority.binding.name});result.push(provider);
  }
 }
 return result;
}
/** A constructor test keeps its subject as a typed term, including bound variables. */
export function constructorObservationFormula(subject:Term,constructorOrigin:string,graph:BindingGraph):Formula|undefined {
 const constructor=graph.symbols.get(constructorOrigin),owner=constructor?.owner;
 if(constructor?.category!=='constructor'||!owner||validateTerm(subject)||!((subject.type===`@${owner}`)||subject.type.startsWith(`@${owner}<`)))return;
 const revision=graph.sources.find(source=>source.source===constructor.source)?.sourceSha256??graph.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===owner)||module.opaqueTypes?.some(binding=>binding.origin===owner))?.revision;
 if(!revision)return;
 if(subject.tag==='application'&&subject.revision===revision){
  const actual=graph.symbols.get(subject.origin);if(actual?.category==='constructor'&&actual.owner===owner)return actual.origin===constructorOrigin?truth:falsity;
 }
 return {tag:'predicate',origin:`Constructor(${constructorOrigin})`,revision,scope:constructor.scope.id,args:[subject]};
}
const none:Demand={tag:'none'};
export const collect=(xs:Demand[]):Demand=>{const retained=xs.filter(x=>x.tag!=='none');return retained.length===0?none:retained.length===1?retained[0]:{tag:'and',items:retained};};
export const alternatives=(xs:Demand[]):Demand=>xs.length===0?{tag:'unresolved',reason:'No admitted observation route',sourceStart:0}:xs.length===1?xs[0]:{tag:'or',items:xs};
const unknown=(n:SyntaxNode,reason:string):Demand=>({tag:'unresolved',reason,sourceStart:n.span.start});
const base=(n:SyntaxNode):SyntaxNode=>n.kind==='group'?base(n.children![0]):n;
function unresolvedReasons(d:Demand):string[]{return d.tag==='unresolved'?[d.reason]:d.tag==='use'&&d.kind!=='latent'?[`${d.kind} observation interface for ${d.origin} requires its admitted interpretation`]:d.tag==='guard'||d.tag==='forall'||d.tag==='exists'?unresolvedReasons(d.body):d.tag==='and'||d.tag==='or'?d.items.flatMap(unresolvedReasons):[];}

/** Validate the internal equation tree before consuming an exported interface. */
export function validateDemand(value:unknown,active=new Set<unknown>(),depth=0):string|null {
 if(depth>256)return 'Observation equation exceeds the structural checking budget';
 if(!value||typeof value!=='object'||Array.isArray(value))return 'Malformed observation equation';
 if(active.has(value))return 'Cyclic object is not a symbolic observation reference';
 const x=value as Record<string,unknown>,next=new Set(active).add(value),text=(v:unknown)=>typeof v==='string'&&v.length>0;
 const child=(v:unknown)=>validateDemand(v,next,depth+1);
 const fields:Record<string,string[]>={none:[],observe:['origin','observation','term','relation'],condition:['condition','role','formula','governing','protectedUse'],guard:['condition','when','body','formula','test','protectedUse'],and:['items','exhaustiveChoice'],or:['items','exhaustiveChoice'],forall:['binder','domain','body','variable','reference'],exists:['binder','domain','body','variable','reference'],use:['origin','observation','arguments','genericArguments','kind','requirement','terms','relation','protectedUse'],unresolved:['reason','sourceStart']};
 if(typeof x.tag!=='string'||!fields[x.tag]||Object.keys(x).some(k=>!['tag','site',...fields[String(x.tag)]].includes(k)))return 'Unknown observation constructor or field';
 for(const field of ['site','protectedUse'])if(x[field]!==undefined){const s=x[field] as Partial<DemandSite>|null;if(!s||Object.keys(s).some(k=>!['source','scope','start','end'].includes(k))||!text(s.source)||!text(s.scope)||!Number.isSafeInteger(s.start)||!Number.isSafeInteger(s.end)||s.start!<0||s.end!<s.start!)return 'Malformed observation source provenance';}
 if(x.tag==='none')return null;
 if(x.relation!==undefined){const reference=x.relation as Record<string,unknown>|null;if(!reference||Object.keys(reference).some(k=>!['revision','scope'].includes(k))||!text(reference.revision)||!text(reference.scope))return 'Malformed observation relation provenance';}
 if(x.tag==='observe')return text(x.origin)&&text(x.observation)?(x.term===undefined?null:validateTerm(x.term)):'Malformed observation request';
 if(x.tag==='condition'){
  if(x.governing!==undefined){const g=x.governing as Record<string,unknown>|null;if(!g||Object.keys(g).some(k=>!['interface','clause','role','classification','runtimeRule'].includes(k))||!text(g.interface)||!text(g.clause)||!text(g.role)||g.classification!=='static-required'||g.runtimeRule!==undefined&&!['15.3.1:membership','15.3.1:identity','15.3.1:correspondence'].includes(String(g.runtimeRule)))return 'Malformed protected condition governing rule';}
  return text(x.condition)&&['formation','invocation','capture','check'].includes(String(x.role))?(x.formula===undefined?null:validateFormula(x.formula)):'Malformed protected condition';
 }
 if(x.tag==='guard'){
  if(!text(x.condition)||typeof x.when!=='boolean')return 'Malformed observation guard';
  if(x.formula!==undefined){const error=validateFormula(x.formula);if(error)return error;}
  if(x.test!==undefined){const t=x.test as Record<string,unknown>|null;if(!t||t.kind!=='constructor'||!text(t.subject)||!Array.isArray(t.origins)||!t.origins.every(text)||t.complement!==undefined&&typeof t.complement!=='boolean')return 'Malformed constructor guard';}
  return child(x.body);
 }
 if(x.tag==='and'||x.tag==='or'){
  if(!Array.isArray(x.items)||x.exhaustiveChoice!==undefined&&typeof x.exhaustiveChoice!=='boolean')return 'Malformed observation route family';
  for(const item of x.items){const error=child(item);if(error)return error;}return null;
 }
 if(x.tag==='forall'||x.tag==='exists'){
  if(!text(x.binder)||!text(x.domain))return 'Malformed quantified observation';
  if(x.variable!==undefined){const error=validateTerm(x.variable);if(error)return error;if((x.variable as VariableTerm).tag!=='variable'||(x.variable as VariableTerm).origin!==x.binder)return 'Quantified observation binder mismatch';}
  if(x.reference!==undefined){const error=validateDomain(x.reference);if(error)return error;if(x.variable&&(x.variable as VariableTerm).type!==(x.reference as DomainReference).elementType)return 'Quantified observation element type mismatch';}
  return child(x.body);
 }
 if(x.tag==='use'){
  if(!text(x.origin)||!text(x.observation)||!['latent','recursive','provider'].includes(String(x.kind))||!Array.isArray(x.arguments)||!x.arguments.every(text)||x.genericArguments!==undefined&&(!Array.isArray(x.genericArguments)||!x.genericArguments.every(text)))return 'Malformed symbolic observation reference';
  if(x.terms!==undefined){if(!Array.isArray(x.terms))return 'Malformed observation argument terms';for(const term of x.terms){const error=validateTerm(term);if(error)return error;}}
  return x.requirement===undefined?null:validateFormula(x.requirement);
 }
 if(x.tag==='unresolved')return text(x.reason)&&Number.isSafeInteger(x.sourceStart)?null:'Malformed unresolved observation';
 return 'Unknown observation equation constructor';
}

/** External declarations infer their underlying needs from the admitted provider.
 * Written source clauses are compared with this schema by the contract checker.
 */
export function externalDeclarationDemand(node:SyntaxNode,graph:BindingGraph,providers:readonly DemandProvider[]=[],options:DemandOptions={}):DemandResult {
 if(node.kind!=='external')return {status:'unresolved',equation:unknown(node,'Expected an external declaration'),capabilities:['Expected an external declaration']};
 return observationDemand(node,graph,'complete',providers,options);
}

/** Resolve only existing bindings; this does not evaluate or request an argument. */
export function resolveDemandArgument(node:SyntaxNode,bindings:DemandBindings,graph:BindingGraph):DemandArgument {
 const seen=new Set<DemandArgument>();let argument:DemandArgument={node:graph.operatorApplications.get(base(node))??base(node),bindings};
 while(argument.node.kind==='reference'||argument.node.kind==='identifier'){
  const result=graph.resolve(argument.node),replacement=result.status==='resolved'?argument.bindings.get(result.access[0].symbol.origin):undefined;
  if(!replacement||seen.has(replacement))break;seen.add(replacement);argument={...replacement,node:graph.operatorApplications.get(base(replacement.node))??base(replacement.node)};if(argument.projection||argument.application)break;
 }
 return argument;
}

/** Source positions are provenance; resolved identities and substitutions determine terms. */
export function demandTerm(node:SyntaxNode,bindings:DemandBindings,graph:BindingGraph):string {
 const application=(argument:DemandArgument,seen:Set<SyntaxNode>):unknown=>argument.application?{kind:'application',callable:application(argument.application.callable,seen),arguments:argument.application.arguments.map(a=>application(a,seen))}:argument.projection?{payload:argument.projection.constructor,index:argument.projection.index,of:encode(argument.node,argument.bindings,seen)}:encode(argument.node,argument.bindings,seen);
 const encode=(n:SyntaxNode,env:DemandBindings,seen:Set<SyntaxNode>):unknown=>{
  const resolved=resolveDemandArgument(n,env,graph);n=resolved.node;env=resolved.bindings;
  if(resolved.type)return {type:termKey(resolved.type)};
  if(resolved.application)return application(resolved,seen);
  if(resolved.projection)return {payload:resolved.projection.constructor,index:resolved.projection.index,of:encode(n,env,seen)};
  if(seen.has(n))return {reference:'recursive-source',source:graph.nodeScopes.get(n)?.source,start:n.span.start};
  const next=new Set(seen).add(n);
  if(n.kind==='parameter'){const declaration=graph.declarations.get(n);if(declaration)return {origin:declaration.origin};}
  if(n.kind==='reference'||n.kind==='identifier'){
   const r=graph.resolve(n);
   if(r.status==='resolved'){
    const s=r.access[0].symbol;if(s.category==='let'&&s.node?.body)return next.has(s.node.body)?{origin:s.origin,interpretation:'recursive'}:encode(s.node.body,env,next);
    return {origin:s.origin};
   }
   return {unresolved:n.name??n.value,scope:graph.nodeScopes.get(n)?.id};
  }
  if(n.kind==='literal')return {literal:n.literalKind,value:n.value};
  if(n.kind==='record-expression')return {kind:n.kind,descriptor:n.children?.[0]?encode(n.children[0],env,next):null,fields:(n.children?.find(c=>c.kind==='field-initialisers')?.children??[]).map(f=>({name:f.name,value:f.body?encode(f.body,env,next):null})).sort((a,b)=>(a.name??'').localeCompare(b.name??''))};
  return {kind:n.kind,name:n.name,value:n.value,children:(n.children??[]).map(c=>encode(c,env,next))};
 };
 return JSON.stringify(encode(node,bindings,new Set()));
}

/** Compose already solved static instantiations with the retained generic context. */
export function bindDemandTypes(node:SyntaxNode,bindings:DemandBindings,graph:BindingGraph):DemandBindings {
 const admitted=graph.callSubstitutions.get(node);if(!admitted?.size)return bindings;
 const next=new Map(bindings),types=new Map([...bindings].flatMap(([origin,argument])=>argument.type?[[origin,argument.type] as const]:[]));
 for(const [origin,type] of admitted){const parameter=graph.symbols.get(origin);if(parameter?.node&&parameter.category==='generic')next.set(origin,{node:parameter.node,bindings,type:substitute(type,types)});}
 return next;
}
export function bindDemandCall(callable:DemandArgument,args:SyntaxNode[],bindings:DemandBindings,graph:BindingGraph,active?:ReadonlySet<string>,call?:SyntaxNode):DemandBindings|undefined {
 const ps=callable.node.parameters??[];if(ps.length!==args.length)return;
 const next=new Map(call?bindDemandTypes(call,callable.bindings,graph):callable.bindings);
 for(let i=0;i<ps.length;i++){
  const parameter=graph.declarations.get(ps[i]);
  if(!parameter){if(callable.node.kind==='callable-descriptor'&&ps[i].kind!=='parameter')continue;return;}
  next.set(parameter.origin,{node:args[i],bindings,active});
 }
 return next;
}

/** A delayed callback application keeps each actual's own lexical environment. */
export function resolveDemandApplication(argument:DemandArgument,graph:BindingGraph):DemandArgument|undefined {
 const application=argument.application;if(!application)return argument;
 const callable=resolveDemandValue(application.callable.node,application.callable.bindings,graph,undefined,application.callable.active);
 if(!callable?.node.body||!['fn','predicate','lambda','operator-declaration'].includes(callable.node.kind))return;
 const parameters=callable.node.parameters??[];if(parameters.length!==application.arguments.length)return;
 const bindings=new Map(callable.bindings);
 for(const [i,parameter] of parameters.entries()){
  const symbol=graph.declarations.get(parameter);if(!symbol)return;bindings.set(symbol.origin,application.arguments[i]);
 }
 return {node:callable.node.body,bindings,active:argument.active};
}

/** Follow definitional aliases and retained lexical captures without executing them. */
export function resolveDemandValue(node:SyntaxNode,bindings:DemandBindings,graph:BindingGraph,active=new Set<SyntaxNode>(),caller?:ReadonlySet<string>):DemandArgument|undefined {
 const resolved=resolveDemandArgument(node,bindings,graph);({node,bindings}=resolved);if(resolved.projection||resolved.type)return resolved;
 bindings=bindDemandTypes(node,bindings,graph);
 if(resolved.application)return resolveDemandApplication(resolved,graph)??resolved;
 if(active.has(node))return;const next=new Set(active).add(node);
 // Syntax traversal guards and source call ancestry are distinct. An argument
 // inside a returned callable belongs to the context creating the capture.
 const ancestry=resolved.active??caller;
 const value=(n:SyntaxNode,env:DemandBindings)=>resolveDemandValue(n,env,graph,next,ancestry);
 if(node.kind==='reference'||node.kind==='identifier'){
  const r=graph.resolve(node);if(r.status!=='resolved')return;const s=r.access[0].symbol;
  if(s.category==='let'&&s.node?.body)return value(s.node.body,bindings);
  if(['fn','predicate','operation','operator-declaration'].includes(s.category)&&s.node?.body)return {node:s.node,bindings};
 }
 if(node.kind==='generic')return node.children?.[0]?value(node.children[0],bindings):undefined;
 if(node.kind==='field'){
  const owner=node.children?.[0]&&value(node.children[0],bindings);
  const member=owner?.node.kind==='record-expression'?owner.node.children?.find(c=>c.kind==='field-initialisers')?.children?.find(c=>c.name===node.name):undefined;
  if(member?.body)return value(member.body,owner!.bindings);
 }
 if(node.kind==='call'){
  const [target,...args]=node.children??[],callable=target&&value(target,bindings);
  if(callable?.node.body&&['fn','predicate','lambda','operator-declaration'].includes(callable.node.kind)){
   const env=bindDemandCall(callable,args,bindings,graph,ancestry,node);
   const origin=graph.declarations.get(callable.node)?.origin??graph.callableScopes.get(callable.node)?.id;
   if(env)return resolveDemandValue(callable.node.body,env,graph,next,ancestry&&origin?new Set(ancestry).add(origin):ancestry);
  }
 }
 if(node.kind==='local'&&node.body)return value(node.body,bindings);
 if(node.kind==='if'){
  const [condition,yes,no]=node.children??[],test=condition&&value(condition,bindings);
  if(test?.node.kind==='literal'&&test.node.literalKind==='BOOLEAN'&&yes&&no)return value(test.node.value==='true'?yes:no,bindings);
 }
 return {node,bindings};
}
/** Only exact source bodies and separately admitted provider routes can supply a demand equation.
 * Source-defined calls substitute actual arguments into source parameter observations.
 */
export function observationDemand(n:SyntaxNode,graph:BindingGraph,observation='complete',providers:readonly DemandProvider[]=[],options:DemandOptions={}):DemandResult {
 const provider=new Map<string,DemandProvider>(),conflicts=new Set<string>();
 for(const p of providers){if(provider.has(p.origin))conflicts.add(p.origin);else provider.set(p.origin,p);}
 const derivedSites=new WeakMap<SyntaxNode,DemandSite>(),derivedArguments=new WeakMap<SyntaxNode,DemandArgument[]>();
 const site=(node:SyntaxNode):DemandSite=>{const derived=derivedSites.get(node);if(derived)return derived;const s=graph.nodeScopes.get(node);return {source:s?.source??'unknown',scope:s?.id??'unknown',start:node.span.start,end:node.span.end};};
 const key=(node:SyntaxNode,bindings:DemandBindings)=>`${site(node).source}:${site(node).scope}:${demandTerm(node,bindings,graph)}`;
 const boundCall=(callable:DemandArgument,args:SyntaxNode[],env:DemandBindings,active?:ReadonlySet<string>,call?:SyntaxNode)=>bindDemandCall(callable,args,env,graph,active,call);
 const value=(node:SyntaxNode,bindings:DemandBindings,caller?:ReadonlySet<string>)=>resolveDemandValue(node,bindings,graph,undefined,caller);
 const condition=(node:SyntaxNode,bindings:DemandBindings,role:'formation'|'invocation'|'capture'|'check',protectedUse?:SyntaxNode):Demand=>{
  const literal=value(node,bindings)?.node;
  const formula=options.condition?.(node,bindings)??(literal?.kind==='literal'&&literal.literalKind==='BOOLEAN'?(literal.value==='true'?truth:falsity):undefined);
  return {tag:'condition',condition:key(node,bindings),role,formula,site:site(node),protectedUse:protectedUse?site(protectedUse):undefined};
 };
 const observed=(node:SyntaxNode,bindings:DemandBindings,origin:string,observation:string):Demand=>{
  const symbol=graph.symbols.get(origin),term=options.term?.(node,bindings),revision=graph.sources.find(source=>source.source===symbol?.source)?.sourceSha256??graph.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===origin))?.revision;
  if(symbol?.category==='quantified'&&term&&(term.tag==='constant'||term.tag==='variable'))origin=term.origin;
  return {tag:'observe',origin,observation,term,relation:term&&revision?{revision,scope:symbol?.scope.id??site(node).scope}:undefined,site:site(node)};
 };
 const captures=(node:SyntaxNode,bindings:DemandBindings,active:Set<string>):Demand=>{
  const own=graph.callableScopes.get(node);if(!own)return none;
  const found=new Map<string,SyntaxNode>();
  const scan=(child:SyntaxNode)=>{
   if(child.kind==='reference'||child.kind==='identifier'){
    const r=graph.resolve(child);if(r.status==='resolved'){
     const s=r.access[0].symbol;let within=false;for(let scope:typeof s.scope|undefined=s.scope;scope;scope=scope.parent)if(scope===own){within=true;break;}
     if(!within&&['parameter','pattern','quantified','let'].includes(s.category))found.set(s.origin,child);
    }
   }
   for(const childNode of child.children??[])scan(childNode);
  };
  if(node.body)scan(node.body);if(node.contract)scan(node.contract);
  return collect([...found.values()].map(c=>body(c,bindings,active,'capture-validity')));
 };
 const delayedCall=(callable:DemandArgument,actuals:DemandArgument[],at:SyntaxNode,active:ReadonlySet<string>=callable.active??new Set()):DemandArgument=>({node:at,bindings:callable.bindings,application:{callable,arguments:actuals},active});
 const observeArgument=(argument:DemandArgument,active:Set<string>,requested:string):Demand=>{
  if(argument.active)active=new Set(argument.active);
  if(argument.application){
   const {callable,arguments:args}=argument.application,call:SyntaxNode={kind:'call',children:[callable.node,...args.map(a=>a.node)],span:argument.node.span};
   derivedSites.set(call,site(argument.node));derivedArguments.set(call,args);
   return body(call,callable.bindings,active,requested);
  }
  return body(argument.node,argument.bindings,active,argument.projection?`payload:${JSON.stringify({...argument.projection,observation:requested})}`:requested);
 };
 const listOrigin=standardOrigin('Collections','List'),listEmpty=`${listOrigin}::Empty`,listItem=`${listOrigin}::Item`;
 const listAuthority=typeof nativeInterfaceAuthority(standardOrigin('List','first'),graph.environment)!=='string';
 const listSpine='native-list-spine',listHead=(q:string)=>`native-list-head:${JSON.stringify(q)}`,listTail=(q:string)=>`native-list-tail:${JSON.stringify(q)}`;
 const listProjection=(q:string):{part:'head'|'tail';observation:string}|undefined=>{
  for(const part of ['head','tail'] as const)if(q.startsWith(`native-list-${part}:`))try{const observation=JSON.parse(q.slice(`native-list-${part}:`.length));if(typeof observation==='string')return {part,observation};}catch{return;}
  if(q.startsWith('payload:'))try{const p=JSON.parse(q.slice(8));if(p.constructor===listItem&&(p.index===0||p.index===1)&&typeof p.observation==='string')return {part:p.index===0?'head':'tail',observation:p.observation};}catch{return;}
  return;
 };
 type ListParts={tag:'empty'}|{tag:'item';head:DemandArgument;rest:DemandArgument};
 const callParts=(argument:DemandArgument):{callee:DemandArgument;arguments:DemandArgument[];origin?:string}|undefined=>{
  const resolved=argument.application?argument:resolveDemandValue(argument.node,argument.bindings,graph,undefined,argument.active);if(!resolved)return;
  const application=resolved.application;
  if(!application&&resolved.node.kind!=='call')return;
  const callee=application?.callable??{node:resolved.node.children![0],bindings:resolved.bindings,active:resolved.active};
  const args=application?.arguments??derivedArguments.get(resolved.node)??resolved.node.children!.slice(1).map(node=>({node,bindings:resolved.bindings,active:resolved.active}));
  const target=base(callee.node),reference=target.kind==='generic'?target.children?.[0]:target;
  const selected=reference?.kind==='reference'?graph.resolve(reference):undefined;
  return {callee,arguments:args,origin:selected?.status==='resolved'?selected.access[0].symbol.origin:undefined};
 };
 const listParts=(argument:DemandArgument,seen=new Set<SyntaxNode>()):ListParts|undefined=>{
  if(!listAuthority)return;
  if(seen.has(argument.node)&&!argument.application)return;
  const next=new Set(seen).add(argument.node),application=argument.application&&resolveDemandApplication(argument,graph);
  if(application)return listParts(application,next);
  const call=callParts(argument);if(!call)return;
  if(call.origin===listEmpty&&call.arguments.length===0)return {tag:'empty'};
  if(call.origin===listItem&&call.arguments.length===2)return {tag:'item',head:call.arguments[0],rest:call.arguments[1]};
  if(!call.origin||typeof nativeInterfaceAuthority(call.origin,graph.environment)==='string')return;
  if(call.origin===standardOrigin('List','map')&&call.arguments.length===2){
   const inner=listParts(call.arguments[1],next);if(!inner||inner.tag==='empty')return inner;
   return {tag:'item',head:delayedCall(call.arguments[0],[inner.head],argument.node,argument.active),rest:delayedCall(call.callee,[call.arguments[0],inner.rest],argument.node,argument.active)};
  }
  if(call.origin===standardOrigin('List','tail')&&call.arguments.length===1){const inner=listParts(call.arguments[0],next);return inner?.tag==='item'?listParts(inner.rest,next):undefined;}
  if(call.origin===standardOrigin('List','first')&&call.arguments.length===1){const inner=listParts(call.arguments[0],next);return inner?.tag==='item'?listParts(inner.head,next):undefined;}
  return;
 };
 const nativeDemand=(node:SyntaxNode,p:DemandProvider,actuals:DemandArgument[],formation:Demand,active:Set<string>,requested:string):Demand=>{
  const authority=nativeInterfaceAuthority(p.origin,graph.environment),selected=nativeProviders.get(p);
  if(typeof authority==='string'||!selected||authority.module.name!==selected.module||authority.binding.name!==selected.name)return unknown(node,typeof authority==='string'?authority:'Native observation interface has no independent admission');
  const signature=authority.binding.type;
  if(signature?.tag!=='callable'||signature.parameters.length!==actuals.length)return unknown(node,'Native observation interface argument arity mismatch');
  const argument=(i:number,q:string)=>observeArgument(actuals[i],active,q);
  const argumentKey=(a:DemandArgument):string=>a.application?JSON.stringify({call:demandTerm(a.application.callable.node,a.application.callable.bindings,graph),arguments:a.application.arguments.map(argumentKey)}):a.projection?JSON.stringify({payload:a.projection,of:demandTerm(a.node,a.bindings,graph)}):demandTerm(a.node,a.bindings,graph);
  const exactArguments=actuals.every(a=>a.bindings===actuals[0]?.bindings&&!a.projection&&!a.application);
  let checkedRequirement:Formula|undefined,requirementChecked=false;
  const nativeRequirement=()=>{if(!requirementChecked){checkedRequirement=exactArguments?options.nativeRequirement?.(node,actuals[0]?.bindings??new Map(),p.origin,requested):undefined;requirementChecked=true;}return checkedRequirement;};
  const retained=(args=actuals,q=requested):Demand=>{
   const terms=args.map(a=>!a.projection&&!a.application?options.term?.(a.node,a.bindings):undefined);
   const typed:Formula|undefined=terms.every((term):term is Term=>!!term)?{tag:'predicate',origin:`Use(${JSON.stringify([p.origin,q])})`,revision:p.revision!,scope:p.scope!,args:terms}:undefined;
   return {tag:'use',origin:p.origin,observation:q,arguments:args.map(argumentKey),kind:'latent',requirement:(args===actuals&&q===requested?nativeRequirement():undefined)??typed,terms:typed?.tag==='predicate'?typed.args:undefined,relation:{revision:p.revision!,scope:p.scope!},site:site(node),protectedUse:site(node)};
  };
  const nonempty=(a:DemandArgument,parts:ListParts|undefined):Demand=>{
   const identity=`constructor(${argumentKey(a)})=${listItem}`;
   const term=!a.application&&!a.projection?options.term?.(a.node,a.bindings):undefined,typed=term&&constructorObservationFormula(term,listItem,graph);
   return {tag:'condition',condition:identity,formula:parts?(parts.tag==='item'?truth:falsity):nativeRequirement()??typed??{tag:'atom',origin:identity},role:'invocation',site:{...site(node),scope:p.scope!},protectedUse:site(node)};
  };
  if(selected.module==='Dimensions'){
   const instantiated=nativeRequirement();
   const condition=(formula:Formula):Demand=>({tag:'condition',condition:`dimensional-requirements:${JSON.stringify([p.origin,requested,actuals.map(argumentKey)])}`,formula,role:'invocation',site:{...site(node),scope:p.scope!},protectedUse:site(node)});
   // The consumer checks the actual requested dimensional observation, including
   // required reads and callbacks. Constructing a lazy handle alone is insufficient.
   if(instantiated?.tag==='true')return formation;
   if(instantiated?.tag==='false')return collect([formation,condition(falsity)]);
   const symbolic=retained();if(symbolic.tag!=='use')return symbolic;
   const terms=symbolic.terms;
   const requirements=dimensionalSourceRequirements(selected.name).map((contract):Demand=>{
    const typed:Formula=terms?{
     tag:'predicate',origin:`DimensionalRequirements(${JSON.stringify([p.origin,requested,contract.role])})`,revision:p.revision!,scope:p.scope!,args:terms,
    }:{tag:'atom',origin:`DimensionalRequirements(${JSON.stringify([p.origin,p.revision,p.scope,requested,contract.role,symbolic.arguments])})`};
    const formula=(exactArguments?options.nativeRoleRequirement?.(node,actuals[0]?.bindings??new Map(),p.origin,requested,contract.role,typed):undefined)??typed;
    const runtimeRule=contract.role==='unique-correspondence'?'15.3.1:correspondence':['joint-membership','component-membership'].includes(contract.role)?'15.3.1:membership':undefined;
    return {tag:'condition',condition:formulaKey(typed),formula,role:'invocation',governing:{interface:p.origin,clause:contract.clause,role:contract.role,classification:'static-required',...(runtimeRule?{runtimeRule}:{} )},site:{...site(node),scope:p.scope!},protectedUse:site(node)};
   });
   // Each condition keeps its own controlling rule. A finite membership
   // certificate cannot discharge unrelated descriptor or callback conditions.
   const invocation:Demand={...symbolic,requirement:truth};
   // These families retain the exact domains symbolically. Their membership and
   // coverage are supplied by the admitted dimensional interface, never guessed
   // from a rectangular envelope, samples or a storage enumeration.
   const callbackFamilies=():Demand[]=>{
    if(!terms||!['complete','value'].includes(requested))return [];
    const types=new Map(graph.callSubstitutions.get(node)??[]);
    const lexicalTypes=new Map(actuals.flatMap(a=>[...a.bindings].flatMap(([origin,argument])=>argument.type?[[origin,argument.type] as const]:[])));
    for(const [origin,type] of types)types.set(origin,substitute(type,lexicalTypes));
    const description=substitute(signature,types);if(description.tag!=='callable')return [];
    const callback=(index:number,args:Term[],resultObservation='complete'):Demand|undefined=>{
     const actual=actuals[index],type=description.parameters[index],callableTerm=terms[index];
     if(!actual||type?.tag!=='callable'||!callableTerm||type.parameters.length!==args.length||type.parameters.some((parameter,i)=>termKey(parameter)!==args[i].type))return;
     const resolved=resolveDemandValue(actual.node,actual.bindings,graph),reference=resolved?.node.kind==='reference'?graph.resolve(resolved.node):undefined;
     const origin=reference?.status==='resolved'?reference.access[0].symbol.origin:graph.declarations.get(resolved?.node??actual.node)?.origin??graph.callableScopes.get(resolved?.node??actual.node)?.id??`callable-value:${argumentKey(actual)}`;
     const requirement:Formula={tag:'predicate',origin:`Use(${JSON.stringify([origin,resultObservation,[]])})`,revision:p.revision!,scope:p.scope!,args:[callableTerm,...args]};
     return {tag:'use',origin,observation:resultObservation,arguments:args.map(t=>JSON.stringify(t)),kind:'latent',requirement,terms:[callableTerm,...args],relation:{revision:p.revision!,scope:p.scope!},site:site(node),protectedUse:site(node)};
    };
    const coordinateType=(type:TypeTerm|undefined):string|undefined=>type&&type.tag==='apply'&&type.head.tag==='atom'&&type.head.origin===standardOrigin('Dimensions','Coordinate')?termKey(type):undefined;
    const variable=(role:string,type:string):VariableTerm=>({tag:'variable',origin:`pollyaxis.demand::${p.origin}:${site(node).scope}:${node.span.start}:${node.span.end}:${role}`,type,scope:site(node).scope});
    const family=(binder:VariableTerm,domainTerm:Term,role:string,body:Demand):Demand=>{
     const reference:DomainReference={origin:`${p.origin}::${role}`,revision:p.revision!,scope:p.scope!,elementType:binder.type,term:domainTerm};
     return {tag:'forall',binder:binder.origin,domain:JSON.stringify([reference.origin,domainTerm]),variable:binder,reference,body,site:site(node)};
    };
    const element=(value:Term,coordinate:Term,type:string):Term=>({tag:'application',origin:standardOrigin('Dimensions','at'),revision:p.revision!,scope:p.scope!,type,args:[value,coordinate]});
    const guarded=(formula:Formula,body:Demand):Demand=>({tag:'or',exhaustiveChoice:true,items:[
     {tag:'guard',condition:formulaKey(formula),formula,when:true,body,site:site(node),protectedUse:site(node)},
     {tag:'guard',condition:formulaKey(formula),formula,when:false,body:none,site:site(node),protectedUse:site(node)},
    ]});
    if(selected.name==='generate'){
     const type=description.parameters[1],coord=type?.tag==='callable'?coordinateType(type.parameters[0]):undefined;if(!coord)return [];
     const q=variable('coordinate',coord),use=callback(1,[q]);return use?[family(q,terms[0],'complete-coordinate-domain',use)]:[];
    }
    if(selected.name==='map'){
     const valueType=description.parameters[1],f=description.parameters[0];if(valueType?.tag!=='apply'||f?.tag!=='callable')return [];
     const structure=valueType.arguments[0],q=variable('coordinate',`@${standardOrigin('Dimensions','Coordinate')}<${termKey(structure)}>`),use=callback(0,[element(terms[1],q,termKey(f.parameters[0]))]);
     return use?[family(q,terms[1],'exact-value-coordinate-domain',use)]:[];
    }
    if(selected.name==='lift'){
     const f=description.parameters[2],left=f?.tag==='callable'?coordinateType(f.parameters[0]):undefined,right=f?.tag==='callable'?coordinateType(f.parameters[2]):undefined;if(!left||!right||f.tag!=='callable')return [];
     const q=variable('source-coordinate',left),e=variable('extra-coordinate',right),use=callback(2,[q,element(terms[0],q,termKey(f.parameters[1])),e]);
     return use?[family(q,terms[0],'exact-value-coordinate-domain',family(e,terms[1],'complete-coordinate-domain',use))]:[];
    }
    if(selected.name==='extend'||selected.name==='fill'){
     const index=selected.name==='extend'?3:1,f=description.parameters[index],coord=f?.tag==='callable'?coordinateType(f.parameters[0]):undefined;if(!coord)return [];
     const q=variable('target-coordinate',coord),use=callback(index,[q]);if(!use)return [];
     const predicate:Formula={tag:'predicate',origin:selected.name==='extend'?'pollyaxis.dimensions::OutsideEmbeddingImage':'pollyaxis.dimensions::EstablishedAbsent',revision:p.revision!,scope:p.scope!,args:selected.name==='extend'?[terms[0],terms[1],terms[2],q]:[terms[0],q]};
     return [family(q,terms[selected.name==='extend'?1:0],selected.name==='extend'?'complete-coordinate-domain':'exact-aligned-coordinate-domain',guarded(predicate,use))];
    }
    return [];
   };
   return collect([formation,...requirements,...(instantiated?[condition(instantiated)]:[]),invocation,...callbackFamilies()]);
  }
  if(selected.module!=='List'){
   const instantiated=nativeRequirement();
   if(selected.module==='FiniteSet'||selected.module==='FiniteMap'){
    if(instantiated)return collect([formation,...actuals.map((_,i)=>argument(i,'complete')),{tag:'condition',condition:`native-requirements:${p.origin}(${actuals.map(argumentKey).join(',')})`,formula:instantiated,role:'invocation',site:{...site(node),scope:p.scope!},protectedUse:site(node)}]);
    const symbolic=retained();if(symbolic.tag!=='use')return symbolic;
    const requirement:Formula=symbolic.terms?{tag:'predicate',origin:`NativeRequirements(${p.origin})`,revision:p.revision!,scope:p.scope!,args:symbolic.terms}:{tag:'atom',origin:`NativeRequirements(${JSON.stringify([p.origin,symbolic.arguments])})`};
    return collect([formation,{...symbolic,requirement}]);
   }
   // J.3 fixes the operation on admitted values. It supplies no theorem that a
   // complete-input calculation is equivalent on unspecified partial inputs.
   if(instantiated?.tag==='true')return collect([formation,...actuals.map((_,i)=>argument(i,'complete'))]);
   const symbolic=retained();return collect([formation,symbolic.tag==='use'?{...symbolic,requirement:truth}:symbolic]);
  }
  if(selected.name==='length')return collect([formation,argument(0,listSpine)]);
  if(selected.name==='first'||selected.name==='tail'){
   const parts=listParts(actuals[0]);return collect([formation,argument(0,'constructor-tag'),nonempty(actuals[0],parts),...(parts?.tag==='empty'?[]:[argument(0,selected.name==='first'?listHead(requested):listTail(requested))])]);
  }
  if(selected.name==='headOption'){
   const parts=listParts(actuals[0]),tag=argument(0,'constructor-tag');
   if(parts?.tag==='empty'||requested==='constructor-tag')return collect([formation,tag]);
   let q=requested==='complete'?'complete':undefined;
   if(requested.startsWith('payload:'))try{const payload=JSON.parse(requested.slice(8));if(payload.constructor===`${standardOrigin('Core','Option')}::Some`&&payload.index===0&&typeof payload.observation==='string')q=payload.observation;}catch{return unknown(node,'Malformed native Option payload observation');}
   if(!q)return collect([formation,retained()]);
   const head=argument(0,listHead(q));if(parts?.tag==='item')return collect([formation,tag,head]);
   const identity=`constructor(${argumentKey(actuals[0])})=${listItem}`,term=options.term?.(actuals[0].node,actuals[0].bindings),formula:Formula=(term&&constructorObservationFormula(term,listItem,graph))??{tag:'atom',origin:identity};
   return collect([formation,tag,{tag:'or',exhaustiveChoice:true,items:[{tag:'guard',condition:identity,formula,when:true,body:head,site:site(node),protectedUse:site(node)},{tag:'guard',condition:identity,formula,when:false,body:none,site:site(node),protectedUse:site(node)}]}]);
  }
  if(selected.name==='map'){
   const mapped=(list:DemandArgument,q:string,visited=new Set<DemandArgument>()):Demand=>{
    if(visited.has(list))return retained([actuals[0],list],q);
    if(q==='constructor-tag'||q===listSpine)return observeArgument(list,active,q);
    const parts=listParts(list),projection=listProjection(q);if(!parts)return retained(list===actuals[1]?actuals:[actuals[0],list],q);
    const tag=observeArgument(list,active,'constructor-tag');
    if(parts.tag==='empty')return q==='complete'?tag:collect([tag,nonempty(list,parts)]);
    if(projection?.part==='head')return collect([tag,observeArgument(delayedCall(actuals[0],[parts.head],node,active),active,projection.observation)]);
    if(projection?.part==='tail')return collect([tag,mapped(parts.rest,projection.observation,new Set(visited).add(list))]);
    if(q==='complete')return collect([tag,observeArgument(delayedCall(actuals[0],[parts.head],node,active),active,'complete'),mapped(parts.rest,'complete',new Set(visited).add(list))]);
    return retained([actuals[0],list],q);
   };
   return collect([formation,mapped(actuals[1],requested)]);
  }
  if(selected.name==='foldLeft'){
   const folded=(list:DemandArgument,accumulator:DemandArgument,visited=new Set<DemandArgument>()):Demand=>{
    if(visited.has(list))return retained([actuals[0],accumulator,list]);
    const parts=listParts(list);if(!parts)return retained(list===actuals[2]&&accumulator===actuals[1]?actuals:[actuals[0],accumulator,list]);
    const tag=observeArgument(list,active,'constructor-tag');
    return collect([tag,parts.tag==='empty'?observeArgument(accumulator,active,requested):folded(parts.rest,delayedCall(actuals[0],[accumulator,parts.head],node,active),new Set(visited).add(list))]);
   };
   return collect([formation,folded(actuals[2],actuals[1])]);
  }
  return unknown(node,'No admitted native List observation equation');
 };
 const providerDemand=(node:SyntaxNode,origin:string,p:DemandProvider,actuals:DemandArgument[],formation:Demand,active:Set<string>,requested:string):Demand=>{
  if(nativeProviders.has(p))return nativeDemand(node,p,actuals,formation,active,requested);
  const args=actuals.map(a=>a.node),argumentTerms=()=>actuals.map(a=>demandTerm(a.node,a.bindings,graph));
  const argumentDemand=(i:number,q:string)=>actuals[i]?observeArgument(actuals[i],active,q):unknown(node,'Invocation requests a missing argument');
  const declaration=graph.symbols.get(origin)?.node;
  if(p.providerEntry!==undefined&&declaration?.value!==p.providerEntry)return unknown(node,'Provider entry does not match its source declaration');
  const imported=graph.symbols.get(origin),module=imported?.external&&graph.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===origin));
  if(module&&(p.revision!==undefined&&p.revision!==module.revision||p.scope!==undefined&&p.scope!==imported!.scope.id))return unknown(node,'Provider scope or revision does not match its admitted imported declaration');
    if(p.parameters&&(new Set(p.parameters).size!==p.parameters.length||p.parameters.length!==args.length))return unknown(node,'Provider parameter identities do not match the actual invocation');
    const substitutions=new Map<string,Term>();
    for(const [i,formal] of (p.parameters??[]).entries()){const term=actuals[i]&&options.term?.(actuals[i].node,actuals[i].bindings);if(term)substitutions.set(formal,term);}
    const instantiateFormula=(formula:Formula,env:ReadonlyMap<string,Term>=substitutions):Formula|undefined=>{
     if(validateFormula(formula))return;
     if([...freeVariables(formula)].some(v=>p.parameters?.includes(v)&&!env.has(v)))return;
     try{return substituteFormula(formula,env);}catch(error){if(error instanceof SubstitutionError)return;throw error;}
    };
    const formalIndex=(identity:string)=>providerFormalIndex(p,identity);
    const instantiateIdentity=(identity:string,env:ReadonlyMap<string,Term>):string=>{
     const direct=formalIndex(identity);if(direct>=0)return demandTerm(actuals[direct].node,actuals[direct].bindings,graph);
     let encoded:unknown;try{encoded=JSON.parse(identity);}catch(error){if(error instanceof SyntaxError)return identity;throw error;}
      const replace=(part:unknown):unknown=>{
       if(Array.isArray(part))return part.map(replace);
       if(!part||typeof part!=='object')return part;
       const object=part as Record<string,unknown>,origin=formalObject(part),index=origin?(p.parameters?.indexOf(origin)??-1):-1;
       if(index>=0)return JSON.parse(demandTerm(actuals[index].node,actuals[index].bindings,graph));
       if(origin&&env.has(origin)){const term=env.get(origin)!;if(object.tag)return term;if(term.tag==='variable'||term.tag==='constant')return {...object,origin:term.origin};return term;}
       return Object.fromEntries(Object.entries(object).map(([name,value])=>[name,replace(value)]));
      };
      return JSON.stringify(replace(encoded));
    };
    const instantiate=(d:Demand,env:ReadonlyMap<string,Term>=substitutions):Demand=>{
     if(d.tag==='observe'&&formalIndex(d.origin)>=0){
      const index=formalIndex(d.origin);
      if(d.term&&(d.term.tag!=='variable'||d.term.origin!==p.parameters?.[index]))return unknown(node,'Observation term differs from the provider formal identity');
      return args[index]?argumentDemand(index,d.observation):unknown(node,'Provider equation requests a missing argument');
     }
     if(d.tag==='observe'&&d.term){try{return {...d,term:substituteTerm(d.term,env)};}catch(error){if(error instanceof SubstitutionError)return unknown(node,'Provider observation has no checked typed argument substitution');throw error;}}
     // Provider families retain their complete disjunction. Source exhaustiveness
     // metadata cannot replace the provider's independently admitted route law.
     if(d.tag==='and'||d.tag==='or')return {...d,exhaustiveChoice:undefined,items:d.items.map(x=>instantiate(x,env))};
     if(d.tag==='condition'||d.tag==='guard'){
      const formula=d.formula&&instantiateFormula(d.formula,env);if(d.formula&&!formula)return unknown(node,'Provider condition has no checked typed argument substitution');
      const conditioned={...d,formula,condition:`${d.condition}(${argumentTerms().join(',')})`,protectedUse:site(node)};
      return d.tag==='guard'?{...conditioned,tag:'guard',when:d.when,test:d.test?{...d.test,subject:instantiateIdentity(d.test.subject,env)}:undefined,body:instantiate(d.body,env)}:conditioned as Demand;
     }
     if(d.tag==='use'){
      const requirement=d.requirement&&instantiateFormula(d.requirement,env);if(d.requirement&&!requirement)return unknown(node,'Provider invocation has no checked typed requirement substitution');
      let terms:Term[]|undefined;try{terms=d.terms?.map(term=>substituteTerm(term,env));}catch(error){if(error instanceof SubstitutionError)return unknown(node,'Provider invocation has no checked typed observation substitution');throw error;}
      const callableIndex=p.parameters?.indexOf(d.origin)??-1,indices=d.arguments.map(formalIndex);
      if(callableIndex>=0&&actuals[callableIndex].node.kind!=='parameter'&&indices.every(index=>index>=0)){
       const invocation=observeArgument(delayedCall(actuals[callableIndex],indices.map(index=>actuals[index]),node,active),active,d.observation);
       return requirement?collect([{tag:'condition',condition:`provider-use:${d.origin}`,role:'invocation',formula:requirement,site:d.site??site(node),protectedUse:site(node)},invocation]):invocation;
      }
      let origin=d.origin;
      if(callableIndex>=0){const actual=actuals[callableIndex],resolved=resolveDemandValue(actual.node,actual.bindings,graph),reference=resolved?.node.kind==='reference'?graph.resolve(resolved.node):undefined;origin=reference?.status==='resolved'?reference.access[0].symbol.origin:graph.declarations.get(resolved?.node??actual.node)?.origin??graph.callableScopes.get(resolved?.node??actual.node)?.id??`callable-value:${demandTerm(actual.node,actual.bindings,graph)}`;}
      return {...d,origin,arguments:d.arguments.map(argument=>instantiateIdentity(argument,env)),genericArguments:d.genericArguments?.map(argument=>instantiateIdentity(argument,env)),requirement,terms,protectedUse:site(node)};
     }
     if(d.tag==='forall'||d.tag==='exists'){
      if(!d.variable||!d.reference||p.parameters?.includes(d.binder))return unknown(node,'Symbolic provider family has no independent exact binder and domain');
      let replaced:Formula;try{replaced=substituteFormula({tag:d.tag,binder:d.variable,domain:d.reference,body:{tag:'member',term:d.variable,domain:d.reference}},env);}catch(error){if(error instanceof SubstitutionError)return unknown(node,'Provider family has no checked typed domain substitution');throw error;}
      if(replaced.tag!=='forall'&&replaced.tag!=='exists')return unknown(node,'Provider family substitution lost its quantifier');
      const inner=new Map(env);inner.delete(d.binder);if(replaced.binder.origin!==d.binder)inner.set(d.binder,replaced.binder);
      return {...d,binder:replaced.binder.origin,variable:replaced.binder,reference:replaced.domain,body:instantiate(d.body,inner)};
     }
     return d;
    };
    if(p.equations&&Object.hasOwn(p.equations,requested)){
     const error=validateDemand(p.equations[requested]);return error?unknown(node,error):collect([formation,instantiate(p.equations[requested])]);
    }
    const routes=p.routes.filter(route=>route.resultObservation===requested);
    const routeCondition=(x:string|Formula,role:'formation'|'invocation',scope:string):Demand=>{
     const identity=typeof x==='string'?`${origin}@${scope}:${x}(${argumentTerms().join(',')})`:`${origin}@${scope}:${formulaKey(x)}`;
     const formula=typeof x==='string'?{tag:'atom' as const,origin:identity}:instantiateFormula(x);
     return formula?{tag:'condition',condition:identity,formula,role,site:{...site(node),scope},protectedUse:site(node)}:unknown(node,'Provider condition has no checked typed argument substitution');
    };
    return collect([formation,alternatives(routes.map(route=>{
     if(route.sourceOrigin!==p.origin)return unknown(node,'Provider route belongs to another declaration origin');
     if(p.scope&&route.scope&&route.scope!==p.scope)return unknown(node,'Provider route scope does not match its admitted interface');
     const scope=route.scope??p.scope??site(node).scope;
     const request=(q:{argument:number;observation:string}):Demand=>Number.isSafeInteger(q.argument)&&q.argument>=0&&args[q.argument]?argumentDemand(q.argument,q.observation):unknown(node,'Provider requests a missing argument');
     const result=collect([...(route.preconditions??[]).map(x=>routeCondition(x,'invocation',scope)),...route.requires.map(request)]);
     const guardCondition=route.guard===undefined?undefined:routeCondition(route.guard,'formation',scope);
     const guard=guardCondition===undefined?result:guardCondition.tag==='condition'?{tag:'guard' as const,condition:guardCondition.condition,formula:guardCondition.formula,when:true,body:result,site:{...site(node),scope},protectedUse:site(node)}:guardCondition;
     return collect([...(route.formation??[]).map(x=>routeCondition(x,'formation',scope)),...(route.guardRequests??[]).map(request),guard]);
    }))]);
 };
 // A pure actual stored in a closure is a lexical environment, not a request
 // for its value. Only activated operation calls need completion before escape.
 // Keep choice and check syntax intact whenever it controls such an operation.
 const captureContainsOperation=(raw:SyntaxNode,env:DemandBindings,seen=new Set<SyntaxNode>()):boolean=>{
  const {node,bindings}=resolveDemandArgument(raw,env,graph);
  if(seen.has(node)||['fn','predicate','lambda','operation','operator-declaration','callable-descriptor'].includes(node.kind))return false;
  const next=new Set(seen).add(node);
  if(node.kind==='reference'||node.kind==='identifier'){
   const r=graph.resolve(node),symbol=r.status==='resolved'?r.access[0].symbol:undefined;
   return symbol?.category==='let'&&!!symbol.node?.body&&captureContainsOperation(symbol.node.body,bindings,next);
  }
  if(node.kind==='call'&&node.children?.[0]){
   const type=options.descriptor?.(node.children[0],bindings),target=value(node.children[0],bindings)?.node;
   if(type?.tag==='callable'&&type.category==='operation'||target?.kind==='operation'||options.operationCapture?.(node,bindings))return true;
  }
  return (node.children??[]).some(part=>captureContainsOperation(part,bindings,next));
 };
 const body=(node:SyntaxNode,bindings:DemandBindings=new Map(),active=new Set<string>(),requested=observation):Demand=>{
  const resolved=resolveDemandArgument(node,bindings,graph);({node,bindings}=resolved);
  if(resolved.active)active=new Set(resolved.active);
  if(resolved.type)return none;
  if(resolved.application)return observeArgument(resolved,active,requested);
  if(resolved.projection)return body(node,bindings,active,`payload:${JSON.stringify({...resolved.projection,observation:requested})}`);
  if(node.kind==='literal')return none;
  if(node.kind==='parameter'){
   const symbol=graph.declarations.get(node);return symbol?observed(node,bindings,symbol.origin,requested):unknown(node,'Formal parameter has no declaration origin');
  }
  if(node.kind==='external'){
   const symbol=graph.declarations.get(node),origin=symbol?.origin;
   if(!origin||node.category==='type')return unknown(node,'External declaration has no callable origin');
   if(conflicts.has(origin))return unknown(node,'More than one provider demand interface supplies the same origin');
   const actuals=(node.parameters??[]).map(parameter=>({node:parameter,bindings,active}));
   const p=provider.get(origin);return p?providerDemand(node,origin,p,actuals,none,active,requested):{tag:'use',origin,observation:requested,arguments:actuals.map(a=>demandTerm(a.node,a.bindings,graph)),kind:'provider',site:site(node),protectedUse:site(node)};
  }
  if(node.kind==='reference'||node.kind==='identifier'){
   const r=graph.resolve(node);if(r.status!=='resolved')return unknown(node,'Reference has no single admitted declaration origin');
   const s=r.access[0].symbol;
   if(s.category==='parameter'||s.category==='pattern'||s.category==='quantified')return observed(node,bindings,s.origin,requested);
   if(['fn','predicate','operation','operator-declaration','proof','constructor'].includes(s.category))return s.node?captures(s.node,bindings,active):none;
   if(s.category==='let'&&s.node?.body){if(active.has(s.origin)){
    const interpretation=options.recursiveObservation?.(node,bindings,s.origin,requested,[]);
    return interpretation?{tag:'use',origin:s.origin,observation:requested,arguments:[],terms:[],kind:'latent',requirement:interpretation.requirement,relation:interpretation.relation,site:site(node),protectedUse:site(node)}:unknown(node,'Cyclic value needs its admitted recursion observation interpretation');
   }return body(s.node.body,bindings,new Set(active).add(s.origin),requested);}
   return observed(node,bindings,s.origin,requested);
  }
  if(node.kind==='lambda')return captures(node,bindings,active);
  if(node.kind==='callable-descriptor')return none;
  if(requested==='capture-validity'){
   const activated=captureContainsOperation(node,bindings);
   const callee=node.kind==='call'&&node.children?.[0],type=callee&&options.descriptor?.(callee,bindings);
   const operation=callee&&(type&&type.tag==='callable'&&type.category==='operation'||value(callee,bindings)?.node.kind==='operation'||options.operationCapture?.(node,bindings));
   if(operation){
    if(!options.operationCapture?.(node,bindings))return unknown(node,'Captured operation lacks its original effect authority');
    // A declared operation can return an incompletely observed product. For an
    // external or formal operation use its declared completion observation.
    if(value(callee,bindings)?.node.kind!=='operation')return body(node,bindings,active,'complete');
   }else if(!activated||!['if','match','local'].includes(node.kind)){
    // Delayed pure calls preserve lexical dependencies without requesting a
    // result, discharging their conditions, or invoking nested pure providers.
    return collect((node.children??[]).filter(c=>!['parameter','pattern-bindings','callable-descriptor'].includes(c.kind)).map(c=>body(c,bindings,active,'capture-validity')));
   }
  }
  if(node.kind==='field'){
   const owner=node.children?.[0];return owner?body(owner,bindings,active,`field:${node.name}:${requested}`):unknown(node,'Missing field owner');
  }
  if(node.kind==='record-expression'){
   if(requested.startsWith('field:')){
    const field=requested.split(':')[1];const inits=(node.children??[]).flatMap(c=>c.kind==='field-initialisers'?c.children??[]:[]);
    const match=inits.find(c=>c.name===field);return match?.body?body(match.body,bindings,active,requested.split(':').slice(2).join(':')||'complete'):unknown(node,'Selected record field is absent');
   }
   const inits=(node.children??[]).flatMap(c=>c.kind==='field-initialisers'?c.children??[]:[]);
   return collect(inits.map(c=>c.body?body(c.body,bindings,active,requested==='complete'?'complete':requested):unknown(c,'Missing record field')));
  }
  if(node.kind==='if'){
   const [condition,yes,no]=node.children??[];if(!condition||!yes||!no)return unknown(node,'Incomplete conditional');
   const test=body(condition,bindings,active,'Boolean'),literal=value(condition,bindings)?.node??base(condition);
   if(literal.kind==='literal'&&literal.literalKind==='BOOLEAN')return collect([test,body(literal.value==='true'?yes:no,bindings,active,requested)]);
   const formula=options.condition?.(condition,bindings)??{tag:'atom' as const,origin:key(condition,bindings)};
   if(formula.tag==='true'||formula.tag==='false')return collect([test,body(formula.tag==='true'?yes:no,bindings,active,requested)]);
   return collect([test,{tag:'or',exhaustiveChoice:true,items:[{tag:'guard',condition:key(condition,bindings),formula,when:true,body:body(yes,bindings,active,requested),site:site(condition),protectedUse:site(node)},{tag:'guard',condition:key(condition,bindings),formula,when:false,body:body(no,bindings,active,requested),site:site(condition),protectedUse:site(node)}]}]);
  }
  if(node.kind==='call'){
   const [callee,...args]=node.children??[];if(!callee)return unknown(node,'Missing callable');
   const actuals:DemandArgument[]=derivedArguments.get(node)??args.map(argument=>({node:argument,bindings,active}));
   const argumentTerms=()=>actuals.map(a=>demandTerm(a.node,a.bindings,graph));
   const argumentDemand=(i:number,q:string)=>actuals[i]?observeArgument(actuals[i],active,q):unknown(node,'Invocation requests a missing argument');
   const target=base(callee),callable=value(target,bindings,active);
   const targetReference=target.kind==='generic'?target.children?.[0]:target;
   const r=targetReference?.kind==='reference'?graph.resolve(targetReference):undefined;
   const actualReference=callable?.node.kind==='reference'?graph.resolve(callable.node):undefined;
   const s=actualReference?.status==='resolved'?actualReference.access[0].symbol:r?.status==='resolved'?r.access[0].symbol:undefined;
   let formation=body(callee,bindings,active,'callable');
   if(callable&&!callable.projection&&(callable.node.kind==='if'||callable.node.kind==='match')){
    const invoke=(selected:SyntaxNode):SyntaxNode=>{
     const call:SyntaxNode={kind:'call',children:[selected,...args],span:node.span};derivedSites.set(call,site(node));derivedArguments.set(call,actuals);return call;
    };
    const choice=callable.node;
    const children=choice.kind==='if'?choice.children!.map((child,i)=>i?invoke(child):child):choice.children!.map((child,i)=>{
     if(!i)return child;const arm={...child,children:child.children!.map((part,j)=>j===child.children!.length-1?invoke(part):part)};derivedSites.set(arm,site(child));return arm;
    });
    const distributed={...choice,children};derivedSites.set(distributed,site(choice));
    return collect([formation,body(distributed,callable.bindings,active,requested)]);
   }
   if(s?.category==='constructor'){
    if(requested==='constructor-tag')return formation;
    if(s.owner===listOrigin&&listAuthority){
     const projection=listProjection(requested);
     if(requested===listSpine)return s.origin===listEmpty?formation:s.origin===listItem?collect([formation,argumentDemand(1,listSpine)]):unknown(node,'Unknown admitted List constructor');
     if(projection){
      if(s.origin===listItem)return collect([formation,argumentDemand(projection.part==='head'?0:1,projection.observation)]);
      if(s.origin===listEmpty)return {tag:'condition',condition:`constructor(${demandTerm(node,bindings,graph)})=${listItem}`,formula:falsity,role:'invocation',site:site(node),protectedUse:site(node)};
     }
    }
    if(requested.startsWith('payload:')){
     let p:{constructor:string;index:number;observation:string};try{p=JSON.parse(requested.slice(8));}catch(error){if(error instanceof SyntaxError)return unknown(node,'Malformed constructor payload observation');throw error;}
     return p&&p.constructor===s.origin&&Number.isSafeInteger(p.index)&&p.index>=0&&typeof p.observation==='string'&&args[p.index]?collect([formation,argumentDemand(p.index,p.observation)]):unknown(node,'Constructor payload observation does not match its origin or arity');
    }
    return collect([formation,...args.map((_,i)=>argumentDemand(i,requested))]);
   }
   if(callable?.node.body&&(['fn','predicate','lambda','operator-declaration'].includes(callable.node.kind)||callable.node.kind==='operation'&&options.operationCapture?.(node,bindings))){
    const origin=graph.declarations.get(callable.node)?.origin??graph.callableScopes.get(callable.node)?.id;
    if(!origin)return unknown(node,'Callable has no retained lexical origin');
    const interpreted=options.recursiveObservation?.(node,bindings,origin,requested,actuals);
    const interpretedUse=(interpretation:RecursiveDemandInterface):Demand=>{
     const terms=actuals.map(a=>options.term?.(a.node,a.bindings));
     return collect([...interpretation.arguments.map(a=>argumentDemand(a.argument,a.observation)),{tag:'use',origin,observation:requested,arguments:argumentTerms(),...(terms.every((term):term is Term=>!!term)?{terms}:{}),kind:'latent',requirement:interpretation.requirement,relation:interpretation.relation,site:site(node),protectedUse:site(node)}]);
    };
    if(active.has(origin)){
     if(interpreted)return collect([formation,interpretedUse(interpreted)]);
     return collect([formation,{tag:'use',origin,observation:requested,arguments:argumentTerms(),kind:'recursive',site:site(node),protectedUse:site(node)}]);
    }
    const next=boundCall(callable,args,bindings,active,node);if(!next)return unknown(node,'Call arity does not match the declared demand interface');
    const lexical=new Map(next);for(const [i,parameter] of (callable.node.parameters??[]).entries())lexical.set(graph.declarations.get(parameter)!.origin,actuals[i]);
    const visited=new Set(active).add(origin);
    const conditions=[...(callable.node.children?.find(c=>c.kind==='applicability-clause')?.children??[]),...(callable.node.contract?.children??[])].map(c=>collect([body(c,lexical,visited,'proposition'),condition(c,lexical,'invocation',node)]));
    if(interpreted?.replaceBody)return collect([formation,...conditions,interpretedUse(interpreted)]);
    return collect([formation,...conditions,body(callable.node.body,lexical,visited,requested)]);
   }
   // A recursive value coordinate yields a callable, not a provider or a
   // recursive application. Follow exact let aliases through the creation
   // demand. Invocation has its own caller condition and argument observations.
   if(s?.category==='let'&&formation.tag==='use'&&formation.kind==='latent'&&formation.observation==='callable'&&formation.relation){
    const callableTerm=options.term?.(callee,bindings),terms=actuals.map(a=>!a.projection&&!a.application?options.term?.(a.node,a.bindings):undefined);
    const {scope,revision}=formation.relation,origin='callable-value:'+JSON.stringify([formation.origin,revision,scope]);
    const requirement:Formula|undefined=callableTerm&&terms.every((term):term is Term=>!!term)?{tag:'predicate',origin:'Use('+JSON.stringify([origin,requested,[]])+')',revision,scope,args:[callableTerm,...terms]}:undefined;
    return collect([formation,...actuals.map((_,index)=>argumentDemand(index,'complete')),{tag:'use',origin,observation:requested,kind:'latent',arguments:argumentTerms(),requirement,terms:requirement?.args,relation:{revision,scope},site:site(node),protectedUse:site(node)}]);
   }
   const symbolic=callable&&(['field','call','index'].includes(callable.node.kind)||!!callable.projection||!!callable.application);
   const projected=callable?.projection?`callable-value:${JSON.stringify({projection:callable.projection,of:demandTerm(callable.node,callable.bindings,graph)})}`:undefined;
   const origin=projected??s?.origin??(symbolic?`callable-value:${demandTerm(callable.node,callable.bindings,graph)}`:undefined);
   if(!origin)return unknown(node,'Callable origin or closure demand has not been established');
   const annotation=s?.node?.annotation&&base(s.node.annotation);
   const header=s?.node&&['external','operation'].includes(s.node.kind)?s.node:annotation?.kind==='callable-descriptor'?annotation:undefined;
   if(header?.contract){
    const instantiated=bindDemandCall({node:header,bindings:callable?.bindings??bindings},args,bindings,graph,active,node);
    if(!instantiated)return unknown(node,'Callable contract binder arity does not match the invocation');
    const lexical=new Map(instantiated);for(const [i,parameter] of (header.parameters??[]).entries()){const declaration=graph.declarations.get(parameter);if(declaration)lexical.set(declaration.origin,actuals[i]);}
    formation=collect([formation,...header.contract.children!.map(c=>collect([body(c,lexical,active,'proposition'),condition(c,lexical,'invocation',node)]))]);
   }
   if(conflicts.has(origin))return unknown(node,'More than one provider demand interface supplies the same origin');
   const p=provider.get(origin);if(p)return providerDemand(node,origin,p,actuals,formation,active,requested);
   if(s?.category==='quantified'){
    const condition=options.quantifiedCall?.(node,bindings,origin);
    if(condition)return collect([formation,...actuals.map((_,index)=>argumentDemand(index,'complete')),{tag:'condition',condition:formulaKey(condition),formula:condition,role:'invocation',site:site(node),protectedUse:site(node)}]);
   }
   const kind=s&&['parameter','pattern','field','quantified'].includes(s.category)||symbolic?'latent':'provider';
   const genericArguments=target.kind==='generic'?target.children?.slice(1).map(a=>demandTerm(a,bindings,graph)):undefined;
   const terms=actuals.map(a=>!a.projection&&!a.application?options.term?.(a.node,a.bindings):undefined),callableTerm=options.term?.(callee,bindings);
   const source=graph.sources.find(source=>source.source===(s?.source??site(node).source)),revision=source?.sourceSha256??graph.environment.modules.find(module=>module.bindings.some(binding=>binding.origin===origin))?.revision;
   const requirement:Formula|undefined=terms.every((term):term is Term=>!!term)&&revision?{tag:'predicate',origin:`Use(${JSON.stringify([origin,requested,genericArguments??[]])})`,revision,scope:s?.scope.id??site(node).scope,args:[...(callableTerm?[callableTerm]:[]),...terms]}:undefined;
   return collect([formation,{tag:'use',origin,observation:requested,arguments:argumentTerms(),genericArguments,kind,requirement,terms:requirement?.tag==='predicate'?requirement.args:undefined,relation:requirement?.tag==='predicate'?{revision:requirement.revision,scope:requirement.scope}:undefined,site:site(node),protectedUse:site(node)}]);
  }
  if(node.kind==='operator-chain'){
   const operators=(node.children??[]).filter(c=>c.kind==='operator');
   if(operators.every(c=>['not','and','or','implies'].includes(c.value??'')))return collect((node.children??[]).filter(c=>c.kind!=='operator').map(c=>body(c,bindings,active,'Boolean')));
   return unknown(node,'Symbolic operator observation contract has not been checked');
  }
  if(node.kind==='quantifier'){
   const [binder,domain,argument]=node.children??[],origin=binder&&graph.declarations.get(binder)?.origin;
   if(!origin||!domain||!argument)return unknown(node,'Incomplete quantified expression');
   const formula=options.condition?.(node,bindings),typed=formula?.tag==='forall'||formula?.tag==='exists'?formula:undefined,exact=options.quantifier?.(node,bindings);
   return collect([body(domain,bindings,active,'domain'),{tag:'forall',binder:origin,domain:demandTerm(domain,bindings,graph),variable:exact?.variable??typed?.binder,reference:exact?.reference??typed?.domain,body:exact?.empty?none:body(argument,bindings,active,'proposition'),site:site(node)}]);
  }
  if(node.kind==='local')return node.body?collect([...(node.items??[]).filter(c=>c.kind==='check').map(c=>body(c,bindings,active,'proposition')),body(node.body,bindings,active,requested)]):unknown(node,'Missing local result');
  if(node.kind==='check'){
   const proposition=node.children?.[0];return proposition?collect([body(proposition,bindings,active,'proposition'),condition(proposition,bindings,'check',node)]):unknown(node,'Missing checked proposition');
  }
  if(node.kind==='match'){
   const [subject,...arms]=node.children??[];if(!subject)return unknown(node,'Missing constructor scrutinee');
   const constructors=arms.filter(a=>a.category!=='else').map(a=>{
    const reference=a.children?.find(c=>c.kind==='reference'),r=reference&&graph.resolve(reference);return r?.status==='resolved'&&r.access[0].symbol.category==='constructor'?r.access[0].symbol:undefined;
   });
   if(constructors.some(c=>!c)||new Set(constructors.map(c=>c!.origin)).size!==constructors.length)return unknown(node,'Match constructor origins are unresolved or repeated');
   const owners=new Set(constructors.map(c=>c!.owner));
   // A default-only arm has no constructor binder. Use the checked nominal
   // scrutinee descriptor, never a constructor in the result of the arm.
   const typed=options.descriptor?.(subject,bindings),head=typed?.tag==='apply'?typed.head:typed;
   if(head?.tag==='atom'){
    const declared=graph.symbols.get(head.origin);
    if(declared?.category==='variant'||declared?.external?.constructors)owners.add(head.origin);
   }
   if(!owners.size){
    const term=value(subject,bindings),r=term?.node.kind==='reference'?graph.resolve(term.node):undefined;
    const symbol=r?.status==='resolved'?r.access[0].symbol:undefined,description=symbol?.node?.annotation??symbol?.node?.result;
    const descriptor=(d:SyntaxNode|undefined,seen=new Set<string>()):string|undefined=>{
     if(!d)return;d=base(d);if(d.kind==='generic')return descriptor(d.children?.[0],seen);
     if(d.kind==='reference'){
      const r=graph.resolve(d),s=r.status==='resolved'?r.access[0].symbol:undefined;if(!s||seen.has(s.origin))return;
      if(s.category==='variant'||s.external?.constructors)return s.origin;
      if(s.category==='alias')return descriptor(s.node?.body,new Set(seen).add(s.origin));
     }
     return;
    };
    const origin=descriptor(description);if(origin)owners.add(origin);
   }
   if(owners.size!==1||owners.has(undefined))return unknown(node,'Match arms do not have one established variant origin');
   const owner=[...owners][0]!,allTags=[...(graph.members.get(owner)?.values()??[])].filter(c=>c.category==='constructor').map(c=>c.origin);
   const tags=constructors.map(c=>c!.origin),defaults=arms.filter(a=>a.category==='else');
   if(defaults.length>1||!defaults.length&&allTags.some(tag=>!tags.includes(tag)))return unknown(node,'Match has no complete disjoint constructor route family');
   const actual=value(subject,bindings,active);let actualTag:string|undefined,actualArguments:SyntaxNode[]=[];
   if(actual){
    const target=actual.node.kind==='call'?actual.node.children?.[0]:actual.node;
    const reference=target?.kind==='generic'?target.children?.[0]:target;
    const r=reference?.kind==='reference'?graph.resolve(reference):undefined;
    if(r?.status==='resolved'&&r.access[0].symbol.category==='constructor'){
     actualTag=r.access[0].symbol.origin;actualArguments=actual.node.kind==='call'?actual.node.children!.slice(1):[];
    }
   }
   if(!actualTag&&owner===listOrigin){const parts=listParts({node:subject,bindings,active});if(parts)actualTag=parts.tag==='empty'?listEmpty:listItem;}
   if(!actualTag&&owner===standardOrigin('Core','Option')){
    const call=callParts({node:subject,bindings,active});
    if(call?.origin===standardOrigin('List','headOption')&&typeof nativeInterfaceAuthority(call.origin,graph.environment)!=='string'){
     const parts=listParts(call.arguments[0]);if(parts)actualTag=`${owner}::${parts.tag==='empty'?'None':'Some'}`;
    }
   }
   if(!actualTag){const exact=options.term?.(subject,bindings);if(exact?.tag==='application'&&allTags.includes(exact.origin))actualTag=exact.origin;}
   const route=(arm:SyntaxNode,index:number):Demand=>{
    const isDefault=arm.category==='else',ctor=isDefault?undefined:constructors[index],payload=arm.children?.find(c=>c.kind==='pattern-bindings')?.children??[],env=new Map(bindings);
    if(ctor){
     const count=ctor.node?(ctor.node.parameters??[]).length:graph.symbols.get(owner)?.external?.constructors?.[ctor.name]?.length;
     if(count===undefined||count!==payload.length)return unknown(arm,'Match payload count does not agree with the declared constructor');
     for(let i=0;i<payload.length;i++){
      const p=graph.declarations.get(payload[i]);if(!p)continue;
      env.set(p.origin,actualTag===ctor.origin&&actualArguments[i]?{node:actualArguments[i],bindings:actual!.bindings,active}:{node:subject,bindings,projection:{constructor:ctor.origin,index:i},active});
     }
    }
    const result=arm.children?.at(-1);if(!result)return unknown(arm,'Missing match arm result');
    const requestedBody=body(result,env,active,requested);
    if(actualTag)return (isDefault?!tags.includes(actualTag):actualTag===ctor!.origin)?requestedBody:none;
    const subjectTerm=demandTerm(subject,bindings,graph),test={kind:'constructor' as const,subject:subjectTerm,origins:isDefault?tags:[ctor!.origin],complement:isDefault};
    const typedSubject=options.term?.(subject,bindings),guard=JSON.stringify(test),atoms=test.origins.map(origin=>(typedSubject&&constructorObservationFormula(typedSubject,origin,graph))??{tag:'atom' as const,origin:`constructor(${subjectTerm})=${origin}`});
    const selected=atoms.reduce<Formula>((a,b)=>a.tag==='false'?b:{tag:'or',left:a,right:b},falsity);
    return {tag:'guard',condition:guard,when:true,body:requestedBody,formula:isDefault?{tag:'not',arg:selected}:selected,test,site:site(arm),protectedUse:site(node)};
   };
   let constructorIndex=0;const routes=arms.map(arm=>route(arm,arm.category==='else'?constructorIndex:constructorIndex++));
   if(actualTag&&!allTags.includes(actualTag))return unknown(node,'Scrutinee constructor is outside the admitted match variant');
   const chosen=actualTag?collect(routes):{tag:'or' as const,exhaustiveChoice:true,items:routes};
   return collect([body(subject,bindings,active,'constructor-tag'),chosen]);
  }
  if(node.kind==='generic')return node.children?.[0]?body(node.children[0],bindings,active,requested):unknown(node,'Missing generic target');
  if(node.kind==='index'){
   const [owner,...coordinates]=node.children??[];if(!owner)return unknown(node,'Index demand has no value');
   const origin=standardOrigin('Dimensions','at'),authority=nativeInterfaceAuthority(origin,graph.environment);
   const valueTerm=options.term?.(owner,bindings);
   if(typeof authority==='string'||!valueTerm?.type.startsWith(`@${standardOrigin('Dimensions','Values')}<`))return unknown(node,'Index demand requires the selected indexing contract');
   const admitted=options.nativeRequirement?.(node,bindings,origin,requested),revision=authority.module.revision,scope=`interface:${authority.module.origin}@${revision}`;
   const identity=JSON.stringify([origin,'coordinate-list',requested,demandTerm(owner,bindings,graph),coordinates.map(c=>demandTerm(c,bindings,graph))]);
   if(admitted?.tag==='true')return none;
   if(admitted?.tag==='false')return {tag:'condition',condition:`DimensionalIndexRequirements(${identity})`,formula:falsity,role:'invocation',site:{...site(node),scope},protectedUse:site(node)};
   const terms=[valueTerm,...coordinates.map(c=>options.term?.(c,bindings))],typed=terms.every((term):term is Term=>!!term);
   const clauses=['established-presentation','complete-coordinate-list','component-types','joint-membership','defined-read'].map((role):Demand=>{
    const proposition:Formula=typed?{
     tag:'predicate',origin:`DimensionalIndexRequirements(${JSON.stringify([origin,requested,role,coordinates.length])})`,revision,scope,args:terms,
    }:{tag:'atom',origin:`DimensionalIndexRequirements(${JSON.stringify([identity,revision,scope,role])})`};
    return {tag:'condition',condition:formulaKey(proposition),formula:options.nativeRoleRequirement?.(node,bindings,origin,requested,role,proposition)??proposition,role:'invocation',governing:{interface:origin,clause:'5.6/15.3.1',role,classification:'static-required',...(['complete-coordinate-list','joint-membership'].includes(role)?{runtimeRule:'15.3.1:membership' as const}:{})},site:{...site(node),scope},protectedUse:site(node)};
   });
   return collect([body(owner,bindings,active,'descriptor'),...coordinates.map(c=>body(c,bindings,active,'complete')),
    ...clauses,...(admitted?[{tag:'condition' as const,condition:`DimensionalIndexRequirements(${identity})`,formula:admitted,role:'invocation' as const,site:{...site(node),scope},protectedUse:site(node)}]:[]),
    {tag:'use',origin,observation:requested,arguments:[demandTerm(owner,bindings,graph),...coordinates.map(c=>demandTerm(c,bindings,graph))],genericArguments:['complete-coordinate-list'],kind:'latent',requirement:truth,terms:typed?terms:undefined,relation:{revision,scope},site:site(node),protectedUse:site(node)}]);
  }
  return unknown(node,`No complete source observation equation for ${node.kind}`);
 };
 const equation=body(n,options.initialBindings??new Map());const capabilities=[...new Set(unresolvedReasons(equation))];return {status:capabilities.length?'unresolved':'complete',equation,capabilities};
}

export const demandUseKey=(d:Extract<Demand,{tag:'use'}>):string=>`Use(${JSON.stringify([d.origin,d.observation,d.arguments,d.genericArguments??[]])})`;

/** Capture-avoiding instantiation of a retained observation equation.
 * Term observations remain requests: domain membership does not discharge them.
 */
export function substituteDemand(equation:Demand,bindings:ReadonlyMap<string,Term>):Demand {
 const together=(parts:Formula[]):Formula=>parts.reduce<Formula>((left,right)=>({tag:'and',left,right}),truth);
 // This envelope is only a variable inventory for the existing substitution
 // calculus; no proposition in it is asserted or used as evidence.
 const inventory=(d:Demand,types:ReadonlyMap<string,Term>):Formula=>{
  const terms=(args:Term[]):Formula=>({tag:'predicate',origin:'observation-substitution-terms',revision:'internal',scope:'internal',args});
  if(d.tag==='observe'){
   const type=d.term?.tag==='variable'&&d.term.origin===d.origin?d.term:types.get(d.origin);
   return terms([...(d.term?[d.term]:[]),{tag:'variable',origin:d.origin,type:type?.type??'observation-reference',scope:type?.scope??'internal'}]);
  }
  if(d.tag==='condition')return d.formula??truth;
  if(d.tag==='guard')return together([d.formula??truth,inventory(d.body,types)]);
  if(d.tag==='use')return together([d.requirement??truth,terms(d.terms??[])]);
  if(d.tag==='and'||d.tag==='or')return together(d.items.map(item=>inventory(item,types)));
  if(d.tag==='forall'||d.tag==='exists')return d.variable&&d.reference?{tag:d.tag,binder:d.variable,domain:d.reference,body:inventory(d.body,new Map(types).set(d.binder,d.variable))}:inventory(d.body,types);
  return truth;
 };
 const identity=(value:string,env:ReadonlyMap<string,Term>):string=>{
  if(env.has(value))return JSON.stringify(env.get(value));
  let encoded:unknown;try{encoded=JSON.parse(value);}catch(error){if(error instanceof SyntaxError)return value;throw error;}
  const replace=(part:unknown):unknown=>{
   if(Array.isArray(part))return part.map(replace);if(!part||typeof part!=='object')return part;
   const object=part as Record<string,unknown>;
   if(typeof object.origin==='string'&&env.has(object.origin))return env.get(object.origin);
   return Object.fromEntries(Object.entries(object).map(([key,value])=>[key,replace(value)]));
  };
  return JSON.stringify(replace(encoded));
 };
 const visit=(d:Demand,env:ReadonlyMap<string,Term>):Demand=>{
  if(d.tag==='observe'){
   if(!d.term&&!env.has(d.origin))return d;
   const term=d.term?substituteTerm(d.term,env):env.get(d.origin),replacement=env.get(d.origin);
   return {...d,term,origin:replacement?(replacement.tag==='constant'||replacement.tag==='variable'?replacement.origin:`term:${JSON.stringify(replacement)}`):d.origin};
  }
  if(d.tag==='condition'||d.tag==='guard'){
   if((!d.formula||d.formula.tag==='atom')&&[...env.keys()].some(origin=>d.condition.includes(origin)))return {tag:'unresolved',reason:'Quantified observation condition lacks a typed substitution',sourceStart:d.site?.start??0};
   const formula=d.formula&&substituteFormula(d.formula,env),changed=d.formula&&formula&&formulaKey(d.formula)!==formulaKey(formula),condition=changed?`${d.condition}:instance:${JSON.stringify([...env].sort(([a],[b])=>a.localeCompare(b)))}`:d.condition;
   return d.tag==='guard'?{...d,formula,condition,test:d.test?{...d.test,subject:identity(d.test.subject,env)}:undefined,body:visit(d.body,env)}:{...d,formula,condition};
  }
  if(d.tag==='use'){
   if(!d.requirement&&!d.terms&&[...env.keys()].some(origin=>d.origin.includes(origin)||d.arguments.some(argument=>argument.includes(origin))))return {tag:'unresolved',reason:'Quantified observation invocation lacks typed arguments',sourceStart:d.site?.start??0};
   const replacement=env.get(d.origin);
   return {...d,origin:replacement&&(replacement.tag==='constant'||replacement.tag==='variable')?replacement.origin:d.origin,requirement:d.requirement&&substituteFormula(d.requirement,env),terms:d.terms?.map(term=>substituteTerm(term,env)),arguments:d.arguments.map(argument=>identity(argument,env)),genericArguments:d.genericArguments?.map(argument=>identity(argument,env))};
  }
  if(d.tag==='and'||d.tag==='or')return {...d,items:d.items.map(item=>visit(item,env))};
  if(d.tag==='forall'||d.tag==='exists'){
   const inner=new Map(env);inner.delete(d.binder);
   if(!d.variable||!d.reference)return {...d,body:visit(d.body,inner)};
   const replaced=substituteFormula({tag:d.tag,binder:d.variable,domain:d.reference,body:inventory(d.body,new Map(env).set(d.binder,d.variable))},env);
   if(replaced.tag!=='forall'&&replaced.tag!=='exists')throw new Error('Quantified observation substitution lost its binder');
   const renamed=replaced.binder.origin!==d.binder?visit(d.body,new Map([[d.binder,replaced.binder]])):d.body;
   const changedDomain=JSON.stringify(replaced.domain.term)!==JSON.stringify(d.reference.term);
   return {...d,binder:replaced.binder.origin,variable:replaced.binder,reference:replaced.domain,domain:changedDomain?JSON.stringify(replaced.domain.term)??d.domain:d.domain,body:visit(renamed,inner)};
  }
  return d;
 };
 return visit(equation,bindings);
}

/** The caller conditions and the observation equation share one source derivation.
 * Erasing an observation request here does not establish that observation.
 */
export function demandRequirements(equation:Demand):{formulas:Formula[];gaps:string[]} {
 const gaps=new Set<string>();
 const and=(items:Formula[])=>items.reduce<Formula>((a,b)=>a.tag==='true'?b:b.tag==='true'?a:{tag:'and',left:a,right:b},truth);
 const or=(items:Formula[])=>items.reduce<Formula>((a,b)=>a.tag==='false'?b:{tag:'or',left:a,right:b},falsity);
 const guarded=(d:Extract<Demand,{tag:'guard'}>,bound:ReadonlySet<string>):Formula=>{
  const formula=d.formula??{tag:'atom' as const,origin:d.condition};
  if(formula.tag==='atom'&&[...bound].some(origin=>d.condition.includes(origin)||formula.origin.includes(origin)))gaps.add(`Quantified observation guard lacks a typed binder substitution: ${d.condition}`);
  return d.when?formula:{tag:'not',arg:formula};
 };
 const project=(d:Demand,bound=new Set<string>()):Formula=>{
  if(d.tag==='none'||d.tag==='observe')return truth;
  if(d.tag==='unresolved'){gaps.add(d.reason);return {tag:'atom',origin:`UnresolvedDemand(${d.reason})`};}
  if(d.tag==='condition'){
   if(!d.formula)gaps.add(`Condition formation is unresolved: ${d.condition}`);
   if(d.formula?.tag==='atom'&&[...bound].some(origin=>d.condition.includes(origin)||d.formula!.tag==='atom'&&d.formula.origin.includes(origin)))gaps.add(`Quantified condition lacks a typed binder substitution: ${d.condition}`);
   return d.formula??{tag:'atom',origin:d.condition};
  }
  if(d.tag==='use'){
   if(d.kind!=='latent')gaps.add(`${d.kind} observation interface for ${d.origin} requires its admitted interpretation`);
   if(!d.requirement&&[...bound].some(origin=>d.origin.includes(origin)||d.arguments.some(argument=>argument.includes(origin))))gaps.add(`Quantified invocation lacks a typed binder substitution: ${d.origin}`);
   return d.requirement??{tag:'atom',origin:demandUseKey(d)};
  }
  if(d.tag==='guard')return and([guarded(d,bound),project(d.body,bound)]);
  if(d.tag==='forall'||d.tag==='exists'){
   const body=project(d.body,new Set(bound).add(d.binder));if(d.tag==='forall'&&body.tag==='true')return truth;
   if(!d.variable||!d.reference){gaps.add(`Exact quantified demand domain is unresolved: ${d.domain}`);return {tag:'atom',origin:`${d.tag}(${d.binder} in ${d.domain}).${formulaKey(body)}`};}
   return {tag:d.tag,binder:d.variable,domain:d.reference,body};
  }
  if(d.tag==='and')return and(d.items.map(item=>project(item,bound)));
  if(d.exhaustiveChoice)return and(d.items.map(route=>{
   if(route.tag!=='guard')return project(route,bound);
   return {tag:'implies' as const,left:guarded(route,bound),right:project(route.body,bound)};
  }));
  return or(d.items.map(item=>project(item,bound)));
 };
 const formula=project(equation);return {formulas:formula.tag==='true'?[]:[formula],gaps:[...gaps]};
}

export type ObservationAssessment={status:'established'|'refuted'|'unresolved'|'contradictory';needs:string[]};
export type ObservationContext={
 /** Applicable conclusions already checked by the consuming evidence context. */
 evidence?:readonly Formula[];
 guards?:ReadonlyMap<string,boolean>;
 constructorTags?:ReadonlyMap<string,string>;
 use?:(d:Extract<Demand,{tag:'use'}>)=>ObservationAssessment;
 quantified?:(d:Extract<Demand,{tag:'forall'|'exists'}>)=>ObservationAssessment;
};

/** Availability is independent from the existence of a complete symbolic equation. */
export function assessObservation(d:Demand,available:ReadonlySet<string>=new Set(),context:ObservationContext={}):ObservationAssessment {
 const yes=():ObservationAssessment=>({status:'established',needs:[]});
 const missing=(need:string):ObservationAssessment=>({status:'unresolved',needs:[need]});
 const decide=(formula:Formula):ObservationAssessment=>{
  const evidence=[...(context.evidence??[])],answer=entail(evidence,formula);
  if(answer.status==='established')return yes();
  if(answer.status==='contradictory')return {status:'contradictory',needs:[answer.reason??'Contradictory applicable observation evidence']};
  const opposite=entail(evidence,{tag:'not',arg:formula});
  return opposite.status==='established'?{status:'refuted',needs:[`Required condition is false: ${formulaKey(formula)}`]}:missing(`Condition ${formulaKey(formula)} has no applicable evidence`);
 };
 const recur=(x:Demand):ObservationAssessment=>{
  if(x.tag==='none')return yes();
  if(x.tag==='observe'){const key=`${x.origin}@${x.observation}`;return available.has(key)?yes():missing(key);}
  if(x.tag==='unresolved')return missing(x.reason);
  if(x.tag==='condition')return x.formula?decide(x.formula):missing(`Unformed condition ${x.condition}`);
  if(x.tag==='use'){
   const requirement=x.requirement&&decide(x.requirement);if(requirement&&requirement.status!=='established')return requirement;
   return context.use?.(x)??missing(demandUseKey(x));
  }
  if(x.tag==='forall'||x.tag==='exists'){
   if(context.quantified)return context.quantified(x);
   if(x.tag==='forall'&&x.body.tag==='none')return yes();
   return missing(`Exact ${x.tag} demand over ${x.domain} requires its quantified evidence`);
  }
  if(x.tag==='guard'){
   let guard=context.guards?.get(x.condition);
   if(x.test&&context.constructorTags?.has(x.test.subject)){
    const present=x.test.origins.includes(context.constructorTags.get(x.test.subject)!);guard=x.test.complement?!present:present;
   }
   const decision=guard===undefined?(x.formula?decide(x.when?x.formula:{tag:'not',arg:x.formula}):missing(`Guard ${x.condition}=${x.when} not established`)):guard===x.when?yes():{status:'refuted' as const,needs:[`Guard ${x.condition}=${x.when} is inactive`]};
   return decision.status==='established'?recur(x.body):decision;
  }
  const parts=x.items.map(recur),needs=[...new Set(parts.flatMap(p=>p.needs))];
  if(parts.some(p=>p.status==='contradictory'))return {status:'contradictory',needs};
  if(x.tag==='or'){
   if(parts.some(p=>p.status==='established'))return yes();
   return {status:parts.every(p=>p.status==='refuted')?'refuted':'unresolved',needs:parts.length?needs:['The admitted observation route family is empty']};
  }
  return parts.every(p=>p.status==='established')?yes():{status:parts.some(p=>p.status==='refuted')?'refuted':'unresolved',needs};
 };return recur(d);
}
