/** D.4.4: independently interpreted retained invocation conditions.
 * Formation traverses both operands. Execution selects sufficient routes and
 * reports failed mechanisms without reinterpreting them as false propositions.
 */
import {interfaceDigest,nativeInterfaceAuthority,evaluateNativeTerm,evaluateNativeProposition,nativeValueTerm,nativeValueType,standardOrigin,type InterfaceEnvironment,type NativeConsumer,type NativeEvaluation,type NativeReference,type NativeValue} from './interfaces.ts';
import {formulaEqual,termEqual,substituteFormula,validateFormula,validateTerm,type Formula,type Term,type VariableTerm} from './propositions.ts';
import {termKey,type ContractReference} from './types.ts';
import {recursionContentEqual,recursionContentKey} from './recursion-certificates.ts';
import {verifyProof,type ProofContext,type ProofNode} from './proof-kernel.ts';

export type RetainedInvocationInterpretation={references:readonly ContractReference[];parameters:readonly VariableTerm[];condition:Formula};
export type RetainedInvocationEvidence={formula:Formula;consumerScope:string;reference:NativeReference;nodes:ProofNode[];target:string;context:ProofContext;premises:readonly Formula[]};
export type RetainedInvocationConsumer=NativeConsumer&{invocationEvidence?:readonly RetainedInvocationEvidence[]};
export type RetainedInvocationMechanism={path:string;formula:Formula;result:NativeEvaluation};
export type RetainedInvocationEvaluation=NativeEvaluation&{conditionMechanisms:RetainedInvocationMechanism[]};

export function retainedInvocationError(input:RetainedInvocationInterpretation,retained:readonly ContractReference[],types:readonly string[]):string|undefined{
 const {parameters,references,condition}=input;
 if(!Array.isArray(references)||!Array.isArray(parameters)||types.length!==parameters.length)return 'Malformed retained invocation parameters';
 const distinct=(xs:readonly ContractReference[])=>[...new Set(xs.map(x=>recursionContentKey(x)))].sort();
 if(!recursionContentEqual(distinct(references),distinct(retained)))return 'The interpretation changes the retained source contract references';
 const variables=new Map<string,VariableTerm>();
 for(const [index,parameter] of parameters.entries()){
  if(validateTerm(parameter)||parameter.tag!=='variable'||parameter.type!==types[index]||variables.has(parameter.origin))return 'The retained invocation formals differ from the declared signature';
  variables.set(parameter.origin,parameter);
 }
 if(references.some(r=>!recursionContentEqual(r.bindings,parameters.map(p=>p.origin))))return 'The retained source binders differ from the interpreted parameters';
 const free=new Map<string,VariableTerm>(),error=validateFormula(condition,0,new Map(),free);if(error)return error;
 for(const [origin,term] of free)if(!variables.has(origin)||!termEqual(variables.get(origin)!,term))return 'Unbound or differently scoped retained invocation variable';
}
const unknown=(reason:string):NativeEvaluation=>({status:'unresolved',category:'unsupported',reason,obligations:[],usedInterfaces:[]});
const failure=(reason:string):NativeEvaluation=>({...unknown(reason),status:'engine-failure',category:'engine-failure'});
const bool=(value:boolean):NativeEvaluation=>({status:'established',value:{tag:'boolean',value},obligations:[],usedInterfaces:[]});
const truthValue=(result:NativeEvaluation)=>result.status==='established'&&result.value?.tag==='boolean'?result.value.value:undefined;
const combined=(result:NativeEvaluation,...prior:NativeEvaluation[]):NativeEvaluation=>({...result,usedInterfaces:[...prior.flatMap(r=>r.usedInterfaces),...result.usedInterfaces],obligations:[...prior.flatMap(r=>r.obligations),...result.obligations]});
export function retainedInvocationFormation(input:RetainedInvocationInterpretation,environment:InterfaceEnvironment):NativeEvaluation|undefined{
 const signature=(ref:NativeReference,args:Term[],result:string):string|undefined=>{
  const matches=environment.modules.flatMap(module=>module.bindings.filter(binding=>binding.origin===ref.origin).map(binding=>({module,binding})));
  if(matches.length!==1)return 'Missing or ambiguous retained predicate signature';
  const {module,binding}=matches[0],lock=environment.lock?.[module.name],type=binding.type;
  if(!lock||lock.sha256!==interfaceDigest(module)||lock.origin!==module.origin||lock.revision!==module.revision||module.revision!==ref.revision||![module.origin,'interface:'+module.origin+'@'+module.revision].includes(ref.scope))return 'Retained callable signature changed revision or scope';
  if(type?.tag!=='callable'||type.effects.length||type.generics.length||type.category==='operation'||termKey(type.result)!==result||!recursionContentEqual(type.parameters.map(termKey),args.map(a=>a.type)))return 'Incorrect retained predicate signature';
  if((binding.contracts?.length||type.contracts.length)&&(typeof nativeInterfaceAuthority(ref.origin,environment)==='string'||[...binding.contracts??[],...type.contracts].some(c=>c.mode!=='latent')))return 'Nested signature formation conditions require independent admission';
  return args.map(term).find(Boolean);
 };
 const term=(t:Term):string|undefined=>{
  if(t.tag==='literal'||t.tag==='rational'){
   const v=evaluateNativeTerm(t,{environment,scope:t.scope});
   if(v?.status!=='established'||!v.value)return 'Malformed or unavailable native literal: '+(v?.reason??t.type);
  }else if(t.tag==='application')return signature(t,t.args,t.type);
  else if(t.tag==='constant')return 'Retained constant requires a separately authenticated binding';
 };
 const inspect=(f:Formula):string|undefined=>{
  if('left' in f)return inspect(f.left)??inspect(f.right);
  if(f.tag==='not')return inspect(f.arg);
  if(f.tag==='predicate')return signature(f,f.args,'@'+standardOrigin('Core','Boolean'));
  if(f.tag==='equal'||f.tag==='compare')return term(f.first)??term(f.second);
  if(f.tag!=='true'&&f.tag!=='false')return 'No independent formation proof for this retained condition';
 };
 const error=inspect(input.condition);return error?unknown(error):undefined;
}
function comparison(f:Extract<Formula,{tag:'equal'|'compare'}>,consumer:NativeConsumer):NativeEvaluation{
 const first=evaluateNativeTerm(f.first,consumer),second=evaluateNativeTerm(f.second,consumer);
 if(!first||!second)return unknown('Retained comparison operands are not independently observed');
 if(first.status!=='established'||!first.value)return first;
 if(second.status!=='established'||!second.value)return combined(second,first);
 const a=first.value,b=second.value;
 if(f.tag==='compare'){
  const parts=(v:NativeValue)=>v.tag==='rational'?[v.numerator,v.denominator]:v.tag==='integer'||v.tag==='natural'||v.tag==='byte'?[BigInt(v.value),1n]:undefined;
  const x=parts(a),y=parts(b);if(!x||!y||f.first.type!==f.second.type)return unknown('Retained comparison requires exact ordered numeric values');
  const n=x[0]*y[1]-x[1]*y[0];return combined(bool(f.relation==='gt'?n>0n:f.relation==='ge'?n>=0n:f.relation==='lt'?n<0n:n<=0n),first,second);
 }
 const eq=f.equality,provider=consumer.equalities?.[eq.origin];
 if(!provider?.consumerScopes.includes(consumer.scope)||!recursionContentEqual(provider.laws.reference,eq)||provider.laws.substitution!==true||nativeValueType(a)!==eq.type||nativeValueType(b)!==eq.type)return unknown('Equality needs the independently admitted exact comparison and consumer scope');
 const decision=eq.kind==='nominal'?(a.tag==='opaque'&&b.tag==='opaque'?{status:'established' as const,value:a.origin===b.origin&&a.scope===b.scope,reason:undefined}:undefined):provider.compare?.(a,b);
 if(!decision)return unknown('Missing exact retained comparison procedure');
 const result=decision.status==='established'?(typeof decision.value==='boolean'?bool(decision.value):failure('Retained comparison returned no Boolean')):decision.status==='engine-failure'?failure(decision.reason??'Retained comparison failed'):{...unknown(decision.reason??'Retained comparison unavailable'),status:decision.status};
 result.obligations.push({...eq,kind:'equality',arguments:[a,b],observation:'complete',status:result.status,reason:result.reason});
 result.usedInterfaces.push(eq);return combined(result,first,second);
}
export function dischargeRetainedInvocation(input:RetainedInvocationInterpretation,args:readonly NativeValue[],consumer:RetainedInvocationConsumer):RetainedInvocationEvaluation{
 const conditionMechanisms:RetainedInvocationMechanism[]=[];
 if(input.parameters.length!==args.length||input.parameters.some((p,i)=>p.type!==nativeValueType(args[i])))return {...unknown('Wrong actual invocation descriptors'),conditionMechanisms};
 const condition=substituteFormula(input.condition,new Map(input.parameters.map((p,i)=>[p.origin,nativeValueTerm(args[i])])));
 const evidence=consumer.invocationEvidence??[];
 // Least grounded support. Cycles add nothing until an independently
 // established witness supplies the root, regardless of declaration order.
 const grounded:RetainedInvocationEvidence[]=[];
 for(let changed=true;changed;){
  changed=false;
  for(const w of evidence){
   if(w.consumerScope!==consumer.scope||grounded.includes(w)||!recursionContentEqual(w.premises,Object.values(w.context.assumptions)))continue;
   if(!w.premises.every(p=>p.tag==='true'||grounded.some(old=>formulaEqual(p,old.formula))))continue;
   if(verifyProof(w.nodes,w.target,w.formula,w.context).status!=='established')continue;
   grounded.push(w);changed=true;
  }
 }
 function evaluate(formula:Formula,path:string):NativeEvaluation{
  const record=(result:NativeEvaluation,where=path)=>{conditionMechanisms.push({path:where,formula,result});return result;};
  if(formula.tag==='true'||formula.tag==='false')return record(bool(formula.tag==='true'));
  const witness=grounded.find(w=>formulaEqual(w.formula,formula));
  if(witness)return record({...bool(true),usedInterfaces:[witness.reference]},path+'.checked-proof');
  if(formula.tag==='not'){const r=evaluate(formula.arg,path+'.arg'),v=truthValue(r);return v===undefined?r:combined(bool(!v),r);}
  if('left' in formula){
   const left=evaluate(formula.left,path+'.left'),a=truthValue(left);
   if(formula.tag==='and'&&a!==true)return left;
   if(formula.tag==='or'&&a===true)return left;
   if(formula.tag==='implies'&&a===false)return combined(bool(true),left);
   const right=evaluate(formula.right,path+'.right'),b=truthValue(right);
   if(a!==undefined)return combined(right,left);
   if(b===true)return right;
   return left.status==='engine-failure'?left:right.status==='engine-failure'?right:left;
  }
  try{
   if(formula.tag==='predicate')return record(evaluateNativeProposition(formula,consumer)??unknown('No exact executable predicate interpretation'));
   if(formula.tag==='equal'||formula.tag==='compare')return record(comparison(formula,consumer));
   return record(unknown('Retained condition has no independently executable meaning'));
  }catch(error){return record(failure((error as Error).message));}
 }
 const result=evaluate(condition,'condition');
 if(truthValue(result)===false)return {...result,value:undefined,status:'refuted',category:'refutation',reason:'The retained invocation condition is false',conditionMechanisms};
 return {...result,conditionMechanisms};
}
