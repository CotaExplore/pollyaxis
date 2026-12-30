import {executionInterfaces} from './execution-interfaces.ts';
/** Source-linked Appendix I relation formation. Declarations describe schemas;
 * they do not create occurrences and are not ordinary source values. */
import {ownsCheckedExpression} from './mathematics.ts';
import {nativeInterfaceAuthority,parseNativeNumericLiteral,resolveLockedInterface} from './interfaces.ts';
import type {SyntaxNode} from './ast.ts';
import type {BindingGraph,BindingSymbol} from './bindings.ts';
import type {StaticDeclaration,StaticResult} from './static-checker.ts';
import type {SourceSpan} from './source.ts';
import {TYPE,PROPOSITION,kindKey,substitute,termKey,type GenericParameter,type TypeTerm} from './types.ts';
import {interfaceDigest,standardInterfaces,standardOrigin,evaluateNativeInterface,type NativeEvaluation,type NativeReference,type NativeValue} from './interfaces.ts';
import type {EqualityReference} from './propositions.ts';
import {validateDimensionalDatum,invokeDimensionalCallback} from './dimensions.ts';
import {compareRelationValues,formClassicalRelation,formFiniteStableRelation,formModelExtension,type ModelExtension,relationDigest,relationEstablished,relationFailure,relationFreeze,solveRelation,validateFiniteStableProgram,type FiniteStableProgram,type RelationAssignment,type RelationContext,type RelationDescription,type RelationField,type RelationObserver,type RelationQuery,type RelationQueryResult,type RelationResult,type RelationSchema,type RelationStatus} from './relations.ts';

export type SourceRelationExpressionEvaluator=(node:SyntaxNode,bindings:ReadonlyMap<string,NativeValue>,expectedType?:TypeTerm,substitution?:ReadonlyMap<string,TypeTerm>)=>NativeEvaluation;
export type SourceRelationObservationDefinition=
 |{name:string;projection:string;equality?:EqualityReference}
 |{name:string;callable:Extract<NativeValue,{tag:'callable'}>;arguments:readonly string[];typeArguments?:Readonly<Record<string,TypeTerm>>;equality?:EqualityReference};
/** Independently supplied kind metadata must match the selected locked source
 * interface. It cannot confer inference, commitment or provider authority. */
export type SourceRelationKindInterface={
 reference:NativeReference;providerDigest:string;consumerScopes:readonly string[];
 interpretation:RelationSchema['interpretation'];
 schemas?:Readonly<Record<string,{sourceDigest:string;observations?:readonly SourceRelationObservationDefinition[];equalities?:Readonly<Record<string,EqualityReference>>;program?:FiniteStableProgram;extension?:ModelExtension}>>;
};
export type SourceRelationOptions={evaluate?:SourceRelationExpressionEvaluator;kinds?:readonly SourceRelationKindInterface[];consumerScopes?:readonly string[]};
export type SourceRelationRecord={
 origin:string;source:string;scope:string;span:SourceSpan;sourceDigest:string;status:RelationStatus;reason?:string;
 meaning?:NativeReference;generics:readonly GenericParameter[];
 fields:readonly {name:string;origin:string;type:string;role:'parameter'|'term'}[];
 conditions:readonly string[];observations:readonly {name:string;type:string}[];target?:string;
};
export type SourceRelationReport={schema:'pollyaxis.source-relations/1';status:RelationStatus;relations:readonly SourceRelationRecord[];capabilityGaps:readonly string[]};
type SchemaState={
 graph:BindingGraph;stat:StaticResult;symbol:BindingSymbol;node:SyntaxNode;record:SourceRelationRecord;
 declaration:StaticDeclaration;fields:{node:SyntaxNode;declaration:StaticDeclaration;role:'parameter'|'term'}[];
 observations:{node:SyntaxNode;declaration:StaticDeclaration}[];conditions:SyntaxNode[];
 kind:SourceRelationKindInterface;meaning:NativeReference;options:SourceRelationOptions;
 sourceFingerprint:string;environmentFingerprint:string;
};
const reports=new WeakMap<SourceRelationReport,Map<string,SchemaState>>();
const referenceKey=(r:NativeReference)=>JSON.stringify([r.origin,r.revision,r.scope]);
const lexical=(a:string,b:string)=>a<b?-1:a>b?1:0;
const failureRecord=(record:SourceRelationRecord,status:RelationStatus,reason:string):SourceRelationRecord=>({...record,status,reason});
function resolved(graph:BindingGraph,node:SyntaxNode):BindingSymbol|undefined {const result=graph.resolve(node);return result.status==='resolved'?result.access[0].symbol:undefined;}
function frozenOptions(options:SourceRelationOptions):SourceRelationOptions{return Object.freeze({evaluate:options.evaluate,kinds:relationFreeze(options.kinds??[]),consumerScopes:options.consumerScopes?relationFreeze(options.consumerScopes):undefined});}
function combinedStatus(records:readonly SourceRelationRecord[]):RelationStatus {return records.some(r=>r.status==='engine-failure')?'engine-failure':records.some(r=>r.status==='invalid')?'invalid':records.some(r=>r.status==='refuted')?'refuted':records.some(r=>r.status==='unresolved')?'unresolved':'established';}

function selectedKind(graph:BindingGraph,node:SyntaxNode,origin:string,sourceDigest:string,options:SourceRelationOptions):RelationResult<{kind:SourceRelationKindInterface;meaning:NativeReference}> {
 const named=node.children?.find(c=>c.kind==='reference'&&c.value===node.namespace),symbol=named?resolved(graph,named):undefined;
 if(!symbol||symbol.category!=='semantics')return relationFailure('invalid','Relation semantics does not resolve to a declared kind interface','semantics',origin);
 const matches=graph.environment.modules.flatMap(module=>module.bindings.filter(binding=>binding.origin===symbol.origin).map(binding=>({module,binding})));
 if(matches.length!==1)return relationFailure('unresolved','A source kind has no unique independently admitted semantic interface','semantics',symbol.origin);
 const {module,binding}=matches[0],lock=graph.environment.lock?.[module.name],digest=interfaceDigest(module),meaning={origin:binding.origin,revision:module.revision,scope:module.origin};
 if(!lock||lock.origin!==module.origin||lock.revision!==module.revision||lock.sha256!==digest)return relationFailure('invalid','Semantic interpretation differs from its exact locked dependency','semantics',symbol.origin);
 const signatureScope=graph.nodeScopes.get(node)?.id??symbol.scope.id,sourceScope=signatureScope.endsWith('/signature')?signatureScope.slice(0,signatureScope.lastIndexOf('::')):signatureScope;
 const classical=symbol.origin===standardOrigin('Relations','Classical');
 if(classical&&typeof resolveLockedInterface(symbol.origin,graph.environment,standardInterfaces())==='string'&&
    typeof resolveLockedInterface(symbol.origin,graph.environment,executionInterfaces())==='string')
  return relationFailure('invalid','The Classical publication does not match its standard or execution interface','semantics',symbol.origin);
 const supplied=(options.kinds??[]).filter(k=>k.reference.origin===symbol.origin);
 if(supplied.length>1)return relationFailure('invalid','Multiple independently supplied interpretations compete for one source kind','semantics',symbol.origin);
 if(supplied.length){
  const kind=supplied[0];
  if(referenceKey(kind.reference)!==referenceKey(meaning)||kind.providerDigest!==digest)return relationFailure('invalid','Kind metadata differs from the exact selected interface and revision','semantics',symbol.origin);
  if(!kind.consumerScopes.includes(signatureScope)&&!kind.consumerScopes.includes(sourceScope))return relationFailure('unresolved','Kind metadata is outside its admitted source scope','semantics',symbol.origin);
  const selected=kind.schemas?.[origin];
  if(selected&&selected.sourceDigest!==sourceDigest)return relationFailure('invalid','Kind schema metadata targets a different source definition','semantics',origin);
  if(kind.interpretation==='classical'&&symbol.origin!==standardOrigin('Relations','Classical'))return relationFailure('unresolved','This non-Classical kind requires its own declared assignment procedure','semantics',symbol.origin);
  if(classical&&kind.interpretation!=='classical')return relationFailure('invalid','A provider cannot replace the selected Classical interpretation','semantics',origin);
  if((selected?.program!==undefined&&kind.interpretation!=='finite-ground-stable')||
     (selected?.extension!==undefined&&kind.interpretation!=='finite-extension'))
   return relationFailure('invalid','Model definition conflicts with the declared assignment procedure','semantics',origin);
  const published=binding.relationModels;
  if(kind.interpretation==='finite-extension'&&!published)return relationFailure('unresolved','A supplied set of rows has no independent locked definition','semantics',origin);
  if(published){
   if(published.interpretation!==kind.interpretation)return relationFailure('invalid','The locked model interpretation was changed','semantics',origin);
   if(!selected||!published.schemas?.[origin])return relationFailure('unresolved','No model contract is published for this schema','semantics',origin);
   if(published.schemas[origin]!==relationDigest(selected))return relationFailure('invalid','Model evidence does not match the published source contract','semantics',origin);
  }
  if(!['classical','finite-ground-stable','finite-extension'].includes(kind.interpretation))return relationFailure('unresolved','No native interpretation procedure is admitted for this kind','semantics',symbol.origin);
  return relationEstablished({kind,meaning});
 }
 const canonical=standardInterfaces().modules.find(m=>m.name==='Relations')?.bindings.find(b=>b.name==='Classical');
 if(symbol.origin!==canonical?.origin||relationDigest(binding)!==relationDigest(canonical))return relationFailure('unresolved','Relationship kind has no admitted assignment interpretation','semantics',symbol.origin);
 return relationEstablished({kind:{reference:meaning,providerDigest:digest,consumerScopes:[signatureScope,sourceScope],interpretation:'classical'},meaning});
}

function boundDescriptor(state:SchemaState,type:TypeTerm):RelationResult<TypeTerm> {
 const graph=state.graph;
 if(type.tag==='rigid'||type.tag==='unknown'||type.tag==='meta'||type.tag==='proposition')return relationFailure('invalid','Generic relation arguments must be complete admitted descriptors','generic-formation');
 if(type.tag==='callable'){
  if(type.generics.length)return relationFailure('unresolved','Generic callable descriptor requires its explicit instantiated interface','generic-formation');
  for(const part of [...type.parameters,type.result]){const valid=boundDescriptor(state,part);if(valid.status!=='established')return valid;}
  if(type.effects.some(origin=>graph.symbols.get(origin)?.category!=='effect')||type.category!=='operation'&&type.effects.length)return relationFailure('invalid','Callable relation descriptor has an undeclared effect interface','generic-formation');
  return relationEstablished(type);
 }
 if(type.tag==='atom'){
  const symbol=graph.symbols.get(type.origin);
  if(!symbol||!['type','record','variant','alias','axis','structure','kind'].includes(symbol.category))return relationFailure('invalid','Generic argument names no admitted descriptor origin','generic-formation',type.origin);
  const expected=symbol.external?.kind??state.stat.declarations.find(d=>d.origin===type.origin)?.type.kind??TYPE;
  if(kindKey(expected)!==kindKey(type.kind))return relationFailure('invalid','Generic argument carries a different kind from its admitted origin','generic-formation',type.origin);
  return relationEstablished(type);
 }
 const head=boundDescriptor(state,type.head);if(head.status!=='established')return head;
 let kind=head.value!.kind;
 for(const argument of type.arguments){const actual=boundDescriptor(state,argument);if(actual.status!=='established')return actual;if(kind.tag!=='arrow'||kindKey(kind.from)!==kindKey(argument.kind))return relationFailure('invalid','Generic descriptor application has incompatible argument kinds','generic-formation');kind=kind.to;}
 return kindKey(kind)===kindKey(type.kind)?relationEstablished(type):relationFailure('invalid','Generic descriptor application has an incorrect resulting kind','generic-formation');
}
function substitutionFor(state:SchemaState,arguments_:Readonly<Record<string,TypeTerm>>|readonly TypeTerm[]):RelationResult<ReadonlyMap<string,TypeTerm>> {
 const parameters=state.declaration.generics??[],result=new Map<string,TypeTerm>();
 if(Array.isArray(arguments_)){
  if(arguments_.length!==parameters.length)return relationFailure('invalid','Relation instance has the wrong number of generic arguments','generic-formation');
  for(let i=0;i<parameters.length;i++)result.set(parameters[i].origin,arguments_[i]);
 }else{
  const supplied=arguments_ as Readonly<Record<string,TypeTerm>>,used=new Set<string>();
  for(const parameter of parameters){
   const byOrigin=Object.hasOwn(supplied,parameter.origin),byName=Object.hasOwn(supplied,parameter.name);
   if(byOrigin&&byName)return relationFailure('invalid','Generic argument was supplied twice by name and origin','generic-formation',parameter.name);
   const key=byOrigin?parameter.origin:parameter.name;if(!Object.hasOwn(supplied,key))return relationFailure('unresolved','A generic relation descriptor has not been supplied','generic-formation',parameter.name);
   result.set(parameter.origin,supplied[key]);used.add(key);
  }
  if(Object.keys(supplied).some(k=>!used.has(k)))return relationFailure('invalid','Relation instance supplies an undeclared generic argument','generic-formation');
 }
 for(const parameter of parameters){const argument=result.get(parameter.origin)!,valid=boundDescriptor(state,argument);if(valid.status!=='established')return {status:valid.status,reason:valid.reason,obligations:valid.obligations};if(kindKey(argument.kind)!==kindKey(parameter.kind))return relationFailure('invalid','Relation generic argument has a different admitted kind','generic-formation',parameter.name);}
 return relationEstablished(result);
}
function nativeResult(evaluation:NativeEvaluation,role:string,subject:string):RelationResult<NativeValue> {
 if(evaluation.status!=='established'||!evaluation.value)return relationFailure(evaluation.status==='engine-failure'?'engine-failure':'unresolved',evaluation.reason??'Required source observation has not been established',role,subject);
 return relationEstablished(evaluation.value);
}
function instance(state:SchemaState,arguments_:Readonly<Record<string,TypeTerm>>|readonly TypeTerm[]):RelationResult<RelationSchema> {
 if(relationDigest(state.node)!==state.sourceFingerprint||relationDigest(state.graph.environment)!==state.environmentFingerprint)return relationFailure('invalid','Source declaration or selected dependency changed after checked formation','source-identity',state.symbol.origin);
 const substitution=substitutionFor(state,arguments_);if(substitution.status!=='established')return {status:substitution.status,reason:substitution.reason,obligations:substitution.obligations};
 const substitutions=substitution.value!,metadata=state.kind.schemas?.[state.symbol.origin],fieldTypes=new Map(state.fields.map(f=>[f.declaration.name,substitute(f.declaration.type,substitutions)]));
 const fields:RelationField[]=state.fields.map(f=>({name:f.declaration.name,origin:f.declaration.origin,type:termKey(fieldTypes.get(f.declaration.name)!),role:f.role,...(metadata?.equalities?.[f.declaration.name]?{equality:metadata.equalities[f.declaration.name]}:{})}));
 if(fields.some(f=>f.type.includes('unknown(')||f.type.startsWith('?')||f.type.startsWith('$')))return relationFailure('unresolved','A relation term descriptor remains unresolved after generic substitution','generic-formation');
 const definitions=metadata?.observations??[],observers:Record<string,RelationObserver>={},observations=state.observations.map(o=>({name:o.declaration.name,type:termKey(substitute(o.declaration.type,substitutions)),...(definitions.find(d=>d.name===o.declaration.name)?.equality?{equality:definitions.find(d=>d.name===o.declaration.name)!.equality}:{})}));
 if(new Set(definitions.map(d=>d.name)).size!==definitions.length||definitions.some(d=>!observations.some(o=>o.name===d.name)))return relationFailure('invalid','Kind observation metadata contains duplicate or undeclared observations','observation-formation');
 for(const observation of observations){
  const definition=definitions.find(d=>d.name===observation.name);
  if(!definition)return relationFailure('unresolved','Declared observation has no kind-defined interpretation','observation-formation',observation.name);
  if('projection' in definition){
   const field=fields.find(f=>f.name===definition.projection);if(!field||field.type!==observation.type)return relationFailure('invalid','Kind observation projection differs from its declared term descriptor','observation-formation',observation.name);
   observers[observation.name]=assignment=>relationEstablished(assignment[definition.projection]);
  }else{
   const callable=definition.callable,arguments_=definition.arguments.map(name=>fields.find(f=>f.name===name));
   if(arguments_.some(a=>!a)||arguments_.length!==callable.parameterTypes.length||arguments_.some((a,i)=>a!.type!==callable.parameterTypes[i])||callable.resultType!==observation.type)return relationFailure('invalid','Kind observation callable has a different exact parameter or result descriptor','observation-formation',observation.name);
   const matches=state.graph.environment.modules.flatMap(module=>module.bindings.filter(binding=>binding.origin===callable.reference.origin).map(binding=>({module,binding})));
   if(matches.length!==1||matches[0].binding.category!=='fn'||matches[0].module.revision!==callable.reference.revision||matches[0].module.origin!==callable.reference.scope)return relationFailure('invalid','Observation callable is not the selected imported pure interface','observation-formation',observation.name);
   const declared=matches[0].binding.type,typeArguments=new Map<string,TypeTerm>(),usedArguments=new Set<string>();
   if(declared?.tag!=='callable'||declared.category!=='fn'||declared.effects.length)return relationFailure('invalid','Observation interface has no exact pure callable signature','observation-formation',observation.name);
   for(const generic of declared.generics){const supplied=definition.typeArguments??{},key=Object.hasOwn(supplied,generic.origin)?generic.origin:generic.name,argument=supplied[key]&&substitute(supplied[key],substitutions);if(!argument)return relationFailure('unresolved','Generic observation callable has no selected descriptor argument','observation-formation',generic.name);const formed=boundDescriptor(state,argument);if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};if(kindKey(argument.kind)!==kindKey(generic.kind))return relationFailure('invalid','Observation callable generic argument has a different kind','observation-formation',generic.name);typeArguments.set(generic.origin,argument);usedArguments.add(key);}
   if(Object.keys(definition.typeArguments??{}).some(key=>!usedArguments.has(key)))return relationFailure('invalid','Observation callable supplied an undeclared generic argument','observation-formation',observation.name);
   const signature=substitute(declared,typeArguments);
   if(signature.tag!=='callable'||signature.parameters.length!==callable.parameterTypes.length||signature.parameters.some((p,i)=>termKey(p)!==callable.parameterTypes[i])||termKey(signature.result)!==callable.resultType)return relationFailure('invalid','Observation callable metadata differs from the exact locked signature','observation-formation',observation.name);
   observers[observation.name]=(assignment,context)=>{
    const values=definition.arguments.map(name=>assignment[name]),builtIn=evaluateNativeInterface(callable.reference.origin,values,context.native);
    if(builtIn.status==='established')return nativeResult(builtIn,'observation',observation.name);
    const supplied=invokeDimensionalCallback(callable,values,{native:context.native,values:{}});return supplied.status==='established'?relationEstablished(supplied.value!):relationFailure(supplied.status==='engine-failure'?'engine-failure':supplied.status==='invalid'?'invalid':'unresolved',supplied.reason??'Declared observation is not established','observation',observation.name);
   };
  }
 }
 const typedExpressions=state.fields.some(f=>f.node.body)||state.conditions.some(c=>c.body);
 if(typedExpressions&&!state.options.evaluate)return relationFailure('unresolved','Checked source expressions have no native source evaluation context','source-evaluation');
 const admit=(context:RelationContext):RelationResult<true>=>{
  if(relationDigest(state.node)!==state.sourceFingerprint||relationDigest(state.graph.environment)!==state.environmentFingerprint)
   return relationFailure('invalid','Source or provider changed after formation','source-identity');
  if(relationDigest(context.native.environment)!==state.environmentFingerprint)
   return relationFailure('unresolved','The consumer lacks the exact checked interpretation environment','semantics',state.symbol.origin);
  if(typedExpressions&&(!state.options.evaluate||!ownsCheckedExpression(state.graph,state.stat,state.node,state.options.evaluate)))
   return relationFailure('unresolved','The joint conditions require their original checked source evaluator','source-evaluation');
  return relationEstablished(true);
 };
 const evaluate=(assignment:RelationAssignment,context:RelationContext):RelationResult<boolean>=>{
  const bindings=new Map(state.fields.map(f=>[f.declaration.origin,assignment[f.declaration.name]])),pending:RelationResult<unknown>[]=[];let falseCondition=false;
  for(const field of state.fields){
   if(!field.node.body)continue;
   const evaluation=nativeResult(state.options.evaluate!(field.node.body,bindings,fieldTypes.get(field.declaration.name),substitutions),'term-equation',field.declaration.origin);
   if(evaluation.status!=='established'){pending.push(evaluation);continue;}
   const error=validateDimensionalDatum(evaluation.value!,termKey(fieldTypes.get(field.declaration.name)!));if(error)return relationFailure('engine-failure',error,'term-equation',field.declaration.origin);
   const equality=compareRelationValues(assignment[field.declaration.name],evaluation.value!,context,metadata?.equalities?.[field.declaration.name]);
   if(equality.status==='established'){if(!equality.value)falseCondition=true;}else pending.push(equality);
  }
  for(const condition of state.conditions){
   if(!condition.body)return relationFailure('invalid','A condition has no formed expression','condition',condition.name);
   const evaluation=nativeResult(state.options.evaluate!(condition.body,bindings,PROPOSITION,substitutions),'condition',condition.name!);
   if(evaluation.status!=='established'){pending.push(evaluation);continue;}
   if(evaluation.value?.tag!=='boolean')return relationFailure('engine-failure','A formed condition did not produce a Boolean proposition observation','condition',condition.name);
   if(!evaluation.value.value)falseCondition=true;
  }
  const failed=pending.find(p=>p.status==='invalid'||p.status==='engine-failure');if(failed)return {status:failed.status,reason:failed.reason,obligations:failed.obligations};
  if(falseCondition)return relationEstablished(false);
  return pending.length?{status:'unresolved',reason:'Relation assignment retains unmet formation or observation requirements',obligations:pending.flatMap(p=>p.obligations)}:relationEstablished(true);
 };
 const sourceScope=state.symbol.scope.id,description:RelationDescription={reference:{origin:state.symbol.origin,revision:state.record.sourceDigest,scope:sourceScope},meaning:state.meaning,sourceDigest:relationDigest([state.record.sourceDigest,[...substitutions].map(([key,value])=>[key,termKey(value)]).sort((a,b)=>lexical(String(a[0]),String(b[0]))),metadata??null]),fields,observations,consumerScopes:state.options.consumerScopes??[sourceScope,state.record.scope]};
 if(state.kind.interpretation==='classical'){
  const formed=formClassicalRelation(description,{admit,evaluate,observe:observers});
  if(formed.value)integerSources.set(formed.value,state);
  return formed;
 }
 // The occurrence reference must distinguish definitions of the same source
 // under different locked providers, type instances and assignment procedures.
 description.reference={...description.reference,revision:relationDigest([description.sourceDigest,state.kind.providerDigest,state.meaning,state.kind.interpretation])};
 if(state.kind.interpretation==='finite-extension'){
  if(!metadata?.extension)return relationFailure('unresolved','The complete defining extension was not supplied','model-formation');
  return formModelExtension(description,metadata.extension,{admit,evaluate,observe:observers});
 }
 if(!metadata?.program)return relationFailure('unresolved','Stable kind instance has no declared complete ground program','stable-formation');
 return formFiniteStableRelation(description,metadata.program,{admit,evaluate,observe:observers});
}

export function inspectSourceRelations(graph:BindingGraph,staticResult:StaticResult,options:SourceRelationOptions={}):SourceRelationReport {
 const records:SourceRelationRecord[]=[],states=new Map<string,SchemaState>(),fixed=frozenOptions(options),environmentFingerprint=relationDigest(graph.environment);
 for(const symbol of [...graph.symbols.values()].filter(s=>s.category==='relation'&&s.node).sort((a,b)=>lexical(a.origin,b.origin))){
  const node=symbol.node!,source=graph.sources.find(s=>s.source===symbol.source),sourceDigest=source?.sourceSha256??'',declaration=staticResult.declarations.find(d=>d.origin===symbol.origin),scope=graph.nodeScopes.get(node)?.id??symbol.scope.id;
  let record:SourceRelationRecord={origin:symbol.origin,source:symbol.source,scope,span:{...node.span},sourceDigest,status:'unresolved',generics:declaration?.generics??[],fields:[],conditions:[],observations:[]};
  if(staticResult.status!=='checked'||!declaration||!sourceDigest){records.push(failureRecord(record,staticResult.status==='engine-failure'?'engine-failure':staticResult.status==='unresolved'?'unresolved':'invalid','Relation formation requires the exact successfully checked source programme'));continue;}
  if(!staticResult.sources.some(s=>s.source===symbol.source&&s.sha256===sourceDigest)){records.push(failureRecord(record,'invalid','Static source identity does not match the relation source'));continue;}
  const items=[...(node.parameters??[]).filter(n=>n.kind==='parameter'),...(node.children??[]).filter(n=>n.kind==='term'||n.kind==='observation')],fields:SchemaState['fields']=[],observations:SchemaState['observations']=[];
  let malformed=false;
  for(const item of items){const declared=graph.declarations.get(item),typed=declared&&staticResult.declarations.find(d=>d.origin===declared.origin);if(!typed){malformed=true;break;}if(item.kind==='observation')observations.push({node:item,declaration:typed});else fields.push({node:item,declaration:typed,role:item.kind==='term'?'term':'parameter'});}
  const conditions=(node.children??[]).filter(n=>n.kind==='condition');
  record={...record,fields:fields.map(f=>({name:f.declaration.name,origin:f.declaration.origin,type:termKey(f.declaration.type),role:f.role})),conditions:conditions.map(c=>c.name!),observations:observations.map(o=>({name:o.declaration.name,type:termKey(o.declaration.type)}))};
  if(malformed){records.push(failureRecord(record,'invalid','A declared relation quantity has no checked descriptor'));continue;}
  const selected=selectedKind(graph,node,symbol.origin,sourceDigest,fixed);
  if(selected.status!=='established'){records.push(failureRecord(record,selected.status,selected.reason!));continue;}
  record={...record,meaning:selected.value!.meaning};
  const kind=selected.value!.kind,metadata=kind.schemas?.[symbol.origin];
  if(Object.keys(metadata?.equalities??{}).some(k=>!fields.some(f=>f.declaration.name===k))){
   records.push(failureRecord(record,'invalid','Equality metadata names an undeclared field'));continue;
  }
  if(kind.interpretation==='finite-extension'&&metadata?.extension?.coverage!=='complete'){
   records.push(failureRecord(record,'unresolved','Only a complete defining extension determines model membership'));continue;
  }
  if(kind.interpretation==='finite-ground-stable'){
   if(!metadata?.program){records.push(failureRecord(record,'unresolved','Stable kind instance has no declared ground program'));continue;}
   const formed=validateFiniteStableProgram(metadata.program);if(formed.status!=='established'){records.push(failureRecord(record,formed.status,formed.reason!));continue;}
   const atoms=formed.value!.atoms;
   if(atoms.length!==fields.length||fields.some(({declaration:d})=>!atoms.includes(d.name)||metadata.equalities?.[d.name]||
      (d.type.tag!=='rigid'&&termKey(d.type)!=='@'+standardOrigin('Core','Boolean')))){
    records.push(failureRecord(record,'invalid','Each declared atom needs exactly one Boolean parameter or term with ordinary equality'));continue;
   }
  }
  const state:SchemaState={graph,stat:staticResult,symbol,node,record,declaration,fields,observations,conditions,kind,meaning:selected.value!.meaning,options:fixed,sourceFingerprint:relationDigest(node),environmentFingerprint};
  if(declaration.generics.length){
   // Generic declaration formation is distinct from choosing an actual type.
   if(observations.some(o=>!metadata?.observations?.some(d=>d.name===o.declaration.name))){records.push(failureRecord(record,'unresolved','A generic observation lacks its selected kind interpretation'));continue;}
   if((fields.some(f=>f.node.body)||conditions.length)&&!fixed.evaluate){records.push(failureRecord(record,'unresolved','Checked source expressions have no native source evaluation context'));continue;}
   record={...record,status:'established'};
  }else{
   const formed=instance(state,[]);record=formed.status==='established'?{...record,status:'established',target:formed.value!.key}:failureRecord(record,formed.status,formed.reason!);
  }
  state.record=record;records.push(record);if(record.status==='established')states.set(symbol.origin,state);
 }
 const report:SourceRelationReport=relationFreeze({schema:'pollyaxis.source-relations/1',status:combinedStatus(records),relations:records,capabilityGaps:records.filter(r=>r.status==='unresolved').map(r=>`${r.origin}: ${r.reason}`)});reports.set(report,states);return report;
}
// Receipt for the exact checked declaration and generic instantiation. Merely
// supplying a host schema with the same digest cannot replace its evaluator.
const sourceOwners=new WeakMap<RelationSchema,SourceRelationReport>();
export const ownsSourceRelation=(report:SourceRelationReport,schema:RelationSchema)=>sourceOwners.get(schema)===report;
export function sourceRelation(report:SourceRelationReport,origin:string,arguments_:Readonly<Record<string,TypeTerm>>|readonly TypeTerm[]={}):RelationResult<RelationSchema> {
 const states=reports.get(report);if(!states)return relationFailure('invalid','The source relation report has no retained checked interpretation','source-identity');
 const state=states.get(origin);if(!state){const record=report.relations.find(r=>r.origin===origin);return relationFailure(record?.status==='engine-failure'?'engine-failure':record?.status==='invalid'?'invalid':'unresolved',record?.reason??'Requested source relation is not formed','source-formation',origin);}
 const formed=instance(state,arguments_);if(formed.value)sourceOwners.set(formed.value,report);return formed;
}
export function solveSourceRelation(report:SourceRelationReport,origin:string,query:RelationQuery,context:RelationContext,arguments_:Readonly<Record<string,TypeTerm>>|readonly TypeTerm[]={}):RelationQueryResult {
 const formed=sourceRelation(report,origin,arguments_);
 if(formed.status!=='established')return {status:formed.status,outcome:formed.status==='invalid'?'invalid':formed.status==='engine-failure'?'engine-failure':'unresolved',claim:query.claim,witnesses:[],observations:[],reason:formed.reason,obligations:formed.obligations};
 return solveRelation(formed.value!,query,context);
}

// Only schemas constructed above have an inspectable checked source. No caller
// can attach an equation system to a schema by supplying a digest or callback.
const integerSources=new WeakMap<RelationSchema,SchemaState>();
type IntegerModel={rows:bigint[][];projection:number[]};
class OutsideIntegerProfile extends Error {}

export function checkedIntegerModel(schema:RelationSchema,requested:readonly string[],context:RelationContext):RelationResult<IntegerModel> {
 const state=integerSources.get(schema);
 const unsupported=(message:string)=>relationFailure<IntegerModel>('unresolved',message,'symbolic-interpretation',schema.key);
 if(!state)return unsupported('No checked classical source for symbolic elimination');
 const {graph,stat,options}=state, environment=graph.environment;
 if(relationDigest(state.node)!==state.sourceFingerprint||relationDigest(environment)!==state.environmentFingerprint)
  return relationFailure('invalid','Source or locked interpretation changed','source-identity');
 if(relationDigest(context.native.environment)!==state.environmentFingerprint)return unsupported('Query environment differs from the checked source');
 if(!options.evaluate||!ownsCheckedExpression(graph,stat,state.node,options.evaluate))
  return unsupported('Symbolic evaluation needs the original checked expression interpreter');
 const type='@'+standardOrigin('Core','Integer'),standard=standardInterfaces();
 for(const origin of [standardOrigin('Core','Integer'),standardOrigin('Relations','Classical')]){
  const binding=resolveLockedInterface(origin,environment,standard);
  if(typeof binding==='string'&&typeof resolveLockedInterface(origin,environment,executionInterfaces())==='string')return unsupported(binding);
 }
 if(schema.fields.some(f=>f.type!==type||f.equality))return unsupported('Requires exact Core::Integer fields and built-in integer equality');
 const definitions=state.kind.schemas?.[state.symbol.origin]?.observations??[],projection:number[]=[];
 for(const name of requested){
  const def=definitions.find(d=>d.name===name);
  if(def&&(!('projection' in def)||def.equality))return unsupported('No integer projection theorem for this observation or equality');
  const index=schema.fields.findIndex(f=>f.name===(def?.projection??name));
  if(index<0)return unsupported('Missing projection');
  projection.push(index);
 }
 const n=schema.fields.length,zero=()=>Array<bigint>(n+1).fill(0n);
 const combine=(a:bigint[],b:bigint[],k:bigint)=>a.map((v,i)=>v+k*b[i]);
 const constant=(a:bigint[])=>a.slice(0,n).every(v=>v===0n);
 function linear(node:SyntaxNode,depth=0):bigint[]{
  if(depth>150)throw new OutsideIntegerProfile('Source extraction depth exhausted');
  const children=node.children??[];
  if(node.kind==='group'&&children.length===1)return linear(children[0],depth+1);
  if(node.kind==='reference'||node.kind==='identifier'){
   const origin=resolved(graph,node)?.origin,index=schema.fields.findIndex(f=>f.origin===origin);
   if(index>=0){const a=zero();a[index]=1n;return a;}
  }
  if(node.kind==='literal'&&node.literalKind==='NUMBER'){
   const literal=parseNativeNumericLiteral(node.value??'',type,context.native);
   if(literal.status==='established'&&literal.value?.tag==='integer'){
    const a=zero();a[n]=literal.value.value;return a;
   }
   throw new OutsideIntegerProfile(literal.reason??'Missing exact literal meaning');
  }
  if(node.kind==='call'&&children.length===3){
   const origin=resolved(graph,children[0])?.origin;
   if(origin&&typeof nativeInterfaceAuthority(origin,environment)!=='string'){
    const a=linear(children[1],depth+1),b=linear(children[2],depth+1);
    if(origin===standardOrigin('Integer','add'))return combine(a,b,1n);
    if(origin===standardOrigin('Integer','subtract'))return combine(a,b,-1n);
    if(origin===standardOrigin('Integer','multiply')){
     if(constant(a))return b.map(v=>v*a[n]);
     if(constant(b))return a.map(v=>v*b[n]);
    }
   }
  }
  throw new OutsideIntegerProfile('No authorised affine rule for the complete source expression');
 }
 const rows:bigint[][]=[];
 try{
  for(const {node,declaration} of state.fields){
   if(!node.body)continue;
   const i=schema.fields.findIndex(f=>f.origin===declaration.origin);
   if(i<0)return relationFailure('invalid','Equation lost its checked field origin','source-identity');
   const row=linear(node.body);
   row[i]-=1n;row[n]=-row[n];rows.push(row);
  }
  for(const condition of state.conditions){
   const b=condition.body;
   if(b?.kind!=='literal'||b.literalKind!=='BOOLEAN'||!['true','false'].includes(b.value??''))return unsupported('No affine theorem for this source condition');
   if(b.value==='false'){const row=zero();row[n]=1n;rows.push(row);}
  }
 }catch(error){
  if(error instanceof OutsideIntegerProfile)return unsupported(error.message);
  return relationFailure('engine-failure',String(error),'symbolic-extraction');
 }
 return relationEstablished({rows,projection});
}

/** Section 9. A model observation may justify exactly this scoped proposition.
 * Default-negative rule premises are never exported as independent facts.
 * Re-evaluate in the supplied configuration instead of trusting result objects.
 */
export type ModelProposition=
 |{test:'exists'|'absent'}
 |{test:'some'|'every';field:string;value:boolean};
export type ModelJudgement={
 proposition:ModelProposition;status:RelationStatus;reason?:string;
 // A false proposition has positive counterevidence. Invalid, unresolved and
 // operational failure carry no truth value.
 truth?:boolean;basis?:'witness'|'exhaustion';
 target?:string;meaning?:NativeReference;interpretation?:RelationSchema['interpretation'];
 source?:NativeReference;scope?:NativeReference;bindings?:RelationAssignment;
 result?:RelationQueryResult;obligations:RelationResult<unknown>['obligations'];
};
export function judgeSourceModels(report:SourceRelationReport,origin:string,
 request:Omit<RelationQuery,'claim'|'observations'>,context:RelationContext,statement:ModelProposition,
 arguments_:Readonly<Record<string,TypeTerm>>|readonly TypeTerm[]={}):ModelJudgement {
 try{
  const proposition=relationFreeze(statement),formed=sourceRelation(report,origin,arguments_);
  if(!formed.value)return relationFreeze({proposition,status:formed.status,reason:formed.reason,obligations:formed.obligations});
  const schema=formed.value,scope=relationFreeze(request.scope),bindings=relationFreeze(request.supplied??{});
  const base={proposition,target:schema.key,source:schema.reference,meaning:schema.meaning,interpretation:schema.interpretation,scope,bindings};
  const observable=proposition.test==='every'||proposition.test==='some';
  const field=observable?schema.fields.find(f=>f.name===proposition.field):undefined;
  if(observable?(!field||field.equality||field.type!=='@'+standardOrigin('Core','Boolean')||typeof proposition.value!=='boolean'):
     proposition.test!=='exists'&&proposition.test!=='absent'){
   return relationFreeze({...base,...relationFailure<never>('invalid','A model proposition needs a selected quantifier and exact Boolean field','model-proposition')});
  }
  const result=solveRelation(schema,{scope,domains:request.domains,supplied:bindings,
   observations:observable?[proposition.field]:[],claim:observable?'complete':'none',
   maxAssignments:request.maxAssignments,maxResults:request.maxResults},context);
  const record={...base,result,obligations:result.obligations};
  if(result.status==='invalid'||result.status==='engine-failure')return relationFreeze({...record,status:result.status,reason:result.reason});
  const decide=(truth:boolean,basis:'witness'|'exhaustion'):ModelJudgement=>relationFreeze({...record,status:truth?'established':'refuted',truth,basis});
  if(observable){
   const some=proposition.test==='some';
   for(const row of result.observations){
    const v=row[proposition.field];
    if(v?.tag!=='boolean')return relationFreeze({...record,status:'invalid',reason:'A non-Boolean value cannot justify a model predicate'});
    if((v.value===proposition.value)===some)return decide(some,'witness');
   }
   if(result.status==='established'&&result.outcome==='complete')return decide(!some,'exhaustion');
  }else{
   if(result.witnesses.length)return decide(proposition.test==='exists','witness');
   if(result.outcome==='no-solution')return decide(proposition.test==='absent','exhaustion');
  }
  return relationFreeze({...record,status:'unresolved',reason:result.reason??'Model coverage is insufficient'});
 }catch(error){return {proposition:statement,...relationFailure<never>('engine-failure',String(error),'model-proposition')};}
}
