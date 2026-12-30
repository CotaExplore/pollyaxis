/** Explicit J.6/J.7 source dispatch over authenticated native runtime handles.
 * JSON names do not allocate identities or introduce a provider. An independently
 * admitted runtime owns handle contents, exact evidence context and permissions. */
import {randomUUID} from 'node:crypto';
import {executionDescriptor,executionInterfaceAuthority,executionOrigin,executionTermDescriptor,EXECUTION_REVISION} from './execution-interfaces.ts';
import {type NativeCondition,type NativeConsumer,type NativeEvaluation,type NativeReference,type NativeValue} from './interfaces.ts';
import {NativeExecutionMachine,executionConsumerDigest,executionDigest,executionEstablished,executionFailure,executionFreeze,executionReferenceKey,formCollective,isCompleteConfiguration,validExecutionReference,validateConfiguration,type ChangeAssessment,type ChangeContribution,type CollectiveDescription,type CompleteConfiguration,type ConfigurationData,type ExecutionResult,type PreparedIdentity} from './execution.ts';
import {cancelProviderAttempt,completeProviderObservationArguments,executeProvider,executePureProviderObservation,isProviderContract,observeProviderAttempt,providerAttempt,type ProviderContract,type ProviderOutcome,type ProviderObservationCall} from './providers.ts';
import {createStandardValueCodec,WireCodecError,type TypedWireValue,type ValueCodecAuthority} from './value-codec.ts';
import {observeDimensionalValue,type DimensionalEnvironment} from './dimensions.ts';
import {createDimensionalValueCodec,invokeDimensionalExecution} from './execution-dimensions.ts';
import {standardOrigin} from './interfaces.ts';
import type {TypeTerm} from './types.ts';

export type ExecutionRuntimeCall={occurrence:string;scope?:string;type?:TypeTerm;category?:string;effects?:readonly string[];consumer?:NativeConsumer;dimensions?:DimensionalEnvironment;providerObservation?:ProviderObservationCall;declaration?:{origin:string;sourceDigest:string;providerEntry:string}};
export type ProviderSourceBinding={contract:ProviderContract;providerEntry?:string};
export type ExecutionRuntimeOptions={native:NativeConsumer;providers?:readonly ProviderSourceBinding[];trustProfile?:{origin:string;revision:string;sha256:string};allowedTrust?:ReadonlySet<string>;dimensions?:Omit<DimensionalEnvironment,'native'>;dimensionalInvoke?:(origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall)=>NativeEvaluation|undefined};
export type NativeExecutionRuntime={scope:string;identity:string;machine:NativeExecutionMachine;invoke:(origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall)=>NativeEvaluation|undefined;invokeAsync:(origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall)=>Promise<NativeEvaluation|undefined>;observeAsync:(origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall)=>Promise<NativeEvaluation|undefined>;observeValue:(value:NativeValue,observation:string)=>NativeCondition|undefined;cancel:(id:string,reason?:string)=>readonly ExecutionResult<ProviderOutcome>[];observations:()=>unknown;valueCodec:ValueCodecAuthority;providerProfiles:Readonly<Record<string,string>>;trustProfile?:ExecutionRuntimeOptions['trustProfile'];allowedTrust:ReadonlySet<string>;dimensions?:Omit<DimensionalEnvironment,'native'>};
type Category='Contribution'|'Description'|'Configuration'|'Assessment'|'CommitOutcome'|'value'|'resource';
type Slot={category:Category;type:string;value:unknown;token:string;authority?:string;reference?:NativeReference;observation:string};
type DescriptionValue={description:CollectiveDescription;identities:readonly PreparedIdentity[]};
type ConfigurationValue={data:ConfigurationData;snapshot?:CompleteConfiguration};
type RuntimeState={options:ExecutionRuntimeOptions;slots:Map<string,Slot>;providers:Map<string,ProviderSourceBinding>;calls:Map<string,{fingerprint:string;result?:NativeEvaluation;pending?:Promise<NativeEvaluation|undefined>}>;providerOccurrences:Set<string>;outcomes:Map<string,ExecutionResult<ProviderOutcome>>;counter:number};
const runtimes=new WeakMap<NativeExecutionRuntime,RuntimeState>();
const nativeFail=(status:'invalid'|'refuted'|'unresolved'|'engine-failure',reason:string):NativeEvaluation=>({status:status==='invalid'?'refuted':status,category:status==='invalid'?'invalidity':status==='refuted'?'refutation':status==='engine-failure'?'engine-failure':'unsupported',reason,obligations:[],usedInterfaces:[]});
const nativeResult=(value:NativeValue,origin?:string):NativeEvaluation=>({status:'established',value,completion:'returned',obligations:[],usedInterfaces:origin?[{origin,revision:EXECUTION_REVISION,scope:origin.split('::')[0]}]:[]});
const converted=(r:ExecutionResult<unknown>):NativeEvaluation=>nativeFail(r.status==='established'?'invalid':r.status,r.reason??'Native execution did not establish the requested result');
const type=(name:string)=>executionDescriptor('Changes',name);
export const isExecutionRuntime=(runtime:unknown):runtime is NativeExecutionRuntime=>!!runtime&&typeof runtime==='object'&&runtimes.has(runtime as NativeExecutionRuntime);
function store(runtime:NativeExecutionRuntime,category:Category,descriptor:string,value:unknown,options:{reference?:NativeReference;authority?:string;origin?:string;observation?:string}={}):ExecutionResult<NativeValue> {
 const state=runtimes.get(runtime);if(!state||!descriptor)return executionFailure('invalid','No authenticated runtime admits this typed handle','source-runtime');
 const origin=options.origin??`${runtime.identity}:value:${++state.counter}`,old=state.slots.get(origin);
 if(old){if(old.type!==descriptor||old.category!==category||executionDigest(old.value)!==executionDigest(value))return executionFailure('invalid','An existing runtime handle cannot be rebound to different contents or authority','source-runtime');return executionEstablished(Object.freeze({tag:'opaque',type:descriptor,origin,scope:runtime.scope}));}
 const slot:Slot={category,type:descriptor,value,token:randomUUID(),reference:options.reference,authority:options.authority,observation:options.observation??'complete'};state.slots.set(origin,slot);
 return executionEstablished(Object.freeze({tag:'opaque',type:descriptor,origin,scope:runtime.scope}));
}
function slot(runtime:NativeExecutionRuntime,value:NativeValue,category?:Category):Slot|undefined {
 const state=runtimes.get(runtime);if(!state||value?.tag!=='opaque'||value.scope!==runtime.scope)return;const selected=state.slots.get(value.origin);return selected&&selected.type===value.type&&(!category||selected.category===category)?selected:undefined;
}
export function bindExecutionValue(runtime:NativeExecutionRuntime,descriptor:string,value:unknown,observation='complete'):ExecutionResult<NativeValue> {
 // An opaque data representation grants no effect or resource permission.
 try{return store(runtime,'value',descriptor,executionFreeze(value),{observation});}catch(error){return executionFailure('invalid',String(error),'source-runtime');}
}
export function readExecutionValue(runtime:NativeExecutionRuntime,value:NativeValue):ExecutionResult<unknown> {const selected=slot(runtime,value);return selected?executionEstablished(selected.value):executionFailure('invalid','Opaque value has no admitted representation in this exact runtime','source-runtime');}
export function bindExecutionResource(runtime:NativeExecutionRuntime,reference:NativeReference,descriptor:string):ExecutionResult<NativeValue> {
 if(!validExecutionReference(reference)||reference.scope!==runtime.scope||!runtime.machine.current().data.resources.some(r=>executionReferenceKey(r.reference)===executionReferenceKey(reference)))return executionFailure('invalid','Resource handle has no retained exact committed resource origin','source-runtime');
 return store(runtime,'resource',descriptor,executionFreeze(reference),{reference:executionFreeze(reference),origin:reference.origin,observation:'identity'});
}
export function bindExecutionContribution(runtime:NativeExecutionRuntime,contribution:ChangeContribution,identities:readonly PreparedIdentity[]=[]):ExecutionResult<NativeValue> {
 if(!Array.isArray(identities))return executionFailure('invalid','Identity offers must form a sequence','identity');
 for(let i=0;i<identities.length;i++)if(!Object.hasOwn(identities,i))return executionFailure('invalid','Identity offer is missing','identity');
 if(!contribution||typeof contribution!=='object'||'compose' in contribution)return executionFailure('invalid','A contribution handle must identify one source contribution','description');
 const formed=formCollective(contribution);if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};
 return store(runtime,'Contribution',type('Contribution'),Object.freeze({description:formed.value![0],identities:Object.freeze([...identities])}));
}
export function bindExecutionConfiguration(runtime:NativeExecutionRuntime,configuration:CompleteConfiguration|ConfigurationData):ExecutionResult<NativeValue> {
 const snapshot=isCompleteConfiguration(configuration)?configuration:undefined,data=snapshot?.data??configuration as ConfigurationData;
 const formed=validateConfiguration(data,runtime.scope);if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};
 const value:ConfigurationValue=Object.freeze({data:snapshot?snapshot.data:executionFreeze(data),snapshot});return store(runtime,'Configuration',type('Configuration'),value,{authority:executionConsumerDigest(runtime.machine.consumer())});
}
export function readExecutionAssessment(runtime:NativeExecutionRuntime,value:NativeValue):ExecutionResult<ChangeAssessment> {const selected=slot(runtime,value,'Assessment');return selected?executionEstablished(selected.value as ChangeAssessment):executionFailure('invalid','No authentic assessment is retained by this handle','source-runtime');}
export function readExecutionCommitOutcome(runtime:NativeExecutionRuntime,value:NativeValue):ExecutionResult<ExecutionResult<CompleteConfiguration>> {const selected=slot(runtime,value,'CommitOutcome');return selected?executionEstablished(selected.value as ExecutionResult<CompleteConfiguration>):executionFailure('invalid','No authentic commit outcome is retained by this handle','source-runtime');}
function registerReturned(runtime:NativeExecutionRuntime,value:NativeValue):ExecutionResult<boolean> {
 if(value.tag==='opaque'){
  if(slot(runtime,value))return executionEstablished(true);
  const resource=runtime.machine.current().data.resources.find(r=>r.reference.origin===value.origin&&r.reference.scope===value.scope);
  if(resource){const admitted=bindExecutionResource(runtime,resource.reference,value.type);return admitted.status==='established'?executionEstablished(true):{status:admitted.status,reason:admitted.reason,obligations:admitted.obligations};}
  return executionFailure('unresolved','Provider returned an opaque value with no independently admitted observation representation','source-runtime');
 }
 const children=value.tag==='result'?[value.value]:value.tag==='option'?(value.value?[value.value]:[]):value.tag==='list'||value.tag==='finite-set'?value.items:value.tag==='finite-map'?value.entries.flatMap(e=>[e.key,e.value]):[];
 for(const child of children){const admitted=registerReturned(runtime,child);if(admitted.status!=='established')return admitted;}
 return executionEstablished(true);
}
function invoke(runtime:NativeExecutionRuntime,origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall):NativeEvaluation|undefined {
 const state=runtimes.get(runtime);if(!state)return nativeFail('invalid','No authenticated execution runtime exists');
 if(origin===standardOrigin('Dimensions','freshAxis')){
  if(!context.occurrence)return nativeFail('invalid','Fresh axis creation requires an identified source occurrence');
  const fingerprint=executionDigest([origin,args]),old=state.calls.get(context.occurrence);
  if(old)return old.fingerprint===fingerprint?old.result??nativeFail('unresolved','Axis creation is pending'):nativeFail('invalid','Identified axis creation occurrence was rebound');
  const dimensional=invokeDimensionalExecution(origin,args,runtime.machine,context,state.options.dimensions?.values);
  if(dimensional){state.calls.set(context.occurrence,{fingerprint,result:dimensional});return dimensional;}
 }
 const changeNames=['contribute','compose','assess','commit'],change=changeNames.find(name=>origin===executionOrigin('Changes',name)),describe=origin===executionOrigin('Errors','describe');
 // A host extension cannot intercept the four exact Changes constructors and operations.
 if(!change){
  const dimensional=state.options.dimensionalInvoke?.(origin,args,context);if(dimensional)return dimensional;
  if(state.providers.has(origin))return;
 }
 if(!change&&!describe)return;
 const authority=executionInterfaceAuthority(origin,context.consumer?.environment??state.options.native.environment);if(typeof authority==='string')return nativeFail('unresolved',authority);
 if(describe){if(args.length!==1)return nativeFail('invalid','Application error description requires its one exact declared argument');const error=slot(runtime,args[0],'value');if(!error||error.type!==executionDescriptor('Errors','ApplicationError'))return nativeFail('invalid','No admitted application-error observation contract applies');const payload=error.value;if(typeof payload==='string')return nativeResult({tag:'text',value:payload},origin);if(payload&&typeof payload==='object'&&'tag' in payload&&(payload as NativeValue).tag==='text')return nativeResult(payload as NativeValue,origin);return nativeFail('unresolved','Application-error interface supplies no admitted text description');}
 if(change==='contribute'){
  const contribution=args.length===1&&slot(runtime,args[0],'Contribution');if(!contribution)return nativeFail('invalid','Contribution argument has no admitted scoped source construct');const result=store(runtime,'Description',type('Description'),contribution.value);return result.status==='established'?nativeResult(result.value!,origin):converted(result);
 }
 if(change==='compose'){
  if(args.length!==2)return nativeFail('invalid','Composition requires two symbolic descriptions');
  const items=args.map(value=>slot(runtime,value,'Description'));if(items.some(item=>!item))return nativeFail('invalid','Composition contains a forged or foreign description');
  const values=items.map(item=>item!.value as DescriptionValue),description={compose:values.map(value=>value.description)},formed=formCollective(description);if(formed.status!=='established')return converted(formed);
  const result=store(runtime,'Description',type('Description'),Object.freeze({description:Object.freeze({compose:formed.value!}),identities:Object.freeze(values.flatMap(value=>[...value.identities]))}));return result.status==='established'?nativeResult(result.value!,origin):converted(result);
 }
 if(change==='assess'){
  if(args.length!==3)return nativeFail('invalid','Assessment requires explicit starting configuration, complete description and resulting configuration');
  const before=slot(runtime,args[0],'Configuration'),description=slot(runtime,args[1],'Description'),after=slot(runtime,args[2],'Configuration');
  if(!before||!description||!after)return nativeFail('invalid','Assessment arguments have no exact admitted configuration or description');
  const consumer=executionConsumerDigest(runtime.machine.consumer());if(before.authority!==consumer||after.authority!==consumer)return nativeFail('unresolved','Immutable configuration handles belong to a different evidence-authority context');
  const starting=before.value as ConfigurationValue,resulting=after.value as ConfigurationValue,descriptionValue=description.value as DescriptionValue;
  if(!starting.snapshot)return nativeFail('invalid','Starting configuration handle is not an admitted immutable snapshot');
  const prepared=runtime.machine.prepareFrom(starting.snapshot,descriptionValue.description,resulting.data,descriptionValue.identities);if(prepared.status!=='established')return converted(prepared);
  const assessed=runtime.machine.assess(prepared.value!),result=store(runtime,'Assessment',type('Assessment'),assessed);return result.status==='established'?nativeResult(result.value!,origin):converted(result);
 }
 if(change==='commit'){
  if(args.length!==1||!context.occurrence)return nativeFail('invalid','Commit requires one scoped assessment and an identified invocation');
  if(context.category!==undefined&&context.category!=='operation'||context.effects&&!context.effects.includes(executionOrigin('Changes','ChangeEffect')))return nativeFail('invalid','Complete commit requires its checked operation/effect context');
  const assessment=slot(runtime,args[0],'Assessment');if(!assessment)return nativeFail('invalid','Commit argument is not an authenticated assessment');
  const fingerprint=executionDigest([origin,args]),old=state.calls.get(context.occurrence);if(old)return old.fingerprint===fingerprint?old.result??nativeFail('unresolved','Complete commit is pending'):nativeFail('invalid','Identified commit occurrence was rebound');
  const committed=runtime.machine.commit(assessment.value as ChangeAssessment),result=store(runtime,'CommitOutcome',type('CommitOutcome'),committed),returned=result.status==='established'?nativeResult(result.value!,origin):converted(result);state.calls.set(context.occurrence,{fingerprint,result:returned});return returned;
 }
 return;
}
async function invokeAsync(runtime:NativeExecutionRuntime,origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall):Promise<NativeEvaluation|undefined> {
 const state=runtimes.get(runtime);if(!state)return nativeFail('invalid','No authenticated execution runtime exists');const binding=state.providers.get(origin);if(!binding)return;
 const {contract}=binding;
 const standard=['Files','Network','Console'].some(module=>origin.startsWith(`pollyaxis:${module}@${EXECUTION_REVISION}::`));
 if(standard){
  const authority=executionInterfaceAuthority(origin,context.consumer?.environment??state.options.native.environment);if(typeof authority==='string')return nativeFail('unresolved',authority);
  if(context.category!==undefined&&context.category!=='operation'||contract.protocol==='pure')return nativeFail('invalid','Published external operations require an observable provider contract');
  const signature=authority.binding.type;
  if(signature?.tag!=='callable'||signature.category!=='operation'||contract.operation.revision!==authority.module.revision||signature.parameters.length!==contract.argumentTypes.length||signature.parameters.some((parameter,index)=>executionTermDescriptor(parameter)!==contract.argumentTypes[index])||executionTermDescriptor(signature.result)!==contract.resultType)return nativeFail('invalid','Provider binding does not match the exact published operation signature and revision');
  if(context.effects&&signature.effects.some(effect=>!context.effects!.includes(effect)))return nativeFail('invalid','Provider invocation lacks its checked declared effect interface');
 }
 else {
  if(!context.declaration||!contract.sourceDeclaration||context.declaration.origin!==origin||context.declaration.providerEntry!==contract.sourceDeclaration.providerEntry||context.declaration.sourceDigest!==contract.sourceDeclaration.sourceDigest||context.category!==contract.sourceDeclaration.category)return nativeFail('unresolved','External declaration does not match its exact admitted source and provider manifest entry');
  const resultType=context.type?executionTermDescriptor(context.type):context.providerObservation?.resultType;
  if(!resultType)return nativeFail('unresolved','External source invocation lacks its exact checked result descriptor');
  if(resultType!==contract.resultType)return nativeFail('invalid','Provider result descriptor differs from the checked external source invocation');
 }
 if(context.category!==undefined&&context.category!=='operation'&&contract.protocol!=='pure')return nativeFail('invalid','A pure external source callable cannot invoke an observable provider contract');
 if(context.providerObservation&&(standard||context.category!=='fn'||contract.protocol!=='pure'||context.effects?.length||args.length))return nativeFail('invalid','An observation-only pure request cannot invoke an operation or supply hidden complete arguments');
 if(!context.occurrence)return nativeFail('invalid','Provider operation requires an identified checked source occurrence');
 const fingerprint=executionDigest([origin,args,...(context.providerObservation?[context.providerObservation]:[])]),old=state.calls.get(context.occurrence);if(old)return old.fingerprint!==fingerprint?nativeFail('invalid','Identified external occurrence was rebound'):old.result??await old.pending;
 const complete=context.providerObservation&&!contract.observationDemand?completeProviderObservationArguments(context.providerObservation):undefined;
 if(context.providerObservation&&!contract.observationDemand&&!complete)return nativeFail('unresolved','The admitted legacy provider requires complete arguments; no partial observation implementation is supplied');
 const resources:Record<number,NativeReference>={};for(const requirement of contract.resources){const value=args[requirement.argument],resource=value&&slot(runtime,value,'resource');if(!resource?.reference)return nativeFail('invalid','Source argument is not an authorised resource handle of this runtime');resources[requirement.argument]=resource.reference;}
 const run=async():Promise<NativeEvaluation>=>{
  state.providerOccurrences.add(context.occurrence);
  const observed=context.providerObservation&&contract.observationDemand?await executePureProviderObservation(runtime.machine,contract,{...context.providerObservation,occurrence:context.occurrence,operation:contract.operation,sourceDeclaration:{origin:context.declaration!.origin,sourceDigest:context.declaration!.sourceDigest,providerEntry:context.declaration!.providerEntry,category:'fn'}}):await executeProvider(runtime.machine,contract,{occurrence:context.occurrence,operation:contract.operation,arguments:complete??args,resources});state.outcomes.set(context.occurrence,observed);
  if(observed.status!=='established')return converted(observed);const result=observed.value!;
  if(result.status==='unknown')return nativeFail('unresolved',result.reason??'External attempt is observed but its remote outcome remains unknown');
  if(result.status==='cancelled')return nativeFail('unresolved',result.reason??'Provider operation was cancelled before external effect');
  if(!result.value)return nativeFail('invalid','Provider declared a known outcome without its exact typed result');
  const admitted=registerReturned(runtime,result.value);if(admitted.status!=='established')return converted(admitted);return {...nativeResult(result.value),usedInterfaces:[contract.operation]};
 };
 const pending=run();state.calls.set(context.occurrence,{fingerprint,pending});const returned=await pending;state.calls.set(context.occurrence,{fingerprint,result:returned});return returned;
}
async function observeAsync(runtime:NativeExecutionRuntime,origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall):Promise<NativeEvaluation|undefined> {
 const state=runtimes.get(runtime),binding=state?.providers.get(origin);if(!state||!binding)return;
 const old=state.calls.get(context.occurrence),fingerprint=executionDigest([origin,args]);if(!old||old.fingerprint!==fingerprint)return nativeFail('invalid','Continuing observation does not match its exact original source occurrence');
 const attempt=providerAttempt(runtime.machine,context.occurrence);if(!attempt)return nativeFail('invalid','No observable provider attempt exists for this occurrence');
 const observed=await observeProviderAttempt(runtime.machine,attempt);state.outcomes.set(context.occurrence,observed);
 let result:NativeEvaluation;if(observed.status!=='established')result=converted(observed);else if(observed.value!.status==='unknown')result=nativeFail('unresolved',observed.value!.reason??'Original external outcome remains unknown');else if(!observed.value!.value)result=nativeFail('unresolved','Original attempt has no declared returned value');else {const valid=registerReturned(runtime,observed.value!.value);result=valid.status==='established'?{...nativeResult(observed.value!.value),usedInterfaces:[binding.contract.operation]}:converted(valid);}
 state.calls.set(context.occurrence,{fingerprint,result});return result;
}
export function createExecutionRuntime(machine:NativeExecutionMachine,options:ExecutionRuntimeOptions):NativeExecutionRuntime {
 if(!options?.native||options.native.scope!==machine.consumer().scope)throw new Error('Native runtime and complete configuration consumer require the same exact scope');
 const providers=new Map<string,ProviderSourceBinding>(),profiles:Record<string,string>={};for(const binding of options.providers??[]){if(!isProviderContract(binding.contract)||providers.has(binding.contract.operation.origin))throw new Error('Provider manifest has an unadmitted or ambiguous operation');providers.set(binding.contract.operation.origin,Object.freeze({contract:binding.contract,providerEntry:binding.providerEntry}));profiles[executionReferenceKey(binding.contract.reference)]=binding.contract.sourceDigest;}
 const dimensions=options.dimensions?{...options.dimensions,native:options.native}:undefined,dimensionalCodec=dimensions?createDimensionalValueCodec(dimensions,machine):undefined;
 const fallback:ValueCodecAuthority={decode:(wire:TypedWireValue,path:string):NativeValue=>{
  if(wire.kind==='handle'&&dimensions?.values[wire.origin])return dimensionalCodec!.decode(wire,path);
  if(wire.kind!=='handle')throw new WireCodecError('Execution values require their exact authorised handle representation',path,'unsupported');const state=runtimes.get(runtime),selected=state?.slots.get(wire.origin);
  if(!selected||wire.scope!==runtime.scope||selected.type!==wire.type||selected.token!==wire.handle||selected.observation!==wire.observation)throw new WireCodecError('Handle is unknown, out of scope, differently typed or belongs to another runtime',path);
  return Object.freeze({tag:'opaque',type:selected.type,origin:wire.origin,scope:runtime.scope});
 },encode:(value:NativeValue,path:string):TypedWireValue=>{
  if(value.tag==='opaque'&&dimensions?.values[value.origin])return dimensionalCodec!.encode(value,path);
  const selected=slot(runtime,value);if(!selected||value.tag!=='opaque')throw new WireCodecError('No admitted execution observation encodes this opaque value',path,'unsupported');return {schema:'pollyaxis.typed-value/1',type:selected.type,kind:'handle',handle:selected.token,origin:value.origin,scope:runtime.scope,observation:selected.observation};
 }};
 const runtime:NativeExecutionRuntime=Object.freeze({scope:machine.consumer().scope,identity:`pollyaxis.source-runtime:${randomUUID()}`,machine,invoke:(origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall)=>invoke(runtime,origin,args,context),invokeAsync:(origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall)=>invokeAsync(runtime,origin,args,context),observeAsync:(origin:string,args:readonly NativeValue[],context:ExecutionRuntimeCall)=>observeAsync(runtime,origin,args,context),observeValue:(value:NativeValue,observation:string):NativeCondition|undefined=>{
  if(value.tag!=='opaque')return;
  if(dimensions?.values[value.origin]){try{dimensionalCodec!.encode(value,'$.observation');return observeDimensionalValue(value,observation,dimensions);}catch(error){return {status:'unresolved',reason:String(error)};}}
  const selected=slot(runtime,value);return selected&&(observation==='complete'||observation===selected.observation)?{status:'established'}:{status:'unresolved',reason:'Opaque observation has no admitted exact runtime contract'};
 },cancel:(id:string,reason?:string)=>{const state=runtimes.get(runtime)!;return [...state.providerOccurrences].filter(occurrence=>occurrence===id||occurrence.startsWith(`${id}/`)).map(occurrence=>{const attempt=providerAttempt(machine,occurrence);return attempt?cancelProviderAttempt(machine,attempt,reason):executionFailure<ProviderOutcome>('unresolved','No provider attempt is prepared','cancellation');});},observations:()=>{
  const state=runtimes.get(runtime)!;return {configuration:machine.current().reference,events:machine.current().data.observations,cancellations:machine.current().data.cancellations,providers:[...state.outcomes].map(([occurrence,result])=>({occurrence,result})),changes:[...state.slots].filter(([,slot])=>slot.category==='Assessment'||slot.category==='CommitOutcome').map(([origin,slot])=>({origin,category:slot.category,value:slot.value}))};
 },valueCodec:createStandardValueCodec(fallback,options.native),providerProfiles:Object.freeze(profiles),trustProfile:options.trustProfile?executionFreeze(options.trustProfile):undefined,allowedTrust:new Set(options.allowedTrust??[]),dimensions:options.dimensions});
 runtimes.set(runtime,{options,slots:new Map(),providers,calls:new Map(),providerOccurrences:new Set(),outcomes:new Map(),counter:0});return runtime;
}
