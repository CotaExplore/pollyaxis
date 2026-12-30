/** §5.8.2 axis publication through the same complete-configuration engine.
 * Pure dimensional descriptions remain descriptions. Only a successful complete
 * commitment admits the new nominal reference into the dimensional registry.
 */
import {admittedAxisReference,bindDimensionalObject,dimensionalType,isDimensionalObject,observeDimensionalValue,prepareFreshAxis,resolveDimensionalObject,type DimensionalEnvironment,type DimensionalBinding} from './dimensions.ts';
import {nativeInterfaceAuthority,standardOrigin,STANDARD_REVISION,type NativeEvaluation,type NativeObligation,type NativeReference,type NativeValue} from './interfaces.ts';
import {NativeExecutionMachine,executionIdentityKind,executionReferenceKey,type ExecutionResult} from './execution.ts';
import {WireCodecError,type ValueCodecAuthority} from './value-codec.ts';

export const AXIS_IDENTITY_KIND:NativeReference=Object.freeze({origin:standardOrigin('Dimensions','AxisReference'),revision:STANDARD_REVISION,scope:'pollyaxis:Dimensions'});
const failure=(status:NativeEvaluation['status'],reason:string,category?:NativeEvaluation['category']):NativeEvaluation=>({status,reason,category,obligations:[],usedInterfaces:[]});
const fromExecution=(result:ExecutionResult<unknown>,reference:NativeReference,args:readonly NativeValue[]):NativeEvaluation=>{
 const status=result.status==='invalid'?'refuted':result.status;
 const obligations:NativeObligation[]=result.obligations.map(obligation=>({...reference,status:obligation.status==='invalid'?'refuted':obligation.status,reason:obligation.reason,arguments:args,observation:'complete',kind:'callback'}));
 return {status,reason:result.reason,category:result.status==='invalid'?'invalidity':result.status==='refuted'?'refutation':result.status==='engine-failure'?'engine-failure':result.status==='unresolved'?'unsupported':undefined,obligations,usedInterfaces:[reference]};
};

export type DimensionalExecutionCall={occurrence:string;scope?:string;category?:string;effects?:readonly string[];dimensions?:DimensionalEnvironment};
export function invokeDimensionalExecution(origin:string,args:readonly NativeValue[],machine:NativeExecutionMachine,call:DimensionalExecutionCall,publicationValues?:Record<string,DimensionalBinding>):NativeEvaluation|undefined {
 if(origin!==standardOrigin('Dimensions','freshAxis'))return undefined;
 const context=call.dimensions,operation:NativeReference={origin,revision:STANDARD_REVISION,scope:call.scope??machine.consumer().scope};
 try {
  if(call.category!=='operation'||!call.effects?.includes(standardOrigin('Dimensions','IdentityCreation')))return failure('refuted','Fresh axis creation is outside the source operation effect contract','invalidity');
  if(!context)return failure('unresolved','Fresh axis creation requires the exact checked dimensional environment','unsupported');
  const authority=nativeInterfaceAuthority(standardOrigin('Dimensions','scalarSpace'),context.native.environment);
  if(typeof authority==='string')return failure('unresolved',authority,'unsupported');
  if(args.length!==1)return failure('refuted','Fresh axis creation requires exactly one admitted description','invalidity');
  const selected=resolveDimensionalObject(args[0],context);
  if(selected.status!=='established'||!selected.value)return failure(selected.status==='engine-failure'?'engine-failure':selected.status==='invalid'?'refuted':'unresolved',selected.reason??'Axis description is unavailable',selected.status==='invalid'?'invalidity':'unsupported');
  if(selected.value.tag!=='axis-description')return failure('refuted','Fresh axis creation requires an axis description, not another dimensional handle','invalidity');
  if(!Object.isExtensible(context.values)||publicationValues&&!Object.isExtensible(publicationValues))return failure('unresolved','Dimensional publication registry is not available for this creation','unsupported');
  const proposal=prepareFreshAxis(selected.value,{origin:call.occurrence,revision:'1',scope:machine.consumer().scope});
  if(proposal.status!=='established')return failure(proposal.status==='engine-failure'?'engine-failure':'refuted',proposal.reason??'Axis creation proposal is unformed','invalidity');
  const identity=machine.prepareIdentity(call.occurrence,executionIdentityKind('nominal',AXIS_IDENTITY_KIND)),before=machine.current();
  const after={...before.data,nominalIdentities:[...(before.data.nominalIdentities??[]),{reference:identity.reference,kind:AXIS_IDENTITY_KIND,type:dimensionalType('AxisReference'),description:args[0]}]};
  const prepared=machine.prepare({occurrence:call.occurrence,operation,arguments:args,resourceUses:[],creates:[identity.reference]},after,[identity]);
  if(prepared.status!=='established')return fromExecution(prepared,operation,args);
  const committed=machine.commit(machine.assess(prepared.value!));
  if(committed.status!=='established')return fromExecution(committed,operation,args);
  if(!machine.identityPublished(identity.reference)||!committed.value!.data.nominalIdentities?.some(i=>executionReferenceKey(i.reference)===executionReferenceKey(identity.reference)))return failure('engine-failure','Complete commitment did not retain its axis identity','engine-failure');
  const axis=admittedAxisReference(identity.reference,'committed-creation');
  if(axis.status!=='established'||!axis.value)return failure('engine-failure','Committed axis has no valid dimensional interpretation','engine-failure');
  const value=bindDimensionalObject(axis.value,context,identity.reference,[...new Set([context.native.scope,...(publicationValues?[machine.consumer().scope]:[])])]);
  if(publicationValues)publicationValues[value.origin]=context.values[value.origin];
  return {...fromExecution(committed,operation,args),status:'established',value};
 }catch(error){return failure('engine-failure',error instanceof Error?error.message:String(error),'engine-failure');}
}

/** Inspect the immutable descriptor graph once per object, including shared
 * slots, maps and alignments. This check never invokes an element reader.
 * Permission to use the enclosing handle is checked separately on resolution.
 */
function checkAxisPublication(root:DimensionalBinding['value'],machine:NativeExecutionMachine|undefined,path:string):void {
 const pending:object[]=[root],seen=new Set<object>();
 while(pending.length){
  const node=pending.pop()!;
  if(seen.has(node))continue;
  seen.add(node);
  if(isDimensionalObject(node)&&node.tag==='axis-reference'&&node.provenance==='committed-creation'){
   const reference=node.reference,nominal=machine?.current().data.nominalIdentities?.find(identity=>executionReferenceKey(identity.reference)===executionReferenceKey(reference));
   if(!machine?.identityPublished(reference)||!nominal||executionReferenceKey(nominal.kind)!==executionReferenceKey(AXIS_IDENTITY_KIND)||nominal.type!==dimensionalType('AxisReference'))throw new WireCodecError('No complete configuration admits this created axis identity with its exact nominal kind',path,'unsupported');
  }
  for(const child of Object.values(node))if(child!==null&&typeof child==='object')pending.push(child);
 }
}

/** Separate opaque handle schema. Looking up an exact existing registry entry
 * creates no new axis, domain, value or provider permission.
 */
export function createDimensionalValueCodec(context:DimensionalEnvironment,machine?:NativeExecutionMachine):ValueCodecAuthority {
 const resolve=(value:NativeValue,path:string):DimensionalBinding=>{
  const selected=resolveDimensionalObject(value,context);if(selected.status!=='established'||!selected.value||value.tag!=='opaque')throw new WireCodecError(selected.reason??'Dimensional handle is unavailable',path,selected.status==='invalid'?'invalidity':'unsupported');
  checkAxisPublication(selected.value,machine,path);
  return context.values[value.origin];
 };
 return {
  decode:(wire,path)=>{
   if(wire.kind!=='handle')throw new WireCodecError('Dimensional values use their separately published handle schema',path,'unsupported');
   if(wire.handle!==wire.origin||!['complete','value','descriptor','shape','domain','slots'].includes(wire.observation))throw new WireCodecError('Dimensional handle or observation contract differs',path);
   const value:NativeValue={tag:'opaque',type:wire.type,origin:wire.origin,scope:wire.scope};resolve(value,path);
   const observed=observeDimensionalValue(value,wire.observation,context);if(observed.status!=='established')throw new WireCodecError(observed.reason??'Dimensional observation is unavailable',path,observed.status==='unresolved'?'unsupported':'invalidity');return value;
  },
  encode:(value,path)=>{resolve(value,path);if(value.tag!=='opaque')throw new WireCodecError('Dimensional value is not an exact opaque handle',path);return {schema:'pollyaxis.typed-value/1',type:value.type,kind:'handle',handle:value.origin,origin:value.origin,scope:value.scope,observation:'complete'};},
 };
}
