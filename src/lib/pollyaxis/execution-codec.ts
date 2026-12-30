/** Exact structural representation of complete configuration data (15.8.2).
 * Decoding establishes data formation only. It never admits a starting snapshot,
 * creates an origin, adopts proof authority or grants a resource permission. */
import {isDeepStrictEqual,types} from 'node:util';
import {assertScalarText,decodeWireValue,encodeWireValue,exactObject,parseStrictJson,WireCodecError,type ValueCodecAuthority} from './value-codec.ts';
import {executionDigest,executionEstablished,executionFailure,executionFreeze,isCompleteConfiguration,sameExecutionReference,validExecutionReference,validateConfiguration,type CompleteConfiguration,type ConfigurationData,type ExecutionResult,type RuntimeEvidence,type RuntimeOccurrence,type RuntimeResource} from './execution.ts';
import type {NativeReference,NativeValue} from './interfaces.ts';
export type ConfigurationDataRepresentation={schema:'pollyaxis.configuration-data/1';scope:string;data:unknown};
export type ConfigurationRepresentation={schema:'pollyaxis.complete-configuration/1';scope:string;reference:NativeReference;digest:string;knownOrigins:readonly NativeReference[];data:unknown};
/** Deliberately unbranded. A descriptive snapshot is not an execution certificate. */
export type DecodedConfiguration={reference:NativeReference;digest:string;knownOrigins:readonly NativeReference[];data:ConfigurationData};
const present=(value:object,key:string)=>Object.hasOwn(value,key)&&(value as Record<string,unknown>)[key]!==undefined;
const nonempty=(v:unknown):v is string=>typeof v==='string'&&v.length>0;
function object(input:unknown,required:readonly string[],optional:readonly string[],path:string):Record<string,unknown>{if(!input||typeof input!=='object'||Array.isArray(input))throw new WireCodecError('Expected a configuration record',path);return exactObject(input,[...required,...optional.filter(key=>Object.hasOwn(input,key))],path);}
function array(input:unknown,path:string):unknown[]{if(!Array.isArray(input))throw new WireCodecError('Expected a finite configuration extent',path);return input;}
function reference(input:unknown,path:string):NativeReference {const value=exactObject(input,['origin','revision','scope'],path);if(!validExecutionReference(value))throw new WireCodecError('Reference requires exact nonempty origin, revision and scope',path);return {origin:value.origin,revision:value.revision,scope:value.scope};}
function refs(input:unknown,path:string):NativeReference[]{return array(input,path).map((r,i)=>reference(r,`${path}[${i}]`));}
/** Object-form input is subject to the same data restrictions as JSON text.
 * Inspect descriptors before reading fields. A host accessor is not a field.
 * Native data additionally admit bigint, converted by the exact value codec. */
function checkTree(input:unknown,native:boolean,path='$',active=new Set<object>()):void {
 const reject=(message:string):never=>{throw new WireCodecError(message,path,native?'unsupported':'invalidity');};
 if(input===null||typeof input==='boolean'||native&&typeof input==='bigint')return;
 if(typeof input==='string'){assertScalarText(input,path);return;}
 if(typeof input==='number'&&Number.isFinite(input)&&!Object.is(input,-0))return;
 if(!input||typeof input!=='object'||types.isProxy(input)||active.has(input))
  return reject('Expected acyclic explicit representation data');
 const sequence=Array.isArray(input),prototype=Object.getPrototypeOf(input);
 if(sequence?prototype!==Array.prototype:prototype!==Object.prototype&&prototype!==null)
  return reject('Unsupported host representation');
 const keys=Object.keys(input);
 if(Reflect.ownKeys(input).length!==keys.length+(sequence?1:0)||
    sequence&&(keys.length!==input.length||keys.some((k,i)=>k!==String(i))))
  return reject('Expected a dense sequence or a record with enumerable string fields');
 active.add(input);
 for(const key of keys){
  assertScalarText(key,path);
  const d=Object.getOwnPropertyDescriptor(input,key)!;
  if(!Object.hasOwn(d,'value'))return reject('A representation field cannot be an accessor');
  checkTree(d.value,native,sequence?`${path}[${key}]`:`${path}.${key}`,active);
 }
 active.delete(input);
}
function wireData(input:unknown):unknown{
 const wire=typeof input==='string'?parseStrictJson(input):input;
 checkTree(wire,false);
 return wire;
}
/** These are the fields projected by the native value codecs. Do not erase
 * additional host fields on a successful exact encoding. */
const fields:Record<NativeValue['tag'],string[]>={
 boolean:['value'],unit:[],scalar:['value'],text:['value'],byte:['value'],bytes:['value'],
 integer:['value'],natural:['value'],rational:['numerator','denominator'],ordering:['value'],
 division:['quotient','remainder'],error:['type'],option:['elementType','value'],
 result:['valueType','errorType','variant','value'],list:['elementType','items'],
 'finite-set':['elementType','items','equality'],'finite-map':['keyType','valueType','entries','equality'],
 equality:['reference'],callable:['reference','parameterTypes','resultType'],opaque:['type','origin','scope']
};
function supported(record:object,names:readonly string[],path:string){
 if(Object.keys(record).some(k=>!names.includes(k)))throw new WireCodecError('No exact representation for extended fields',path,'unsupported');
}
function checkCarrier(v:NativeValue,path:string){
 supported(v,['tag',...fields[v.tag]],path);
 if((v.tag==='result'||v.tag==='option')&&v.value!==null)checkCarrier(v.value,path);
 if(v.tag==='finite-set'||v.tag==='list')for(const item of v.items)checkCarrier(item,path);
 if(v.tag==='finite-map')for(const entry of v.entries){
  supported(entry,['key','value'],path);checkCarrier(entry.key,path);checkCarrier(entry.value,path);
 }
 if(v.tag==='finite-set'||v.tag==='finite-map'||v.tag==='equality')
  supported(v.tag==='equality'?v.reference:v.equality,['origin','revision','scope','kind','type'],path);
 if(v.tag==='callable')supported(v.reference,['origin','revision','scope'],path);
}
const failed=<T>(error:unknown):ExecutionResult<T>=>error instanceof WireCodecError?executionFailure(error.category==='unsupported'?'unresolved':'invalid',error.message,'representation'):executionFailure('engine-failure',String(error),'representation');
function encodeData(data:ConfigurationData,authority?:ValueCodecAuthority):unknown {
 supported(data,['nominalIdentities','values','occurrences','conditions','evidence','resources','observations','cancellations'],'$.data');
 supported(data.observations,['events','precedes','boundary'],'$.data.observations');
 const value=(v:NativeValue,path:string)=>{checkCarrier(v,path);return encodeWireValue(v,authority,path);};
 return {
  ...(data.nominalIdentities===undefined?{}:{nominalIdentities:data.nominalIdentities.map((i,n)=>({...i,description:value(i.description,`$.data.nominalIdentities[${n}].description`)}))}),
  values:Object.fromEntries(Object.entries(data.values).map(([k,v])=>[k,value(v,`$.data.values.${k}`)])),
  occurrences:data.occurrences.map((o,n)=>({...o,...(o.participationDescription===undefined?{}:{participationDescription:value(o.participationDescription,`$.data.occurrences[${n}].participationDescription`)}),participation:o.participation.map((p,i)=>({...p,target:'tag' in p.target?{kind:'value',value:value(p.target,`$.data.occurrences[${n}].participation[${i}].target`)}:{kind:'reference',reference:p.target}})),terms:o.terms.map((t,i)=>({...t,...(t.value===undefined?{}:{value:value(t.value,`$.data.occurrences[${n}].terms[${i}].value`)})})),...(o.state===undefined?{}:{state:value(o.state,`$.data.occurrences[${n}].state`)})})),
  conditions:data.conditions,evidence:data.evidence,
  resources:data.resources.map((r,n)=>({...r,state:value(r.state,`$.data.resources[${n}].state`)})),
  observations:{...(data.observations.boundary===undefined?{}:{boundary:[]}),events:data.observations.events.map((e,i)=>({...e,payload:value(e.payload,`$.data.observations.events[${i}].payload`)})),precedes:data.observations.precedes},
  cancellations:data.cancellations,
 };
}
function decodeData(input:unknown,scope:string,authority?:ValueCodecAuthority):ConfigurationData {
 const data=object(input,['values','occurrences','conditions','evidence','resources','observations','cancellations'],['nominalIdentities'],'$.data');
 const value=(v:unknown,path:string)=>decodeWireValue(v,authority,undefined,path);
 if(!data.values||typeof data.values!=='object'||Array.isArray(data.values))throw new WireCodecError('Configuration values require a keyed finite record','$.data.values');
 const values=Object.fromEntries(Object.entries(data.values).map(([k,v])=>[k,value(v,`$.data.values.${k}`)]));
 const nominalIdentities=data.nominalIdentities===undefined?undefined:array(data.nominalIdentities,'$.data.nominalIdentities').map((v,n)=>{const path=`$.data.nominalIdentities[${n}]`,r=exactObject(v,['reference','kind','type','description'],path);if(!nonempty(r.type))throw new WireCodecError('Nominal identity lacks its exact type',path);return {reference:reference(r.reference,`${path}.reference`),kind:reference(r.kind,`${path}.kind`),type:r.type,description:value(r.description,`${path}.description`)};});
 const occurrences:RuntimeOccurrence[]=array(data.occurrences,'$.data.occurrences').map((v,n)=>{
  const path=`$.data.occurrences[${n}]`,r=object(v,['reference','kind','exists','activity','participation','terms','conditions'],['state','participationStatus','participationDescription'],path);
  const participation=array(r.participation,`${path}.participation`).map((p,i)=>{const here=`${path}.participation[${i}]`,entry=exactObject(p,['index','target','role'],here),target=entry.target as {kind?:unknown};if(!nonempty(entry.index)||!nonempty(entry.role))throw new WireCodecError('Participation index or role is malformed',here);let decoded:NativeReference|NativeValue;if(target?.kind==='reference')decoded=reference(exactObject(target,['kind','reference'],here).reference,`${here}.reference`);else if(target?.kind==='value')decoded=value(exactObject(target,['kind','value'],here).value,`${here}.value`);else throw new WireCodecError('Participation target requires its exact reference/value distinction',here);return {index:entry.index,role:entry.role,target:decoded};});
  const terms=array(r.terms,`${path}.terms`).map((t,i)=>{const here=`${path}.terms[${i}]`,term=object(t,['origin','type','domain','applicable'],['value','identity','condition','defined'],here);if(present(term,'defined')&&term.defined!==false)throw new WireCodecError('Expected explicit undefined term',here);if(!nonempty(term.origin)||!nonempty(term.type)||typeof term.applicable!=='boolean')throw new WireCodecError('Term descriptor or applicability is malformed',here);return {origin:term.origin,type:term.type,domain:reference(term.domain,`${here}.domain`),applicable:term.applicable,...(present(term,'defined')?{defined:false as const}:{}),...(present(term,'value')?{value:value(term.value,`${here}.value`)}:{}),...(present(term,'identity')?{identity:reference(term.identity,`${here}.identity`)}:{}),...(present(term,'condition')?{condition:reference(term.condition,`${here}.condition`)}:{})};});
  if(r.participationStatus!==undefined&&!['complete','unresolved','symbolic'].includes(r.participationStatus as string))throw new WireCodecError('Participation coverage status is malformed',path);
  if(typeof r.exists!=='boolean'||!nonempty(r.activity))throw new WireCodecError('Existence or activity projection is malformed',path);
  return {reference:reference(r.reference,`${path}.reference`),kind:reference(r.kind,`${path}.kind`),exists:r.exists,activity:r.activity,participation,...(present(r,'participationStatus')?{participationStatus:r.participationStatus as 'complete'|'unresolved'|'symbolic'}:{}),...(present(r,'participationDescription')?{participationDescription:value(r.participationDescription,`${path}.participationDescription`)}:{}),terms,conditions:refs(r.conditions,`${path}.conditions`),...(present(r,'state')?{state:value(r.state,`${path}.state`)}:{})};
 });
 const resources:RuntimeResource[]=array(data.resources,'$.data.resources').map((v,n)=>{const path=`$.data.resources[${n}]`,r=exactObject(v,['reference','state','valid','permissions'],path),ref=reference(r.reference,`${path}.reference`);if(typeof r.valid!=='boolean')throw new WireCodecError('Resource validity is not Boolean',path);const permissions=array(r.permissions,`${path}.permissions`).map((p,i)=>{const here=`${path}.permissions[${i}]`,permission=exactObject(p,['id','resource','capability','algebra','amount','valid'],here);if(!nonempty(permission.id)||!nonempty(permission.capability)||!nonempty(permission.amount)||!['persistent','exclusive','consumable','divisible'].includes(permission.algebra as string)||typeof permission.valid!=='boolean')throw new WireCodecError('Permission descriptor is malformed',here);return {id:permission.id,resource:reference(permission.resource,`${here}.resource`),capability:permission.capability,algebra:permission.algebra as 'persistent'|'exclusive'|'consumable'|'divisible',amount:permission.amount,valid:permission.valid};});return {reference:ref,state:value(r.state,`${path}.state`),valid:r.valid,permissions};});
 const evidence=array(data.evidence,'$.data.evidence').map((v,n)=>{const path=`$.data.evidence[${n}]`,e=object(v,['id','proposition','scope','configuration','dependencies','status'],['proof','applicabilityProof','dependencyProof','transferProof','justification'],path);for(const [i,d] of array(e.dependencies,`${path}.dependencies`).entries())exactObject(d,['kind','origin','digest'],`${path}.dependencies[${i}]`);for(const key of ['proof','applicabilityProof','dependencyProof','transferProof'])if(present(e,key))exactObject(e[key],['nodes','target'],`${path}.${key}`);return e as RuntimeEvidence;});
 const observed=object(data.observations,['events','precedes'],['boundary'],'$.data.observations');
 if(present(observed,'boundary')&&array(observed.boundary,'$.data.observations.boundary').length)
  throw new WireCodecError('A complete snapshot cannot contain transition boundary events','$.data.observations.boundary');
 const events=array(observed.events,'$.data.observations.events').map((v,i)=>{const path=`$.data.observations.events[${i}]`,e=exactObject(v,['occurrence','interface','subject','payload'],path);if(!nonempty(e.occurrence))throw new WireCodecError('Observation occurrence is malformed',path);return {occurrence:e.occurrence,interface:reference(e.interface,`${path}.interface`),subject:reference(e.subject,`${path}.subject`),payload:value(e.payload,`${path}.payload`)};}),precedes=array(observed.precedes,'$.data.observations.precedes').map((v,i)=>{const edge=array(v,`$.data.observations.precedes[${i}]`);if(edge.length!==2||!nonempty(edge[0])||!nonempty(edge[1]))throw new WireCodecError('Causal relation endpoints are malformed');return [edge[0],edge[1]] as const;});
 const cancellations=array(data.cancellations,'$.data.cancellations').map((v,i)=>{const c=exactObject(v,['occurrence','target','state','consequences'],`$.data.cancellations[${i}]`);return c as ConfigurationData['cancellations'][number];});
 const result:ConfigurationData={...(nominalIdentities===undefined?{}:{nominalIdentities}),values,occurrences,conditions:refs(data.conditions,'$.data.conditions'),evidence,resources,observations:{events,precedes,...(present(observed,'boundary')?{boundary:[]}:{})},cancellations},formed=validateConfiguration(result,scope);if(formed.status!=='established')throw new WireCodecError(formed.reason??'Decoded complete data is malformed');return executionFreeze(result);
}
export function encodeConfigurationData(data:ConfigurationData,scope:string,authority?:ValueCodecAuthority):ExecutionResult<ConfigurationDataRepresentation> {
 try{checkTree(data,true);}catch(error){return failed(error);}
 const formed=validateConfiguration(data,scope);if(formed.status!=='established')return {status:formed.status,reason:formed.reason,obligations:formed.obligations};
 try{
  const wire={schema:'pollyaxis.configuration-data/1' as const,scope,data:encodeData(data,authority)};
  checkTree(wire,false);
  return executionEstablished(executionFreeze(wire));
 }catch(error){return failed(error);}
}
export function decodeConfigurationData(input:unknown,scope:string,authority?:ValueCodecAuthority):ExecutionResult<ConfigurationData> {
 try{const wire=exactObject(wireData(input),['schema','scope','data']);if(wire.schema!=='pollyaxis.configuration-data/1'||wire.scope!==scope)throw new WireCodecError('Configuration schema or selected scope differs');return executionEstablished(decodeData(wire.data,scope,authority));}catch(error){return failed(error);}
}
export function encodeCompleteConfiguration(configuration:CompleteConfiguration,authority?:ValueCodecAuthority):ExecutionResult<ConfigurationRepresentation> {
 if(!isCompleteConfiguration(configuration))return executionFailure('invalid','No authenticated complete configuration was selected','representation');
 try{
  checkTree(configuration,true);
  const wire={schema:'pollyaxis.complete-configuration/1' as const,scope:configuration.reference.scope,reference:configuration.reference,
   digest:configuration.digest,knownOrigins:configuration.knownOrigins,data:encodeData(configuration.data,authority)};
  checkTree(wire,false);
  return executionEstablished(executionFreeze(wire));
 }catch(error){return failed(error);}
}
export function decodeCompleteConfiguration(input:unknown,scope:string,authority?:ValueCodecAuthority):ExecutionResult<DecodedConfiguration> {
 try{const wire=exactObject(wireData(input),['schema','scope','reference','digest','knownOrigins','data']);if(wire.schema!=='pollyaxis.complete-configuration/1'||wire.scope!==scope)throw new WireCodecError('Complete configuration schema or selected scope differs');const ref=reference(wire.reference,'$.reference'),knownOrigins=refs(wire.knownOrigins,'$.knownOrigins'),data=decodeData(wire.data,scope,authority);const currentOrigins=[...data.occurrences.map(o=>o.reference),...data.resources.map(r=>r.reference),...(data.nominalIdentities??[]).map(i=>i.reference),...data.occurrences.flatMap(o=>o.terms.flatMap(t=>t.identity?[t.identity]:[]))];if(ref.scope!==scope||wire.digest!==executionDigest(data)||knownOrigins.some(r=>r.scope!==scope)||new Set(knownOrigins.map(r=>r.origin)).size!==knownOrigins.length||currentOrigins.some(reference=>!knownOrigins.some(retained=>sameExecutionReference(reference,retained))))throw new WireCodecError('Snapshot content digest, retained origin extent or scope differs');return executionEstablished(executionFreeze({reference:ref,digest:wire.digest as string,knownOrigins,data}));}catch(error){return failed(error);}
}

/** Match a particular established configuration, including retired origins.
 * A data digest does not authenticate the reference or the retained history.
 * The result grants neither replay rights nor current evidence authority. */
export function verifyConfigurationRepresentation(configuration:CompleteConfiguration,input:unknown,authority?:ValueCodecAuthority):ExecutionResult<boolean>{
 if(!isCompleteConfiguration(configuration))return executionFailure('invalid','Expected an authenticated complete configuration','representation');
 const decoded=decodeCompleteConfiguration(input,configuration.reference.scope,authority);
 if(decoded.status!=='established')return {status:decoded.status,reason:decoded.reason,obligations:decoded.obligations};
 try{
  return isDeepStrictEqual(configuration,decoded.value)?executionEstablished(true):
   executionFailure('refuted','Representation differs from the selected snapshot, its contents or retained origins','representation');
 }catch(error){return failed(error);}
}
