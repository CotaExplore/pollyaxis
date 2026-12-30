/** J.8.1 finite scalar profile. Numbers here are mathematical values, never JSON numbers. */
import {nativeValueType,standardOrigin,validateNativeCarrier,type NativeConsumer,type NativeValue} from './interfaces.ts';
import type {EqualityReference} from './propositions.ts';
export type ScalarWireValue={type:'Boolean';value:boolean}|{type:'Integer';decimal:string}|{type:'Rational';numerator:string;denominator:string}|{type:'Text';value:string}|{type:'Bytes';hex:string};
export type StandardWireValue={schema:'pollyaxis.typed-value/1';type:string;kind:'standard';representation:'Natural'|'Scalar'|'Byte'|'Unit'|'Ordering'|'Option'|'Result'|'List'|'Division'|'Error'|'FiniteSet'|'FiniteMap'|'Equality';data:unknown};
export type TypedWireValue=StandardWireValue|{schema:'pollyaxis.typed-value/1';type:string;kind:'record';fields:Record<string,WireValue>}|{schema:'pollyaxis.typed-value/1';type:string;kind:'variant';constructor:string;payload:WireValue[]}|{schema:'pollyaxis.typed-value/1';type:string;kind:'handle';handle:string;origin:string;scope:string;observation:string};
export type WireValue=ScalarWireValue|TypedWireValue;
export class WireCodecError extends Error {
 readonly code:string;readonly path:string;readonly category:'invalidity'|'unsupported';
 constructor(message:string,path='$',category:'invalidity'|'unsupported'='invalidity'){super(`${path}: ${message}`);this.name='WireCodecError';this.code=category==='unsupported'?'E_WIRE_UNSUPPORTED':'E_WIRE_INVALID';this.path=path;this.category=category;}
}
export function assertScalarText(value:string,path='$'):void {
 for(let i=0;i<value.length;i++){const unit=value.charCodeAt(i);if(unit>=0xd800&&unit<=0xdbff){const next=value.charCodeAt(++i);if(!(next>=0xdc00&&next<=0xdfff))throw new WireCodecError('Unpaired high surrogate is not a Unicode scalar value',path);}else if(unit>=0xdc00&&unit<=0xdfff)throw new WireCodecError('Unpaired low surrogate is not a Unicode scalar value',path);}
}
/** Parse directly so duplicate keys cannot be discarded by JSON.parse before validation. */
export function parseStrictJson(text:string, options: {allowNonScalarValues?:boolean} = {}):unknown {
 assertScalarText(text);let at=0;
 const fail=(message:string):never=>{throw new WireCodecError(`${message} at UTF-16 offset ${at}`);};
 const white=()=>{while(at<text.length&&[' ','\t','\n','\r'].includes(text[at]))at++;};
 const string=(allowNonScalar=false):string=>{const start=at++;while(at<text.length){const char=text[at++];if(char==='"'){let value:string;try{value=JSON.parse(text.slice(start,at));}catch{return fail('Malformed JSON string');}if(!allowNonScalar)assertScalarText(value);return value;}if(char==='\\'){if(at>=text.length)return fail('Unterminated JSON escape');at++;}else if(char.charCodeAt(0)<32)return fail('Unescaped control character');}return fail('Unterminated JSON string');};
 const value=():unknown=>{white();const char=text[at];if(char==='"')return string(options.allowNonScalarValues);
  if(char==='{'){at++;white();const object:Record<string,unknown>=Object.create(null),keys=new Set<string>();if(text[at]==='}'){at++;return object;}while(at<text.length){white();if(text[at]!=='"')return fail('Expected object member name');const key=string();if(keys.has(key))return fail(`Duplicate object member ${JSON.stringify(key)}`);keys.add(key);white();if(text[at++]!==':')return fail('Expected colon');object[key]=value();white();const separator=text[at++];if(separator==='}')return object;if(separator!==',')return fail('Expected comma or closing brace');}return fail('Unterminated JSON object');}
  if(char==='['){at++;white();const array:unknown[]=[];if(text[at]===']'){at++;return array;}while(at<text.length){array.push(value());white();const separator=text[at++];if(separator===']')return array;if(separator!==',')return fail('Expected comma or closing bracket');}return fail('Unterminated JSON array');}
  for(const [literal,result] of [['true',true],['false',false],['null',null]] as const)if(text.startsWith(literal,at)){at+=literal.length;return result;}
  const number=/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(text.slice(at));if(number){at+=number[0].length;const result=Number(number[0]);if(!Number.isFinite(result))return fail('JSON number is outside finite host representation');return result;}return fail('Expected JSON value');};
 let result:unknown;try{result=value();}catch(error){if(error instanceof RangeError)throw new WireCodecError('JSON nesting exceeds parser resources','$','unsupported');throw error;}white();if(at!==text.length)fail('Trailing JSON input');return result;
}
export function exactObject(input:unknown,keys:readonly string[],path='$'):Record<string,unknown>{
 if(!input||typeof input!=='object'||Array.isArray(input))throw new WireCodecError('Expected an object',path);
 const object=input as Record<string,unknown>,actual=Object.keys(object);if(actual.length!==keys.length||actual.some(key=>!keys.includes(key)))throw new WireCodecError(`Expected exactly the members ${keys.join(', ')}`,path);return object;
}
export function canonicalInteger(input:unknown,path='$'):bigint {if(typeof input!=='string'||! /^(?:0|-?[1-9][0-9]*)$/u.test(input))throw new WireCodecError('Expected a canonical decimal integer string',path);return BigInt(input);}
const gcd=(a:bigint,b:bigint):bigint=>{a=a<0n?-a:a;while(b){const rest=a%b;a=b;b=rest;}return a;};
export function decodeScalarValue(input:unknown,path='$'):NativeValue {
 if(!input||typeof input!=='object'||Array.isArray(input))throw new WireCodecError('Expected a tagged scalar object',path);
 const candidate=input as Record<string,unknown>;
 switch(candidate.type){
  case 'Boolean':{const object=exactObject(input,['type','value'],path);if(typeof object.value!=='boolean')throw new WireCodecError('Boolean value must be a JSON boolean',path);return {tag:'boolean',value:object.value};}
  case 'Integer':{const object=exactObject(input,['type','decimal'],path);return {tag:'integer',value:canonicalInteger(object.decimal,`${path}.decimal`)};}
  case 'Rational':{const object=exactObject(input,['type','numerator','denominator'],path),numerator=canonicalInteger(object.numerator,`${path}.numerator`),denominator=canonicalInteger(object.denominator,`${path}.denominator`);if(denominator<=0n)throw new WireCodecError('Rational denominator must be positive',path);if(gcd(numerator,denominator)!==1n)throw new WireCodecError('Rational representation must be reduced (zero is 0/1)',path);return {tag:'rational',numerator,denominator};}
  case 'Text':{const object=exactObject(input,['type','value'],path);if(typeof object.value!=='string')throw new WireCodecError('Text value must be a string',path);assertScalarText(object.value,path);return {tag:'text',value:object.value};}
  case 'Bytes':{const object=exactObject(input,['type','hex'],path);if(typeof object.hex!=='string'||! /^(?:[0-9a-f]{2})*$/u.test(object.hex))throw new WireCodecError('Bytes require even-length lowercase hexadecimal',path);return {tag:'bytes',value:Object.freeze(Array.from({length:object.hex.length/2},(_,i)=>Number.parseInt((object.hex as string).slice(i*2,i*2+2),16)))};}
  default:throw new WireCodecError('This type has no representation in the J.8.1 finite scalar profile',path,'unsupported');
 }
}
export function encodeScalarValue(value:NativeValue,path='$'):ScalarWireValue {
 switch(value.tag){
  case 'boolean':return {type:'Boolean',value:value.value};
  case 'integer':return {type:'Integer',decimal:value.value.toString()};
  case 'rational':{if(value.denominator<=0n||gcd(value.numerator,value.denominator)!==1n)throw new WireCodecError('Native rational is not canonical',path);return {type:'Rational',numerator:value.numerator.toString(),denominator:value.denominator.toString()};}
  case 'text':assertScalarText(value.value,path);return {type:'Text',value:value.value};
  case 'bytes':if(value.value.some(byte=>!Number.isInteger(byte)||byte<0||byte>255))throw new WireCodecError('Native byte value is out of range',path);return {type:'Bytes',hex:value.value.map(byte=>byte.toString(16).padStart(2,'0')).join('')};
  default:throw new WireCodecError(`Native ${value.tag} needs a separately admitted typed representation`,path,'unsupported');
 }
}
/** Authority is supplied by checked source schemas or an admitted resource provider, never by JSON. */
export interface ValueCodecAuthority {
 decode(value:TypedWireValue,path:string):NativeValue;
 encode(value:NativeValue,path:string):TypedWireValue;
}
export function decodeWireValue(input:unknown,authority?:ValueCodecAuthority,expectedType?:string,path='$'):NativeValue {
 let value:NativeValue;
 if(input&&typeof input==='object'&&!Array.isArray(input)&&'schema' in input){
  const object=input as Record<string,unknown>;if(object.schema!=='pollyaxis.typed-value/1'||typeof object.type!=='string')throw new WireCodecError('Unsupported typed-value schema',path,'unsupported');
  assertScalarText(object.type,path);
  if(object.kind==='standard'){exactObject(input,['schema','type','kind','representation','data'],path);if(typeof object.representation!=='string')throw new WireCodecError('Standard representation requires its published name',path);}
  else if(object.kind==='record'){exactObject(input,['schema','type','kind','fields'],path);if(!object.fields||typeof object.fields!=='object'||Array.isArray(object.fields))throw new WireCodecError('Record fields must be an object',path);}
  else if(object.kind==='variant'){exactObject(input,['schema','type','kind','constructor','payload'],path);if(typeof object.constructor!=='string'||!Array.isArray(object.payload))throw new WireCodecError('Variant requires a constructor origin and payload array',path);assertScalarText(object.constructor,path);}
  else if(object.kind==='handle'){exactObject(input,['schema','type','kind','handle','origin','scope','observation'],path);for(const field of ['handle','origin','scope','observation']){if(typeof object[field]!=='string'||!object[field])throw new WireCodecError(`Handle requires ${field}`,path);assertScalarText(object[field] as string,path);}}
  else throw new WireCodecError('Unknown typed-value representation',path,'unsupported');
  if(!authority)throw new WireCodecError('No authority admits this nominal value or handle',path,'unsupported');
  value=authority.decode(object as TypedWireValue,path);
  const invalid=validateNativeCarrier(value);
  if(invalid)throw new WireCodecError(invalid,path);
  if(nativeValueType(value)!==object.type)throw new WireCodecError('Decoded value differs from its declared descriptor',path);
 }else value=decodeScalarValue(input,path);
 if(expectedType&&nativeValueType(value)!==expectedType)throw new WireCodecError(`Value descriptor ${nativeValueType(value)} does not match ${expectedType}`,path);return value;
}
export function encodeWireValue(value:NativeValue,authority?:ValueCodecAuthority,path='$'):WireValue {
 const invalid=validateNativeCarrier(value);
 if(invalid)throw new WireCodecError(invalid,path);
 try{return encodeScalarValue(value,path);}catch(error){
  if(!(error instanceof WireCodecError)||error.category!=='unsupported'||!authority)throw error;
  const wire=authority.encode(value,path);
  if(wire.type!==nativeValueType(value))throw new WireCodecError('Encoded value differs from its declared descriptor',path);
  return wire;
 }
}

/** Separately published finite standard representations. These do not widen the
 * five-tag scalar profile and retain every exact instantiated descriptor. */
export function createStandardValueCodec(fallback?:ValueCodecAuthority,consumer?:Pick<NativeConsumer,'scope'|'equalities'|'maxSteps'>&Partial<Pick<NativeConsumer,'environment'>>):ValueCodecAuthority {
 const scope=consumer?.scope,limit=consumer?.maxSteps??100000;
 const equalities=new Map(Object.entries(consumer?.equalities??{}).map(([origin,entry])=>[origin,{
  reference:{...entry.laws.reference},substitution:entry.laws.substitution,scopes:[...entry.consumerScopes],compare:entry.compare
 }]));
 // A reference identifies laws. No wire field may supply a proof or implementation.
 const equality=(input:unknown,type:string|undefined,path:string,items:readonly NativeValue[]=[]):EqualityReference=>{
  const ref=exactObject(input,['origin','revision','scope','kind','type'],path);
  for(const key of ['origin','revision','scope','type']){
   const text=ref[key];if(typeof text!=='string'||!text)throw new WireCodecError('Incomplete equality reference',path);
   assertScalarText(text,path);
  }
  if((ref.kind!=='value'&&ref.kind!=='nominal')||(type!==undefined&&ref.type!==type))
   throw new WireCodecError('Equality kind or element descriptor differs',path);
  const registered=equalities.get(ref.origin as string);
  if(!registered||!scope||!registered.scopes.includes(scope)||registered.substitution!==true||
   (ref.kind==='value'&&!registered.compare)||Object.entries(ref).some(([key,v])=>registered.reference[key as keyof EqualityReference]!==v))
   throw new WireCodecError('No independently admitted exact equality for this consumer',path,'unsupported');
  let remaining=limit;
  if(!Number.isSafeInteger(remaining)||remaining<1)throw new WireCodecError('Invalid comparison budget',path);
  for(let i=0;i<items.length;i++){
   const left=items[i];
   if(nativeValueType(left)!==ref.type)throw new WireCodecError('Item descriptor differs from equality',path);
   for(let j=0;j<i;j++){
    if(--remaining<0)throw new WireCodecError('Collection comparison resource limit reached',path,'unsupported');
    const right=items[j];
    let equal:boolean;
    if(ref.kind==='nominal'){
     if(left.tag!=='opaque'||right.tag!=='opaque')throw new WireCodecError('Nominal equality requires retained origins',path,'unsupported');
     equal=left.origin===right.origin&&left.scope===right.scope;
    }else{
     const decision=registered.compare!(structuredClone(left),structuredClone(right));
     if(decision.status==='unresolved')throw new WireCodecError(decision.reason??'Key comparison is unresolved',path,'unsupported');
     if(decision.status==='refuted')throw new WireCodecError(decision.reason??'Key comparison condition is refuted',path);
     if(decision.status!=='established'||typeof decision.value!=='boolean')throw new Error(decision.reason??'Equality implementation failed to return a Boolean');
     equal=decision.value;
    }
    if(equal)throw new WireCodecError('Duplicate set element or map key under the admitted equality',path);
   }
  }
  return Object.freeze({...registered.reference});
 };
 const descriptor=(module:string,name:string)=>`@${standardOrigin(module,name)}`;
 const errors=new Set([descriptor('Integer','ZeroDivisor'),descriptor('Rational','ZeroDivisor'),descriptor('Text','RangeError'),descriptor('Text','EncodingError')]);
 const decode=(wire:TypedWireValue,path:string):NativeValue=>{
  if(wire.kind!=='standard'){if(fallback)return fallback.decode(wire,path);throw new WireCodecError('No authority admits this nominal representation',path,'unsupported');}
  let value:NativeValue;const data=wire.data;
  const text=(input:unknown,label:string):string=>{if(typeof input!=='string'||!input)throw new WireCodecError(`Expected ${label}`,path);assertScalarText(input,path);return input;};
  switch(wire.representation){
   case 'Natural':{const d=exactObject(data,['decimal'],path),number=canonicalInteger(d.decimal,path);if(number<0n)throw new WireCodecError('Natural must be nonnegative',path);value={tag:'natural',value:number};break;}
   case 'Scalar':{const d=exactObject(data,['value'],path);if(typeof d.value!=='string'||[...d.value].length!==1)throw new WireCodecError('Scalar requires exactly one Unicode scalar',path);assertScalarText(d.value,path);value={tag:'scalar',value:d.value};break;}
   case 'Byte':{const d=exactObject(data,['hex'],path);if(typeof d.hex!=='string'||! /^[0-9a-f]{2}$/u.test(d.hex))throw new WireCodecError('Byte requires two lowercase hexadecimal digits',path);value={tag:'byte',value:Number.parseInt(d.hex,16)};break;}
   case 'Unit':exactObject(data,[],path);value={tag:'unit'};break;
   case 'Ordering':{const d=exactObject(data,['tag'],path);if(!['Less','Equal','Greater'].includes(d.tag as string))throw new WireCodecError('Unknown Ordering constructor',path);value={tag:'ordering',value:d.tag as 'Less'|'Equal'|'Greater'};break;}
   case 'Option':{const d=exactObject(data,['elementType','value'],path),elementType=text(d.elementType,'element descriptor');value={tag:'option',elementType,value:d.value===null?null:decodeWireValue(d.value,authority,elementType,`${path}.value`)};break;}
   case 'Result':{const d=exactObject(data,['valueType','errorType','tag','value'],path),valueType=text(d.valueType,'value descriptor'),errorType=text(d.errorType,'error descriptor');if(d.tag!=='Ok'&&d.tag!=='Error')throw new WireCodecError('Unknown Result constructor',path);value={tag:'result',valueType,errorType,variant:d.tag,value:decodeWireValue(d.value,authority,d.tag==='Ok'?valueType:errorType,`${path}.value`)};break;}
   case 'List':{const d=exactObject(data,['elementType','items'],path),elementType=text(d.elementType,'element descriptor');if(!Array.isArray(d.items))throw new WireCodecError('List items must be a finite array',path);value={tag:'list',elementType,items:Object.freeze(d.items.map((item,i)=>decodeWireValue(item,authority,elementType,`${path}.items[${i}]`)))};break;}
   case 'Equality':{
    const d=exactObject(data,['reference'],path);
    value={tag:'equality',reference:equality(d.reference,undefined,path)};break;
   }
   case 'FiniteSet':{
    const d=exactObject(data,['elementType','items','equality'],path),elementType=text(d.elementType,'element descriptor');
    if(!Array.isArray(d.items))throw new WireCodecError('FiniteSet requires finite items',path);
    const items=Object.freeze(Array.from(d.items,(item,i)=>decodeWireValue(item,authority,elementType,`${path}.items[${i}]`)));
    value={tag:'finite-set',elementType,items,equality:equality(d.equality,elementType,path,items)};break;
   }
   case 'FiniteMap':{
    const d=exactObject(data,['keyType','valueType','entries','equality'],path),keyType=text(d.keyType,'key descriptor'),valueType=text(d.valueType,'value descriptor');
    if(!Array.isArray(d.entries))throw new WireCodecError('FiniteMap requires finite entries',path);
    const entries=Object.freeze(Array.from(d.entries,(item,i)=>{
     const at=`${path}.entries[${i}]`,pair=exactObject(item,['key','value'],at);
     return Object.freeze({key:decodeWireValue(pair.key,authority,keyType,at+'.key'),value:decodeWireValue(pair.value,authority,valueType,at+'.value')});
    }));
    value={tag:'finite-map',keyType,valueType,entries,equality:equality(d.equality,keyType,path,entries.map(pair=>pair.key))};break;
   }
   case 'Division':{const d=exactObject(data,['quotient','remainder'],path),quotient=canonicalInteger(d.quotient,path),remainder=canonicalInteger(d.remainder,path);if(remainder<0n)throw new WireCodecError('Division remainder must be nonnegative',path);value={tag:'division',quotient,remainder};break;}
   case 'Error':exactObject(data,[],path);if(!errors.has(wire.type)){if(fallback)return fallback.decode(wire,path);throw new WireCodecError('This error descriptor has no published representation',path,'unsupported');}value={tag:'error',type:wire.type};break;
   default:throw new WireCodecError('Unknown standard representation',path,'unsupported');
  }
  if(nativeValueType(value)!==wire.type)throw new WireCodecError('Published standard representation differs from the exact descriptor',path);return value;
 };
 const encode=(value:NativeValue,path:string):TypedWireValue=>{
  let representation:StandardWireValue['representation'],data:unknown;
  switch(value.tag){
   case 'natural':if(value.value<0n)throw new WireCodecError('Negative native Natural',path);representation='Natural';data={decimal:String(value.value)};break;
   case 'scalar':assertScalarText(value.value,path);if([...value.value].length!==1)throw new WireCodecError('Native Scalar is not a single scalar',path);representation='Scalar';data={value:value.value};break;
   case 'byte':if(!Number.isInteger(value.value)||value.value<0||value.value>255)throw new WireCodecError('Native Byte is out of range',path);representation='Byte';data={hex:value.value.toString(16).padStart(2,'0')};break;
   case 'unit':representation='Unit';data={};break;
   case 'ordering':representation='Ordering';data={tag:value.value};break;
   case 'option':representation='Option';data={elementType:value.elementType,value:value.value===null?null:encodeWireValue(value.value,authority,`${path}.value`)};break;
   case 'result':representation='Result';data={valueType:value.valueType,errorType:value.errorType,tag:value.variant,value:encodeWireValue(value.value,authority,`${path}.value`)};break;
   case 'list':representation='List';data={elementType:value.elementType,items:value.items.map((item,i)=>encodeWireValue(item,authority,`${path}.items[${i}]`))};break;
   case 'equality':representation='Equality';data={reference:equality(value.reference,undefined,path)};break;
   case 'finite-set':representation='FiniteSet';data={elementType:value.elementType,equality:equality(value.equality,value.elementType,path,value.items),
    items:value.items.map((item,i)=>encodeWireValue(item,authority,`${path}.items[${i}]`))};break;
   case 'finite-map':representation='FiniteMap';data={keyType:value.keyType,valueType:value.valueType,equality:equality(value.equality,value.keyType,path,value.entries.map(e=>e.key)),
    entries:value.entries.map(({key,value},i)=>({key:encodeWireValue(key,authority,`${path}.entries[${i}].key`),value:encodeWireValue(value,authority,`${path}.entries[${i}].value`)}))};break;
   case 'division':if(value.remainder<0n)throw new WireCodecError('Native Division remainder is negative',path);representation='Division';data={quotient:String(value.quotient),remainder:String(value.remainder)};break;
   case 'error':if(!errors.has(value.type)){if(fallback)return fallback.encode(value,path);throw new WireCodecError('Error requires its independently published representation',path,'unsupported');}representation='Error';data={};break;
   default:if(fallback)return fallback.encode(value,path);throw new WireCodecError(`No published representation for ${value.tag}`,path,'unsupported');
  }
  return {schema:'pollyaxis.typed-value/1',type:nativeValueType(value),kind:'standard',representation,data};
 };
 const active=new WeakSet<object>();
 const authority:ValueCodecAuthority={
  decode(wire,path){
   if(active.has(wire))throw new WireCodecError('Cyclic typed wire value',path);
   active.add(wire);
   try{
    const value=decode(wire,path),invalid=validateNativeCarrier(value);
    if(invalid)throw new WireCodecError(invalid,path);
    if(nativeValueType(value)!==wire.type)throw new WireCodecError('Decoded value differs from its declared descriptor',path);
    return value;
   }finally{active.delete(wire);}
  },
  encode(value,path){
   const invalid=validateNativeCarrier(value);if(invalid)throw new WireCodecError(invalid,path);
   const wire=encode(value,path);
   if(wire.type!==nativeValueType(value))throw new WireCodecError('Encoded value differs from its declared descriptor',path);
   return wire;
  }
 };return Object.freeze(authority);
}
