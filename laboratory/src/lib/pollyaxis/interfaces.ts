/** Explicit signature inputs for the native checker. Loading one grants no proof/provider authority. */
import {LOGICAL_GROUPS,LOGICAL_EDGES} from './grouping.ts';
import type {ExternalSyntaxModule} from './syntax-environment.ts';
import {createHash} from 'node:crypto';
import type {EqualityReference,Term,Formula} from './propositions.ts';
import type {EqualityInterface} from './proof-kernel.ts';
import { termOrigins, TYPE, AXIS, STRUCTURE, arrow, kindFunction, atom, rigid, application, callable, type Kind, type TypeTerm, type GenericParameter, type ContractReference } from './types.ts';
export type InterfaceBinding={
 name:string;origin:string;category:'type'|'fn'|'operation'|'predicate'|'axis'|'structure'|'kind'|'effect'|'semantics'|'value'|'proof'|'group-declaration'|'operator-declaration'|'constructor';
 /** A semantic publication can pin an exact per-source interpretation.
  * Entries are digests of the complete schema metadata, including source identity. */
 relationModels?:{interpretation:'finite-ground-stable'|'finite-extension';schemas:Readonly<Record<string,string>>};
 kind?:Kind;kindValue?:Kind|'Arrow';type?:TypeTerm;generics?:GenericParameter[];
 representation?:'abstract'|'record'|'variant';fields?:Record<string,TypeTerm>;constructors?:Record<string,TypeTerm[]>;
 /** Publication of an existing variant member, optionally specialised. */
 constructorView?:{owner:string;tag:string;arguments:TypeTerm[]};
 positive?:boolean[];injective?:boolean;domainElementArgument?:number;contracts?:ContractReference[];
};
export type ModuleInterface={name:string;origin:string;revision:string;bindings:InterfaceBinding[];opaqueTypes?:InterfaceBinding[];syntax?:ExternalSyntaxModule};
export type LiteralEnvironment={boolean:string;text:string;scalar:string;integer:string;rational:string};
export type InterfaceEnvironment={modules:ModuleInterface[];literals?:LiteralEnvironment;lock?:Record<string,{origin:string;revision:string;sha256:string}>};
export function canonicalInterfaceDigest(value:unknown):string {
 const sorted=(value:unknown):unknown=>Array.isArray(value)?value.map(sorted):value&&typeof value==='object'?Object.fromEntries(Object.entries(value).filter(([,v])=>v!==undefined).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([k,v])=>[k,sorted(v)])):value;
 return createHash('sha256').update(JSON.stringify(sorted(value))).digest('hex');
}
// Only snapshots built here enter these caches. Freezing the outer environment
// alone cannot establish the immutability of a nested term, binding or lock.
const snapshots=new WeakSet<InterfaceEnvironment>();
const retainedDigests=new WeakMap<ModuleInterface,string>();
export function snapshotInterfaces(environment:InterfaceEnvironment):InterfaceEnvironment {
 if(snapshots.has(environment))return environment;
 const retained=nativeCopy(environment);
 for(const module of retained.modules)retainedDigests.set(module,canonicalInterfaceDigest(module));
 snapshots.add(retained);
 return retained;
}
export function interfaceDigest(module:ModuleInterface):string{return retainedDigests.get(module)??canonicalInterfaceDigest(module);}
export function lockInterfaces(environment:InterfaceEnvironment):InterfaceEnvironment {return {...environment,lock:Object.fromEntries(environment.modules.map(m=>[m.name,{origin:m.origin,revision:m.revision,sha256:interfaceDigest(m)}]))};}
export const STANDARD_REVISION='0.32.1';
export const standardOrigin=(module:string,name:string)=>`pollyaxis:${module}@${STANDARD_REVISION}::${name}`;
export type ProofArgumentRole='evidence'|'assumption'|'value'|'derivation';
/** Source argument roles only. Rule validity and authority are checked by Appendix F. */
export const LOGIC_PROOF_APPLICATIONS:Readonly<Record<string,{roles:readonly ProofArgumentRole[];minimum?:number;variadic?:ProofArgumentRole|'typed'}>>={
 andIntroduction:{roles:['evidence','evidence']},
 andEliminationLeft:{roles:['evidence']},andEliminationRight:{roles:['evidence']},
 impliesElimination:{roles:['evidence','evidence']},
 orIntroductionLeft:{roles:['evidence']},orIntroductionRight:{roles:['evidence']},
 truthIntroduction:{roles:[]},finiteBoolean:{roles:[],variadic:'evidence'},
 impliesIntroduction:{roles:['assumption','evidence']},
 orElimination:{roles:['evidence','assumption','evidence','assumption','evidence']},
 notIntroduction:{roles:['assumption','evidence']},notElimination:{roles:['evidence','evidence']},
 forallIntroduction:{roles:['derivation','value','assumption'],minimum:2},
 forallElimination:{roles:['evidence','evidence','value']},
 existsIntroduction:{roles:['evidence','evidence','value']},
 existsElimination:{roles:['evidence','derivation','value','assumption','assumption'],minimum:4},
 equalityReflexivity:{roles:['value']},equalitySymmetry:{roles:['evidence']},
 equalityTransitivity:{roles:['evidence','evidence']},
 equalityCongruence:{roles:[],variadic:'typed'},equalitySubstitution:{roles:[],variadic:'typed'},
 exactRational:{roles:[],variadic:'evidence'},finiteDomain:{roles:[],variadic:'typed'},
 induction:{roles:[],variadic:'typed'},coinduction:{roles:[],variadic:'typed'},
};
const A=(module:string,name:string,kind:Kind=TYPE,positive?:boolean[])=>atom(standardOrigin(module,name),kind,positive);
const app=(h:TypeTerm,args:TypeTerm[])=>application(h,args,TYPE);
const c=(n:string)=>A('Core',n);
/** Named signatures come from J.2–J.6. The caller explicitly selects this dependency set. */
export function standardInterfaces():InterfaceEnvironment {
 const modules:ModuleInterface[]=[];
 const module=(name:string,bindings:InterfaceBinding[])=>{const m:ModuleInterface={name,origin:`pollyaxis:${name}`,revision:STANDARD_REVISION,bindings};modules.push(m);return m;};
 const data=(m:string,name:string,parameters:Kind[]=[],representation:InterfaceBinding['representation']='abstract',positive?:boolean[]):InterfaceBinding=>({name,origin:standardOrigin(m,name),category:'type',kind:kindFunction(parameters),generics:parameters.map((kind,i)=>({origin:`${standardOrigin(m,name)}::$${i}`,name:`T${i}`,kind})),representation,positive,injective:true});
 const coreNames=['Boolean','Unit','Scalar','Text','Byte','Bytes','Integer','Natural','Rational'];
 const core=module('Core',coreNames.map(n=>data('Core',n)));
 core.bindings.find(b=>b.name==='Unit')!.representation='record';core.bindings.find(b=>b.name==='Unit')!.fields={};
 const option=data('Core','Option',[TYPE],'variant',[true]),result=data('Core','Result',[TYPE,TYPE],'variant',[true,true]);
 option.constructors={Some:[rigid(option.generics![0].origin)],None:[]};
 result.constructors={Ok:[rigid(result.generics![0].origin)],Error:[rigid(result.generics![1].origin)]};core.bindings.push(option,result);
 const kindBindings:InterfaceBinding[]=['Type','Axis','Structure'].map((name,i)=>({name,origin:standardOrigin('Kind',name),category:'kind',kindValue:[TYPE,AXIS,STRUCTURE][i]}));
 kindBindings.push({name:'Arrow',origin:standardOrigin('Kind','Arrow'),category:'kind',kindValue:'Arrow'});module('Kind',kindBindings);
 const logic=module('Logic',LOGICAL_GROUPS.filter(g=>g.origin!=='Logic::Implies').map(g=>({name:g.origin.split('::').at(-1)!,origin:g.origin,category:'group-declaration' as const})));logic.syntax={name:'Logic',groups:LOGICAL_GROUPS,operators:[],exports:Object.fromEntries(LOGICAL_GROUPS.filter(g=>g.origin!=='Logic::Implies').map(g=>[g.origin.split('::').at(-1)!,g.origin])),precedence:LOGICAL_EDGES};
 // Primitive proof interfaces are explicitly named: their origins, not displayed names, grant checker-rule access.
 for(const name of Object.keys(LOGIC_PROOF_APPLICATIONS))logic.bindings.push({name,origin:standardOrigin('Logic',name),category:'proof'});
 const collections=module('Collections',[]);
 for(const [name,arity] of [['List',1],['FiniteSet',1],['FiniteMap',2]] as const){
  const d=data('Collections',name,Array(arity).fill(TYPE),name==='List'?'variant':'abstract',Array(arity).fill(true));
  if(name==='List'){const t=rigid(d.generics![0].origin);d.constructors={Empty:[],Item:[t,app(A('Collections','List',arrow(TYPE,TYPE),[true]),[t])]};}
  if(name==='FiniteSet')d.domainElementArgument=0;
  collections.bindings.push(d);
 }
 const evidence=module('Evidence',[data('Evidence','Certificate')]);
 const decision=data('Evidence','Decision',[],'variant');decision.constructors={Established:[A('Evidence','Certificate')],Refuted:[A('Evidence','Certificate')],Unresolved:[A('Evidence','Obligations')]};
 evidence.opaqueTypes=[data('Evidence','Obligations')];evidence.bindings.push(decision);
 const dimensions=module('Dimensions',[]);
 for(const name of ['Dynamic','ScalarStructure'])dimensions.bindings.push({name,origin:standardOrigin('Dimensions',name),category:'structure',kind:STRUCTURE,injective:true});
 dimensions.bindings.push({name:'ProductStructure',origin:standardOrigin('Dimensions','ProductStructure'),category:'structure',kind:kindFunction([STRUCTURE,STRUCTURE],STRUCTURE),generics:[{origin:standardOrigin('Dimensions','ProductStructure')+'::S',name:'S',kind:STRUCTURE},{origin:standardOrigin('Dimensions','ProductStructure')+'::U',name:'U',kind:STRUCTURE}],injective:false});
 const families:Record<string,Kind[]>={Values:[STRUCTURE,TYPE],Space:[STRUCTURE],Coordinate:[STRUCTURE],Slot:[STRUCTURE],CoordinateBindings:[STRUCTURE],Permutation:[STRUCTURE,STRUCTURE],BackMap:[STRUCTURE,STRUCTURE],Embedding:[STRUCTURE,STRUCTURE],Projection:[STRUCTURE,STRUCTURE],Bijection:[STRUCTURE,STRUCTURE],JointDomain:[STRUCTURE],SlotDescription:[STRUCTURE],Domain:[TYPE],OrderedDomain:[TYPE],AxisDescription:[TYPE],AlignedSide:[STRUCTURE,TYPE],Alignment:[TYPE,TYPE],Reducer:[STRUCTURE,STRUCTURE,TYPE,TYPE],Interpolation:[STRUCTURE,STRUCTURE,TYPE,TYPE]};
 for(const [name,ks] of Object.entries(families)){const d=data('Dimensions',name,ks,'abstract',ks.map(()=>true));if(name==='Domain'||name==='OrderedDomain')d.domainElementArgument=0;dimensions.bindings.push(d);}
 for(const n of ['AxisReference','CoordinateComponent','DomainDescription'])dimensions.bindings.push(data('Dimensions',n));
 const policy=data('Dimensions','DomainPolicy',[],'variant');policy.constructors=Object.fromEntries(['Exact','Inner','Outer','Left','Right'].map(n=>[n,[]]));dimensions.bindings.push(policy);
 dimensions.bindings.push({name:'IdentityCreation',origin:standardOrigin('Dimensions','IdentityCreation'),category:'effect'});
 const rec=module('Recursion',[]);for(const n of ['Contract','Domain','Descent','Lattice','PointedDomain','ObservationSystem'])rec.bindings.push(data('Recursion',n));
 function fn(m:ModuleInterface,name:string,parameters:TypeTerm[],result:TypeTerm,generics:GenericParameter[]=[],category:'fn'|'operation'|'predicate'='fn',effects:string[]=[]){
  m.bindings.push({name,origin:standardOrigin(m.name,name),category,type:callable(parameters,result,category,generics,effects,[{origin:`${standardOrigin(m.name,name)}/contract`,mode:'latent',source:`specification:0.32.1:J:${m.name}.${name}`,start:0,end:0,bindings:generics.map(g=>g.origin)}]),generics});
 }
 for(const [name,input] of [['unique','Domain'],['wellFounded','Descent'],['least','Lattice'],['greatest','Lattice'],['partial','PointedDomain'],['productive','ObservationSystem']])fn(rec,name,[A('Recursion',input)],A('Recursion','Contract'));
 const types=module('Types',[]),nu=data('Types','Nu',[arrow(TYPE,TYPE)],'abstract',[true]);types.bindings.push(nu);
 const rel=module('Relations',[{name:'Classical',origin:standardOrigin('Relations','Classical'),category:'semantics'}]);void rel;
 const text=module('Text',[]),bytes=module('Bytes',[]),integer=module('Integer',[]),rational=module('Rational',[]);
 const optionOf=(t:TypeTerm)=>app(A('Core','Option',arrow(TYPE,TYPE)),[t]);
 const resultOf=(t:TypeTerm,e:TypeTerm)=>app(A('Core','Result',kindFunction([TYPE,TYPE])),[t,e]);
 // Return variants/error identities are explicit members of their publishing interface.
 text.bindings.push(data('Text','RangeError'),data('Text','EncodingError'));
 const ordering=data('Core','Ordering',[],'variant');ordering.constructors={Less:[],Equal:[],Greater:[]};core.bindings.push(ordering);
 integer.bindings.push(data('Integer','ZeroDivisor'));
 const division=data('Integer','Division',[],'record');division.fields={quotient:c('Integer'),remainder:c('Natural')};integer.bindings.push(division);
 rational.bindings.push(data('Rational','ZeroDivisor'));
 fn(text,'length',[c('Text')],c('Natural'));fn(text,'concat',[c('Text'),c('Text')],c('Text'));fn(text,'at',[c('Text'),c('Natural')],optionOf(c('Scalar')));
 fn(text,'slice',[c('Text'),c('Natural'),c('Natural')],resultOf(c('Text'),A('Text','RangeError')));fn(text,'equal',[c('Text'),c('Text')],c('Boolean'));fn(text,'encodeUtf8',[c('Text')],c('Bytes'));fn(text,'decodeUtf8',[c('Bytes')],resultOf(c('Text'),A('Text','EncodingError')));
 fn(bytes,'length',[c('Bytes')],c('Natural'));fn(bytes,'at',[c('Bytes'),c('Natural')],optionOf(c('Byte')));fn(bytes,'concat',[c('Bytes'),c('Bytes')],c('Bytes'));
 for(const name of ['add','subtract','multiply']){fn(integer,name,[c('Integer'),c('Integer')],c('Integer'));fn(rational,name,[c('Rational'),c('Rational')],c('Rational'));}
 fn(integer,'compare',[c('Integer'),c('Integer')],c('Ordering'));fn(integer,'divide',[c('Integer'),c('Integer')],resultOf(A('Integer','Division'),A('Integer','ZeroDivisor')));
 fn(rational,'make',[c('Integer'),c('Integer')],resultOf(c('Rational'),A('Rational','ZeroDivisor')));fn(rational,'divide',[c('Rational'),c('Rational')],resultOf(c('Rational'),A('Rational','ZeroDivisor')));fn(rational,'compare',[c('Rational'),c('Rational')],c('Ordering'));
 const list=module('List',[]);
 for(const name of ['length','first','headOption','tail','map','foldLeft']){
  const origin=standardOrigin('List',name),g=['T',...(name==='map'?['U']:name==='foldLeft'?['A']:[])].map(n=>({name:n,origin:`${origin}::${n}`,kind:TYPE}));
  const [t,u]=g.map(p=>rigid(p.origin)),l=app(A('Collections','List',arrow(TYPE,TYPE)),[t]);
  const params=name==='map'?[callable([t],u),l]:name==='foldLeft'?[callable([u,t],u),u,l]:[l];
  const out=name==='length'?c('Natural'):name==='first'?t:name==='headOption'?optionOf(t):name==='map'?app(A('Collections','List',arrow(TYPE,TYPE)),[u]):name==='foldLeft'?u:l;
  fn(list,name,params,out,g);
 }
 const finiteSet=module('FiniteSet',[]),finiteMap=module('FiniteMap',[]);
 // J.4 leaves Equality<T>'s source qualification unspecified. Its carrier is an
 // opaque signature dependency here; the consumer supplies the admitted laws.
 finiteSet.opaqueTypes=[data('FiniteSet','Equality',[TYPE],'abstract',[true])];
 for(const name of ['make','contains','union','intersection']){
  const origin=standardOrigin('FiniteSet',name),g=[{name:'T',origin:`${origin}::T`,kind:TYPE}],t=rigid(g[0].origin);
  const set=app(A('Collections','FiniteSet',arrow(TYPE,TYPE),[true]),[t]),ls=app(A('Collections','List',arrow(TYPE,TYPE),[true]),[t]);
  const equality=app(A('FiniteSet','Equality',arrow(TYPE,TYPE),[true]),[t]);
  fn(finiteSet,name,name==='make'?[ls,equality]:name==='contains'?[set,t]:[set,set],name==='contains'?c('Boolean'):set,g);
 }
 for(const name of ['lookup','insert','remove']){
  const origin=standardOrigin('FiniteMap',name),g=['K','V'].map(name=>({name,origin:`${origin}::${name}`,kind:TYPE})),[k,v]=g.map(p=>rigid(p.origin));
  const map=app(A('Collections','FiniteMap',kindFunction([TYPE,TYPE]),[true,true]),[k,v]);
  fn(finiteMap,name,name==='insert'?[map,k,v]:[map,k],name==='lookup'?optionOf(v):map,g);
 }

 // J.5 signatures retain their exact structural arguments; value-domain evidence remains a separate judgement.
 const dimSpecs:[string,string[],(v:Record<string,TypeTerm>,d:(name:string,...args:TypeTerm[])=>TypeTerm)=>[TypeTerm[],TypeTerm]][]=[
  ['axisDescription',['C'],(v,d)=>[[d('Domain',v.C)],d('AxisDescription',v.C)]],
  ['identified',['C'],(v,d)=>[[d('AxisReference'),d('Domain',v.C)],d('Space',A('Dimensions','Dynamic',STRUCTURE))]],
  ['positional',['C'],(v,d)=>[[d('OrderedDomain',v.C)],d('Space',A('Dimensions','Dynamic',STRUCTURE))]],
  ['scalarSpace',[],(_,d)=>[[],d('Space',A('Dimensions','ScalarStructure',STRUCTURE))]],
  ['product',['S','U'],(v,d)=>[[d('Space',v.S),d('Space',v.U)],d('Space',application(A('Dimensions','ProductStructure',kindFunction([STRUCTURE,STRUCTURE],STRUCTURE)),[v.S,v.U],STRUCTURE))]],
  ['subspace',['S'],(v,d)=>[[d('Space',v.S),d('JointDomain',v.S)],d('Space',A('Dimensions','Dynamic',STRUCTURE))]],
  ['generate',['S','T'],(v,d)=>[[d('Space',v.S),callable([d('Coordinate',v.S)],v.T)],d('Values',v.S,v.T)]],
  ['spaceOf',['S','T'],(v,d)=>[[d('Values',v.S,v.T)],d('Space',v.S)]],
  ['slots',['S'],(v,d)=>[[d('Space',v.S)],d('SlotDescription',v.S)]],
  ['domain',['S'],(v,d)=>[[d('Space',v.S)],d('JointDomain',v.S)]],
  ['axisOf',['S'],(v,d)=>[[d('Slot',v.S)],d('AxisReference')]],
  ['coordinateDomain',['S'],(v,d)=>[[d('Slot',v.S)],d('DomainDescription')]],
  ['coordinate',['S'],(v,d)=>[[d('Space',v.S),d('CoordinateBindings',v.S)],d('Coordinate',v.S)]],
  ['at',['S','T'],(v,d)=>[[d('Values',v.S,v.T),d('Coordinate',v.S)],v.T]],
  ['backmap',['S','U'],(v,d)=>[[d('Space',v.S),d('Space',v.U),callable([d('Coordinate',v.U)],d('Coordinate',v.S))],d('BackMap',v.U,v.S)]],
  ['reindex',['S','U','T'],(v,d)=>[[d('Values',v.S,v.T),d('Space',v.U),d('BackMap',v.U,v.S)],d('Values',v.U,v.T)]],
  ['reorder',['S','U','T'],(v,d)=>[[d('Values',v.S,v.T),d('Permutation',v.S,v.U)],d('Values',v.U,v.T)]],
  ['restrict',['S','T'],(v,d)=>[[d('Values',v.S,v.T),d('JointDomain',v.S)],d('Values',A('Dimensions','Dynamic',STRUCTURE),v.T)]],
  ['slice',['S','T'],(v,d)=>[[d('Values',v.S,v.T),d('Slot',v.S),d('CoordinateComponent')],d('Values',A('Dimensions','Dynamic',STRUCTURE),v.T)]],
  ['reshape',['S','U','T'],(v,d)=>[[d('Values',v.S,v.T),d('Space',v.U),d('Bijection',v.U,v.S)],d('Values',v.U,v.T)]],
  ['broadcast',['S','U','T'],(v,d)=>[[d('Values',v.S,v.T),d('Space',v.U)],d('Values',application(A('Dimensions','ProductStructure',kindFunction([STRUCTURE,STRUCTURE],STRUCTURE)),[v.S,v.U],STRUCTURE),v.T)]],
  ['lift',['S','U','T','V'],(v,d)=>[[d('Values',v.S,v.T),d('Space',v.U),callable([d('Coordinate',v.S),v.T,d('Coordinate',v.U)],v.V)],d('Values',application(A('Dimensions','ProductStructure',kindFunction([STRUCTURE,STRUCTURE],STRUCTURE)),[v.S,v.U],STRUCTURE),v.V)]],
  ['extend',['S','U','T'],(v,d)=>[[d('Values',v.S,v.T),d('Space',v.U),d('Embedding',v.S,v.U),callable([d('Coordinate',v.U)],v.T)],d('Values',v.U,v.T)]],
  ['collapse',['S','U','T'],(v,d)=>[[d('Values',v.S,v.T),d('Projection',v.S,v.U)],d('Values',v.U,v.T)]],
  ['reduce',['S','U','T','V'],(v,d)=>[[d('Values',v.S,v.T),d('Projection',v.S,v.U),d('Reducer',v.S,v.U,v.T,v.V)],d('Values',v.U,v.V)]],
  ['interpolate',['S','U','T','V'],(v,d)=>[[d('Values',v.S,v.T),d('Space',v.U),d('Interpolation',v.S,v.U,v.T,v.V)],d('Values',v.U,v.V)]],
  ['map',['S','T','V'],(v,d)=>[[callable([v.T],v.V),d('Values',v.S,v.T)],d('Values',v.S,v.V)]],
  ['align',['S','U','T','V'],(v,d)=>[[d('Values',v.S,v.T),d('Values',v.U,v.V),d('Correspondence',v.S,v.U),d('DomainPolicy')],d('Alignment',v.T,v.V)]],
  ['fill',['S','T'],(v,d)=>[[d('AlignedSide',v.S,v.T),callable([d('Coordinate',v.S)],v.T)],d('Values',v.S,v.T)]],
  ['freshAxis',['C'],(v,d)=>[[d('AxisDescription',v.C)],d('AxisReference')]],
 ];
 dimensions.bindings.push(data('Dimensions','Correspondence',[STRUCTURE,STRUCTURE],'abstract',[true,true]));
 for(const [name,names,form] of dimSpecs){
  const gs=names.map(name=>({name,origin:`${standardOrigin('Dimensions',name)}:argument:${name}`,kind:['S','U'].includes(name)?STRUCTURE:TYPE}));
  // Parameter identities belong to this function, not to the generic parameter's display spelling.
  gs.forEach(g=>g.origin=`${standardOrigin('Dimensions',name)}::${g.name}`);
  const vs=Object.fromEntries(gs.map(g=>[g.name,rigid(g.origin,g.kind)]));
  const d=(family:string,...args:TypeTerm[])=>{const b=dimensions.bindings.find(b=>b.name===family)!;return application(atom(b.origin,b.kind??TYPE,b.positive),args,TYPE);};
  const [ps,r]=form(vs,d);fn(dimensions,name,ps,r,gs,name==='freshAxis'?'operation':'fn',name==='freshAxis'?[standardOrigin('Dimensions','IdentityCreation')]:[]);
 }

 const literals={boolean:standardOrigin('Core','Boolean'),text:standardOrigin('Core','Text'),scalar:standardOrigin('Core','Scalar'),integer:standardOrigin('Core','Integer'),rational:standardOrigin('Core','Rational')};
 return lockInterfaces({modules,literals});
}

/** Finite mathematical values for the explicit J.2–J.4 native interface.
 * These values grant no provider, proof, callback or equality authority.
 */
export type NativeReference={origin:string;revision:string;scope:string};
export type NativeValue=
 | {tag:'boolean';value:boolean}|{tag:'unit'}
 | {tag:'scalar'|'text';value:string}|{tag:'byte';value:number}|{tag:'bytes';value:readonly number[]}
 | {tag:'integer'|'natural';value:bigint}|{tag:'rational';numerator:bigint;denominator:bigint}
 | {tag:'ordering';value:'Less'|'Equal'|'Greater'}|{tag:'division';quotient:bigint;remainder:bigint}
 | {tag:'error';type:string}
 | {tag:'option';elementType:string;value:NativeValue|null}
 | {tag:'result';valueType:string;errorType:string;variant:'Ok'|'Error';value:NativeValue}
 | {tag:'list';elementType:string;items:readonly NativeValue[]}
 | {tag:'finite-set';elementType:string;items:readonly NativeValue[];equality:EqualityReference}
 | {tag:'finite-map';keyType:string;valueType:string;entries:readonly {key:NativeValue;value:NativeValue}[];equality:EqualityReference}
 | {tag:'equality';reference:EqualityReference}
 | {tag:'callable';reference:NativeReference;parameterTypes:readonly string[];resultType:string}
 | {tag:'opaque';type:string;origin:string;scope:string};
export type NativeStatus='established'|'refuted'|'unresolved'|'engine-failure';
export type NativeCondition={status:NativeStatus;reason?:string};
export type NativeObligation=NativeCondition&NativeReference&{arguments:readonly NativeValue[];observation:'complete';kind:'callback'|'equality'};
export type NativeEvaluation=NativeCondition&{value?:NativeValue;category?:'invalidity'|'refutation'|'unsupported'|'engine-failure';completion?:'returned'|'partial-bottom'|'finite-prefix';obligations:NativeObligation[];usedInterfaces:NativeReference[]};
/** These registries are independently admitted consumer inputs, as in ProofContext.
 * A collection retains only the reference, never a self-issued admission flag.
 */
export type NativeEquality={laws:EqualityInterface;consumerScopes:readonly string[];compare?:(left:NativeValue,right:NativeValue)=>NativeCondition&{value?:boolean}};
export type NativeCallback={reference:NativeReference;consumerScopes:readonly string[];parameterTypes:readonly string[];resultType:string;requires:(args:readonly NativeValue[],observation:'complete')=>NativeCondition;invoke:(args:readonly NativeValue[])=>NativeEvaluation};
export type NativeConsumer={environment:InterfaceEnvironment;scope:string;equalities?:Readonly<Record<string,NativeEquality>>;callbacks?:Readonly<Record<string,NativeCallback>>;observeValue?:(value:NativeValue,observation:string)=>NativeCondition;maxSteps?:number};
const nativeType=(module:string,name:string)=>`@${standardOrigin(module,name)}`;
const nativeApplied=(module:string,name:string,...args:string[])=>`${nativeType(module,name)}<${args.join(',')}>`;
/** Uses the same descriptor keys as the source checker's termKey. */
export function nativeValueType(value:NativeValue):string {
 switch(value.tag){
  case 'boolean':return nativeType('Core','Boolean');case 'unit':return nativeType('Core','Unit');
  case 'scalar':return nativeType('Core','Scalar');case 'text':return nativeType('Core','Text');
  case 'byte':return nativeType('Core','Byte');case 'bytes':return nativeType('Core','Bytes');
  case 'integer':return nativeType('Core','Integer');case 'natural':return nativeType('Core','Natural');case 'rational':return nativeType('Core','Rational');
  case 'ordering':return nativeType('Core','Ordering');case 'division':return nativeType('Integer','Division');
  case 'error':case 'opaque':return value.type;
  case 'option':return nativeApplied('Core','Option',value.elementType);
  case 'result':return nativeApplied('Core','Result',value.valueType,value.errorType);
  case 'list':return nativeApplied('Collections','List',value.elementType);
  case 'finite-set':return nativeApplied('Collections','FiniteSet',value.elementType);
  case 'finite-map':return nativeApplied('Collections','FiniteMap',value.keyType,value.valueType);
  case 'equality':return nativeApplied('FiniteSet','Equality',value.reference.type);
  case 'callable':return `fn[](${value.parameterTypes.join(',')})->${value.resultType} effects()`;
 }
}
/** Exact term representation shared by source observation and checked proof instantiation. */
export function nativeValueTerm(value:NativeValue):Term {
 const type=nativeValueType(value),literal=(value:string|boolean):Term=>({tag:'literal',value,type,scope:'literal'});
 const application=(origin:string,args:NativeValue[],scope:string):Term=>({tag:'application',origin,revision:STANDARD_REVISION,args:args.map(nativeValueTerm),type,scope});
 switch(value.tag){
  case 'boolean':case 'text':case 'scalar':return literal(value.value);
  case 'integer':case 'natural':case 'byte':return literal(String(value.value));
  case 'rational':return {tag:'rational',numerator:String(value.numerator),denominator:String(value.denominator),type,scope:'literal'};
  case 'opaque':return {tag:'constant',origin:value.origin,type,scope:value.scope};
  case 'callable':case 'equality':return {tag:'constant',origin:value.reference.origin,type,scope:value.reference.scope};
  case 'unit':return application(standardOrigin('Core','Unit'),[],'pollyaxis:Core');
  case 'ordering':return application(`${standardOrigin('Core','Ordering')}::${value.value}`,[],'pollyaxis:Core');
  case 'error':return {tag:'constant',origin:value.type,type,scope:value.type.split('::')[0]};
  case 'division':return application(standardOrigin('Integer','Division'),[{tag:'integer',value:value.quotient},{tag:'natural',value:value.remainder}],'pollyaxis:Integer');
  case 'option':return application(`${standardOrigin('Core','Option')}::${value.value===null?'None':'Some'}`,value.value===null?[]:[value.value],'pollyaxis:Core');
  case 'result':return application(`${standardOrigin('Core','Result')}::${value.variant}`,[value.value],'pollyaxis:Core');
  case 'bytes':return application(standardOrigin('Core','Bytes'),value.value.map(value=>({tag:'byte',value})),'pollyaxis:Core');
  case 'list':return application(standardOrigin('Collections','List'),[...value.items],'pollyaxis:Collections');
  case 'finite-set':return application(standardOrigin('Collections','FiniteSet'),[{tag:'equality',reference:value.equality},...value.items],'pollyaxis:Collections');
  case 'finite-map':return application(standardOrigin('Collections','FiniteMap'),[{tag:'equality',reference:value.equality},...value.entries.flatMap(e=>[e.key,e.value])],'pollyaxis:Collections');
 }
}
/** Read descriptor arguments without treating a source name as a native type identity. */
function nativeTypeArguments(type:string,module:string,name:string,count:number):string[]|undefined {
 const prefix=`${nativeType(module,name)}<`;if(!type.startsWith(prefix)||!type.endsWith('>'))return;
 const body=type.slice(prefix.length,-1),args:string[]=[];let start=0,angles=0,round=0,square=0;
 for(let i=0;i<body.length;i++){const c=body[i];if(c==='<')angles++;else if(c==='>'&&body[i-1]!=='-')angles--;else if(c==='(')round++;else if(c===')')round--;else if(c==='[')square++;else if(c===']')square--;else if(c===','&&!angles&&!round&&!square){args.push(body.slice(start,i));start=i+1;}if(angles<0||round<0||square<0)return;}
 args.push(body.slice(start));return !angles&&!round&&!square&&args.length===count&&args.every(Boolean)?args:undefined;
}
const nativeTermScope=(scope:string,module:ModuleInterface)=>scope===module.origin||scope===`interface:${module.origin}@${module.revision}`;
/** Fixed native meanings only. Symbolic terms stay symbolic; calculation failure is not false. */
export function evaluateNativeTerm(term:Term,consumer:NativeConsumer):NativeEvaluation|undefined {
 const fail=(status:'unresolved'|'refuted'|'engine-failure',reason:string):NativeEvaluation=>({status,reason,category:status==='refuted'?'invalidity':status==='engine-failure'?'engine-failure':'unsupported',obligations:[],usedInterfaces:[]});
 let remaining=consumer.maxSteps??100000;
 const decode=(t:Term):NativeEvaluation|undefined=>{
  if(--remaining<0)return fail('unresolved','Native term interpretation budget exhausted');
  if(!t||typeof t!=='object'||typeof t.type!=='string'||typeof t.scope!=='string')return fail('refuted','Malformed typed native term');
  if(t.tag==='variable')return;
  const good=(value:NativeValue,prior:NativeEvaluation[]=[]):NativeEvaluation=>nativeValueType(value)!==t.type?fail('refuted','Native term descriptor differs from its exact value'):{status:'established',value:nativeCopy(value),obligations:prior.flatMap(x=>x.obligations),usedInterfaces:prior.flatMap(x=>x.usedInterfaces)};
  if(t.tag==='literal'||t.tag==='rational'){
   const dependency=nativeDependencyError('Core',consumer.environment);if(dependency)return fail('unresolved',dependency);
   if(t.scope!=='literal')return;
   if(t.tag==='rational'){
    if(t.type!==nativeType('Core','Rational')||!/^(-?(0|[1-9][0-9]*))$/.test(t.numerator)||!/^[1-9][0-9]*$/.test(t.denominator))return fail('refuted','Malformed exact Rational term');
    const numerator=BigInt(t.numerator),denominator=BigInt(t.denominator);return nativeGcd(numerator,denominator)===1n?good({tag:'rational',numerator,denominator}):fail('refuted','Rational term is not in canonical form');
   }
   if(t.type===nativeType('Core','Boolean'))return typeof t.value==='boolean'?good({tag:'boolean',value:t.value}):fail('refuted','Boolean literal has a different value form');
   if(t.type===nativeType('Core','Text')||t.type===nativeType('Core','Scalar')){const tag=t.type===nativeType('Core','Text')?'text':'scalar';return typeof t.value==='string'&&nativeScalarText(t.value)&&(tag==='text'||[...t.value].length===1)?good({tag,value:t.value}):fail('refuted','Invalid Unicode scalar literal');}
   if(['Integer','Natural','Byte'].some(name=>t.type===nativeType('Core',name))){
    if(typeof t.value!=='string'||! /^-?(0|[1-9][0-9]*)$/.test(t.value))return fail('refuted','Malformed exact integer term');const value=BigInt(t.value);
    if(t.type===nativeType('Core','Integer'))return good({tag:'integer',value});
    if(value<0n)return fail('refuted','Nonnegative native descriptor contains a negative value');
    return t.type===nativeType('Core','Natural')?good({tag:'natural',value}):value<=255n?good({tag:'byte',value:Number(value)}):fail('refuted','Byte term exceeds 255');
   }
   return;
  }
  if(t.tag==='constant'){
   const equality=consumer.equalities?.[t.origin],callback=consumer.callbacks?.[t.origin];
   if(equality){const r=equality.laws.reference;if(r.origin!==t.origin||r.scope!==t.scope||equality.laws.substitution!==true||!equality.consumerScopes.includes(consumer.scope))return fail('unresolved','Equality term has no exact consumer authority');const result=good({tag:'equality',reference:r});return {...result,usedInterfaces:[r]};}
   if(callback){if(callback.reference.origin!==t.origin||callback.reference.scope!==t.scope||!callback.consumerScopes.includes(consumer.scope))return fail('unresolved','Callable term has no exact consumer authority');const result=good({tag:'callable',reference:callback.reference,parameterTypes:callback.parameterTypes,resultType:callback.resultType});return {...result,usedInterfaces:[callback.reference]};}
   if(nativeTypeArguments(t.type,'FiniteSet','Equality',1)||t.type.startsWith('fn['))return;
   const errorModule=([['Integer','ZeroDivisor'],['Rational','ZeroDivisor'],['Text','RangeError'],['Text','EncodingError']] as const).find(([module,name])=>t.type==='@'+standardOrigin(module,name))?.[0];
   if(t.origin===t.type&&t.scope===t.type.split('::')[0]&&errorModule){const dependency=nativeDependencyError(errorModule,consumer.environment);return dependency?fail('unresolved',dependency):good({tag:'error',type:t.type});}
   // An opaque constant denotes only its retained nominal identity, never a computed value.
   if(!t.type.startsWith('@pollyaxis:')&&t.origin&&t.scope)return good({tag:'opaque',type:t.type,origin:t.origin,scope:t.scope});return;
  }
  if(t.tag!=='application'||!Array.isArray(t.args))return;
  const authority=nativeInterfaceAuthority(t.origin,consumer.environment);
  if(typeof authority!=='string'){
   if(t.revision!==authority.module.revision||!nativeTermScope(t.scope,authority.module))return fail('unresolved','Native application has a stale revision or different declaration scope');
   const prior:NativeEvaluation[]=[],args:NativeValue[]=[];for(const a of t.args){const r=decode(a);if(!r||r.status!=='established'||!r.value)return r;prior.push(r);args.push(r.value);}
   const result=evaluateNativeInterface(t.origin,args,{...consumer,maxSteps:remaining});
   if(result.status==='established'&&result.value&&nativeValueType(result.value)!==t.type)return fail('refuted','Native application has a different result descriptor');
   return {...result,obligations:[...prior.flatMap(x=>x.obligations),...result.obligations],usedInterfaces:[...prior.flatMap(x=>x.usedInterfaces),...result.usedInterfaces]};
  }
  const standard=nativeCanonical??=snapshotInterfaces(standardInterfaces()),owner=standard.modules.find(m=>[...m.bindings,...m.opaqueTypes??[]].some(b=>t.origin===b.origin||Object.keys(b.constructors??{}).some(name=>t.origin===`${b.origin}::${name}`)));
  if(!owner||t.revision!==owner.revision||!nativeTermScope(t.scope,owner))return;
  const dependency=nativeDependencyError(owner.name,consumer.environment)??nativeDependencyError('Core',consumer.environment);if(dependency)return fail('unresolved',dependency);
  const prior:NativeEvaluation[]=[],args:NativeValue[]=[];for(const a of t.args){const r=decode(a);if(!r||r.status!=='established'||!r.value)return r;prior.push(r);args.push(r.value);}
  const completed=(value:NativeValue)=>{const result=good(value,prior);return {...result,usedInterfaces:[...result.usedInterfaces,{origin:t.origin,revision:owner.revision,scope:owner.origin}]};};
  if(t.origin===standardOrigin('Core','Unit')&&!args.length)return completed({tag:'unit'});
  for(const value of ['Less','Equal','Greater'] as const)if(t.origin===`${standardOrigin('Core','Ordering')}::${value}`&&!args.length)return completed({tag:'ordering',value});
  if(t.origin===standardOrigin('Integer','Division')&&args.length===2&&args[0].tag==='integer'&&args[1].tag==='natural')return completed({tag:'division',quotient:args[0].value,remainder:args[1].value});
  if(t.origin===standardOrigin('Core','Bytes')&&args.every(x=>x.tag==='byte'))return completed({tag:'bytes',value:args.map(x=>x.tag==='byte'?x.value:0)});
  const option=nativeTypeArguments(t.type,'Core','Option',1),result=nativeTypeArguments(t.type,'Core','Result',2),list=nativeTypeArguments(t.type,'Collections','List',1),set=nativeTypeArguments(t.type,'Collections','FiniteSet',1),map=nativeTypeArguments(t.type,'Collections','FiniteMap',2);
  if(option&&t.origin===`${standardOrigin('Core','Option')}::None`&&!args.length)return completed({tag:'option',elementType:option[0],value:null});
  if(option&&t.origin===`${standardOrigin('Core','Option')}::Some`&&args.length===1&&nativeValueType(args[0])===option[0])return completed({tag:'option',elementType:option[0],value:args[0]});
  for(const variant of ['Ok','Error'] as const)if(result&&t.origin===`${standardOrigin('Core','Result')}::${variant}`&&args.length===1&&nativeValueType(args[0])===result[variant==='Ok'?0:1])return completed({tag:'result',valueType:result[0],errorType:result[1],variant,value:args[0]});
  if(list){
   if(t.origin===standardOrigin('Collections','List')&&args.every(x=>nativeValueType(x)===list[0]))return completed({tag:'list',elementType:list[0],items:args});
   if(t.origin===`${standardOrigin('Collections','List')}::Empty`&&!args.length)return completed({tag:'list',elementType:list[0],items:[]});
   if(t.origin===`${standardOrigin('Collections','List')}::Item`&&args.length===2&&nativeValueType(args[0])===list[0]&&args[1].tag==='list'&&args[1].elementType===list[0])return completed({tag:'list',elementType:list[0],items:[args[0],...args[1].items]});
  }
  if(set&&t.origin===standardOrigin('Collections','FiniteSet')&&args[0]?.tag==='equality'&&args[0].reference.type===set[0]&&args.slice(1).every(x=>nativeValueType(x)===set[0]))return completed({tag:'finite-set',elementType:set[0],equality:args[0].reference,items:args.slice(1)});
  if(map&&t.origin===standardOrigin('Collections','FiniteMap')&&args[0]?.tag==='equality'&&args[0].reference.type===map[0]&&args.length%2===1&&args.slice(1).every((x,i)=>nativeValueType(x)===map[i%2]))return completed({tag:'finite-map',keyType:map[0],valueType:map[1],equality:args[0].reference,entries:args.slice(1).filter((_,i)=>i%2===0).map((key,i)=>({key,value:args[2*i+2]}))});
  return fail('refuted','Native constructor term differs from its exact arity or payload descriptors');
 };
 try{consumer=retainedConsumer(consumer);return decode(term);}catch(error){return fail('engine-failure',error instanceof Error?error.message:String(error));}
}
/** Only a complete Boolean calculation may replace an admitted native predicate. */
export function evaluateNativeProposition(formula:Extract<Formula,{tag:'predicate'}>,consumer:NativeConsumer):NativeEvaluation|undefined {
 const authority=nativeInterfaceAuthority(formula.origin,consumer.environment);if(typeof authority==='string')return;
 const result=evaluateNativeTerm({tag:'application',origin:formula.origin,revision:formula.revision,scope:formula.scope,type:nativeType('Core','Boolean'),args:formula.args},consumer);
 return result?.status==='established'&&(result.value?.tag!=='boolean'||result.obligations.some(o=>o.status!=='established'))?{...result,status:'engine-failure',category:'engine-failure',reason:'Native predicate claimed completion without an established Boolean observation'}:result;
}
const nativeGcd=(a:bigint,b:bigint):bigint=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const r=a%b;a=b;b=r;}return a;};
function nativeFraction(n:bigint,d:bigint):Extract<NativeValue,{tag:'rational'}>{if(d<0n){n=-n;d=-d;}const g=nativeGcd(n,d);return {tag:'rational',numerator:n/g,denominator:d/g};}
const nativeScalarText=(s:string)=>![...s].some(c=>{const p=c.codePointAt(0)!;return p>=0xd800&&p<=0xdfff;});
const nativeReferenceEqual=(a:NativeReference,b:NativeReference)=>a.origin===b.origin&&a.revision===b.revision&&a.scope===b.scope;
const nativeEqualityEqual=(a:EqualityReference,b:EqualityReference)=>nativeReferenceEqual(a,b)&&a.type===b.type&&a.kind===b.kind;
const nativeReferenceValid=(r:NativeReference)=>!!r&&typeof r.origin==='string'&&r.origin.length>0&&typeof r.revision==='string'&&r.revision.length>0&&typeof r.scope==='string'&&r.scope.length>0;
/** The immutable copy prevents a consumer callback mutating an existing value. */
function nativeCopy<T>(value:T):T {
 if(Array.isArray(value))return Object.freeze(value.map(nativeCopy)) as T;
 if(value&&typeof value==='object')return Object.freeze(Object.fromEntries(Object.entries(value).map(([k,v])=>[k,nativeCopy(v)]))) as T;
 return value;
}
let nativeCanonical:InterfaceEnvironment|undefined;
function admittedModule(module:ModuleInterface,environment:InterfaceEnvironment,expected?:ModuleInterface):boolean {
 const lock=environment.lock&&Object.hasOwn(environment.lock,module.name)?environment.lock[module.name]:undefined;
 if(!module.origin||!module.revision||!lock||module.origin!==lock.origin||module.revision!==lock.revision)return false;
 if(environment.modules.some(other=>other!==module&&(other.name===module.name||other.origin===module.origin)))return false;
 const digest=interfaceDigest(module);
 return digest===lock.sha256&&(!expected||module.origin===expected.origin&&module.revision===expected.revision&&digest===interfaceDigest(expected));
}
function nativeDependencyError(name:string,environment:InterfaceEnvironment):string|undefined {
 const standard=nativeCanonical??=snapshotInterfaces(standardInterfaces()),canonical=standard.modules.find(m=>m.name===name),candidates=environment.modules.filter(m=>m.name===name);
 return canonical&&candidates.length===1&&admittedModule(candidates[0],environment,canonical)?undefined:`Native dependency ${name} does not match the exact admitted origin, revision and locked contents`;
}

/** Resolve a declaration against its defining publication. Follow descriptor and
 * effect dependencies to closure, visiting each origin at most once. A reexport
 * may supply a different local spelling, never a different original signature. */
type LockedResolution={module:ModuleInterface;binding:InterfaceBinding}|string;
const resolutions=new WeakMap<InterfaceEnvironment,WeakMap<InterfaceEnvironment,Map<string,LockedResolution>>>();
export function resolveLockedInterface(origin:string,environment:InterfaceEnvironment,canonical:InterfaceEnvironment):LockedResolution {
 if(!snapshots.has(environment)||!snapshots.has(canonical))return resolvePublication(origin,environment,canonical);
 let references=resolutions.get(environment);
 if(!references)resolutions.set(environment,references=new WeakMap());
 let cache=references.get(canonical);
 if(!cache)references.set(canonical,cache=new Map());
 const found=cache.get(origin);if(found)return found;
 const result=resolvePublication(origin,environment,canonical);
 if(typeof result!=='string')cache.set(origin,Object.freeze(result));
 return result;
}
type Publication={module:ModuleInterface;binding:InterfaceBinding};
const indexes=new WeakMap<InterfaceEnvironment,Map<string,Publication>>();
function publications(canonical:InterfaceEnvironment):Map<string,Publication>{
 const found=indexes.get(canonical);if(found)return found;
 const definitions=new Map<string,Publication>();
 for(const module of canonical.modules)for(const binding of [...module.bindings,...module.opaqueTypes??[]])definitions.set(binding.origin,{module,binding});
 if(snapshots.has(canonical))indexes.set(canonical,definitions);
 return definitions;
}
function resolvePublication(origin:string,environment:InterfaceEnvironment,canonical:InterfaceEnvironment):LockedResolution {
 const definitions=publications(canonical),owner=definitions.get(origin)?.module;
 if(!owner)return 'No defining publication for the selected interface';
 const needed=new Set([owner.name,'Core']),pending=new Set([origin]);
 for(const id of pending){
  const definition=definitions.get(id);if(!definition)return 'No publication for a required descriptor or effect';
  const {module,binding}=definition;needed.add(module.name);
  const terms=[...binding.type?[binding.type]:[],...Object.values(binding.fields??{}),...Object.values(binding.constructors??{}).flat()];
  for(const type of terms)for(const dependency of termOrigins(type))if(definitions.has(dependency))pending.add(dependency);
 }
 for(const name of needed){
  const matches=environment.modules.filter(m=>m.name===name),expected=canonical.modules.find(m=>m.name===name);
  if(!expected||matches.length!==1||!admittedModule(matches[0],environment,expected))return `Dependency ${name} does not match the exact admitted origin, revision and locked contents`;
 }
 const provided=environment.modules.find(m=>m.name===owner.name)!,binding=provided.bindings.find(b=>b.origin===origin)!;
 for(const module of environment.modules){
  if(module===provided)continue;
  for(const view of module.bindings){
   if(view.origin!==origin)continue;
   if(!admittedModule(module,environment)||canonicalInterfaceDigest({...view,name:binding.name})!==canonicalInterfaceDigest(binding))return 'Reexport differs from its defining declaration or lock';
  }
 }
 return {module:provided,binding};
}
export function nativeInterfaceAuthority(origin:string,environment:InterfaceEnvironment):{module:ModuleInterface;binding:InterfaceBinding}|string {
 const standard=nativeCanonical??=snapshotInterfaces(standardInterfaces());
 if(publications(standard).get(origin)?.binding.category!=='fn')return 'No native mathematical meaning is admitted for this binding';
 return resolveLockedInterface(origin,environment,standard);
}
/** J.3 exact text value equality; no nominal identity or unlisted equality is implied. */
export function nativeEqualityInterface(origin:string,environment:InterfaceEnvironment):EqualityInterface|undefined {
 if(origin!==standardOrigin('Text','equal'))return;
 const authority=nativeInterfaceAuthority(origin,environment);if(typeof authority==='string')return;
 const scope=`interface:${authority.module.origin}@${authority.module.revision}`,reference:EqualityReference={origin,revision:authority.module.revision,scope,type:nativeType('Core','Text'),kind:'value'};
 return {reference,substitution:true,congruence:{[standardOrigin('Text','concat')]:{revision:authority.module.revision,scope,parameterEqualities:[reference,reference]}},substitutionPredicates:{[origin]:{revision:authority.module.revision,scope,parameterEqualities:[reference,reference]}}};
}
/** Exact unsigned numeric-token interpretation. A leading sign belongs to an operator. */
export function parseNativeNumericLiteral(token:string,descriptor:string,consumer:NativeConsumer):NativeEvaluation {
 const result=(status:NativeStatus,reason:string,category:NativeEvaluation['category']):NativeEvaluation=>({status,reason,category,obligations:[],usedInterfaces:[]});
 let authority:string|undefined;try{authority=nativeDependencyError('Core',consumer.environment);}catch(error){return result('engine-failure',error instanceof Error?error.message:String(error),'engine-failure');}
 if(authority)return result('unresolved',authority,'unsupported');
 if(typeof token!=='string'||!/^(?:0[bB][01]+|0[oO][0-7]+|0[xX][0-9a-fA-F]+|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)$/.test(token))return result('refuted','Malformed numeric token; leading signs are separate operators','invalidity');
 if(!/^0[bBoOxX]/.test(token)&&/[.eE]/.test(token)&&[nativeType('Core','Integer'),nativeType('Core','Natural'),nativeType('Core','Byte')].includes(descriptor))return result('refuted','A rational token has no implicit integral conversion','invalidity');
 const budget=consumer.maxSteps??100000;if(!Number.isSafeInteger(budget)||budget<1)return result('refuted','Invalid native calculation resource limit','invalidity');
 if(token.length>budget)return result('unresolved','Exact literal exceeds the declared resource limit','unsupported');
 try{
  let n:bigint,d=1n;
  if(/^0[bBoOxX]/.test(token))n=BigInt(token);
  else {
   const m=/^([0-9]+)(?:\.([0-9]+))?(?:[eE]([+-]?[0-9]+))?$/.exec(token)!,digits=m[1]+(m[2]??''),scale=BigInt((m[2]??'').length)-BigInt(m[3]??'0');
   if(token.length>budget||(scale<0n?-scale:scale)>BigInt(budget))return result('unresolved','Exact literal exceeds the declared resource limit','unsupported');
   n=BigInt(digits);if(scale<0n)n*=10n**(-scale);else d=10n**scale;
  }
  const fraction=nativeFraction(n,d);let value:NativeValue;
  if(descriptor===nativeType('Core','Rational'))value=fraction;
  else if([nativeType('Core','Integer'),nativeType('Core','Natural'),nativeType('Core','Byte')].includes(descriptor)){
   if(fraction.denominator!==1n)return result('refuted','The exact literal is not an integer under its expected descriptor','invalidity');
   if(descriptor===nativeType('Core','Byte')){if(fraction.numerator>255n)return result('refuted','Byte literal is outside 0 through 255','invalidity');value={tag:'byte',value:Number(fraction.numerator)};}
   else value={tag:descriptor===nativeType('Core','Natural')?'natural':'integer',value:fraction.numerator};
  }else return result('unresolved','No independently admitted literal contract for the expected descriptor','unsupported');
  return {status:'established',value,obligations:[],usedInterfaces:[{origin:'pollyaxis:Core',revision:STANDARD_REVISION,scope:'pollyaxis:Core'}]};
 }catch(error){return result('engine-failure',error instanceof Error?error.message:String(error),'engine-failure');}
}

// Structural carrier formation is independent of equality laws and callback admission.
// Only the published finite families have a fixed native representation. Other
// descriptor strings may identify separately admitted opaque nominal interfaces.
const standardErrors=new Set([nativeType('Text','RangeError'),nativeType('Text','EncodingError'),nativeType('Integer','ZeroDivisor'),nativeType('Rational','ZeroDivisor')]);
const finiteScalars=new Set([...['Boolean','Unit','Scalar','Text','Byte','Bytes','Integer','Natural','Rational','Ordering'].map(name=>nativeType('Core',name)),nativeType('Integer','Division')]);
const finiteFamilies:[string,string,number][]=[['Core','Option',1],['Core','Result',2],['Collections','List',1],['Collections','FiniteSet',1],['Collections','FiniteMap',2],['FiniteSet','Equality',1]];
function reservedValueDescriptor(type:string):boolean {
 return finiteScalars.has(type)||type.startsWith('fn[')||finiteFamilies.some(([m,n])=>type.startsWith(nativeType(m,n)+'<'));
}
function formedDescriptor(type:string):boolean {
 if(typeof type!=='string'||!type.trim()||!nativeScalarText(type))return false;
 for(const [module,name,arity] of finiteFamilies){
  const head=nativeType(module,name);
  if(type===head)return false;
  if(type.startsWith(head+'<'))return !!nativeTypeArguments(type,module,name,arity)?.every(formedDescriptor);
 }
 if(type.startsWith('@pollyaxis:')&&type.includes('<')&&finiteScalars.has(type.slice(0,type.indexOf('<'))))return false;
 return true;
}
function carrierError(value:NativeValue,spend:()=>void):string|undefined {
 const valid=(v:NativeValue,active=new Set<NativeValue>()):string|undefined=>{
  spend();if(!v||typeof v!=='object'||active.has(v))return 'Malformed or cyclic finite native value';active=new Set(active).add(v);
  const children=(xs:readonly NativeValue[],type?:string):string|undefined=>{for(const x of xs){const error=valid(x,active);if(error)return error;if(type&&nativeValueType(x)!==type)return 'Native collection element differs from its declared descriptor';}return;};
  const equality=(r:EqualityReference,type:string)=>!nativeReferenceValid(r)||!formedDescriptor(r.type)||r.type!==type||!['value','nominal'].includes(r.kind)?'Malformed retained equality reference':undefined;
  switch(v.tag){
   case 'boolean':return typeof v.value==='boolean'?undefined:'Malformed Boolean value';case 'unit':return;
   case 'text':case 'scalar':return typeof v.value==='string'&&nativeScalarText(v.value)&&(v.tag!=='scalar'||[...v.value].length===1)?undefined:'Text contains an isolated surrogate or Scalar does not contain exactly one Unicode scalar';
   case 'byte':return Number.isInteger(v.value)&&v.value>=0&&v.value<=255?undefined:'Byte is outside 0 through 255';
   case 'bytes':return Array.isArray(v.value)&&Array.from(v.value).every(x=>{spend();return Number.isInteger(x)&&x>=0&&x<=255;})?undefined:'Malformed byte sequence';
   case 'integer':case 'natural':return typeof v.value==='bigint'&&(v.tag==='integer'||v.value>=0n)?undefined:'Expected an exact integer or nonnegative natural';
   case 'rational':return typeof v.numerator==='bigint'&&typeof v.denominator==='bigint'&&v.denominator>0n&&nativeGcd(v.numerator,v.denominator)===1n?undefined:'Rational value is not in canonical positive-denominator form';
   case 'ordering':return ['Less','Equal','Greater'].includes(v.value)?undefined:'Malformed Ordering value';
   case 'division':return typeof v.quotient==='bigint'&&typeof v.remainder==='bigint'&&v.remainder>=0n?undefined:'Malformed Euclidean division value';
   case 'error':return formedDescriptor(v.type)&&!reservedValueDescriptor(v.type)?undefined:'Error value has an invalid carrier descriptor';
   case 'opaque':return formedDescriptor(v.type)&&!reservedValueDescriptor(v.type)&&!standardErrors.has(v.type)&&typeof v.origin==='string'&&!!v.origin&&typeof v.scope==='string'&&!!v.scope?undefined:'Opaque value has no exact type, origin or scope';
   case 'option':return !formedDescriptor(v.elementType)?'Option has no element descriptor':v.value===null?undefined:children([v.value],v.elementType);
   case 'result':return !formedDescriptor(v.valueType)||!formedDescriptor(v.errorType)||!['Ok','Error'].includes(v.variant)?'Result has no complete variant descriptor':children([v.value],v.variant==='Ok'?v.valueType:v.errorType);
   case 'list':case 'finite-set':return !formedDescriptor(v.elementType)||!Array.isArray(v.items)?'Collection has no finite typed contents':v.tag==='finite-set'&&equality(v.equality,v.elementType)||children(v.items,v.elementType);
   case 'finite-map':return !formedDescriptor(v.keyType)||!formedDescriptor(v.valueType)||!Array.isArray(v.entries)||Array.from(v.entries).some(e=>!e||typeof e!=='object')?'Map has no finite typed entries':equality(v.equality,v.keyType)||children(v.entries.map(e=>e.key),v.keyType)||children(v.entries.map(e=>e.value),v.valueType);
   case 'equality':return equality(v.reference,v.reference?.type);
   case 'callable':return nativeReferenceValid(v.reference)&&Array.isArray(v.parameterTypes)&&Array.from(v.parameterTypes).every(formedDescriptor)&&formedDescriptor(v.resultType)?undefined:'Callable has no exact reference and signature';
   default:return 'Unknown native value tag';
  }
 };
 return valid(value);
}
export function validateNativeCarrier(value:NativeValue):string|undefined {
 try{return carrierError(value,()=>{});}catch{return 'Malformed finite native carrier';}
}

// Preserve only own registrations. A consumer can replace or mutate a registration
// for a later calculation without changing an observation already in progress.
function retainedConsumer(consumer:NativeConsumer):NativeConsumer {
 const snapshot=<T>(entries:Readonly<Record<string,T>>|undefined):Readonly<Record<string,T>>|undefined=>{
  if(!entries)return;
  const copy:Record<string,T>=Object.create(null);
  for(const name of Object.getOwnPropertyNames(entries))copy[name]=nativeCopy(entries[name]);
  return Object.freeze(copy);
 };
 return {...consumer,callbacks:snapshot(consumer.callbacks),equalities:snapshot(consumer.equalities)};
}

/** Implements only the selected, locked J.3–J.4 finite mathematical interface.
 * Callback/equality failure and resource bounds retain an unresolved obligation;
 * ordinary Result::Error and Option::None remain successfully calculated data.
 */
export function evaluateNativeInterface(origin:string,args:readonly NativeValue[],consumer:NativeConsumer):NativeEvaluation {
 return nativeCalculation(origin,args,consumer);
}
export function evaluateNativeCallback(value:Extract<NativeValue,{tag:'callable'}>,inputs:readonly NativeValue[],consumer:NativeConsumer):NativeEvaluation {
 return nativeCalculation(value,inputs,consumer);
}
function nativeCalculation(origin:string|Extract<NativeValue,{tag:'callable'}>,args:readonly NativeValue[],consumer:NativeConsumer):NativeEvaluation {
 const obligations:NativeObligation[]=[],usedInterfaces:NativeReference[]=[];
 const fail=(status:Exclude<NativeStatus,'established'>,reason:string,category:NativeEvaluation['category']=status==='refuted'?'invalidity':status==='engine-failure'?'engine-failure':'unsupported'):NativeEvaluation=>({status,reason,category,obligations:[...obligations],usedInterfaces:[...usedInterfaces]});
 const good=(value:NativeValue):NativeEvaluation=>({status:'established',value:nativeCopy(value),obligations:[...obligations],usedInterfaces:[...usedInterfaces]});
 let remaining=consumer.maxSteps??100000;if(!Number.isSafeInteger(remaining)||remaining<1)return fail('refuted','Invalid native calculation resource limit');
 const spend=()=>{if(--remaining<0)throw {nativeLimit:true};};
 const valid=(value:NativeValue)=>carrierError(value,spend);
 const acceptCondition=(condition:NativeCondition):NativeEvaluation|undefined=>condition.status==='established'?undefined:condition.status==='refuted'?fail('refuted',condition.reason??'A required native observation condition was refuted','refutation'):condition.status==='unresolved'?fail('unresolved',condition.reason??'A required native observation condition remains unresolved'):condition.status==='engine-failure'?fail('engine-failure',condition.reason??'Native consumer calculation failed'):fail('engine-failure','Native consumer returned a malformed judgement');
 const equalityContract=(reference:EqualityReference):NativeEquality|NativeEvaluation=>{
  const selected=consumer.equalities?.[reference.origin];
  if(!selected||!nativeEqualityEqual(selected.laws.reference,reference)||selected.laws.substitution!==true||!selected.consumerScopes.includes(consumer.scope))return fail('unresolved','Retained equality lacks independently admitted exact laws or consumer scope');
  return selected;
 };
 const equal=(reference:EqualityReference,left:NativeValue,right:NativeValue):boolean|NativeEvaluation=>{
  spend();const selected=equalityContract(reference);if('status' in selected)return selected;
  if(nativeValueType(left)!==reference.type||nativeValueType(right)!==reference.type)return fail('refuted','Equality argument descriptor mismatch');
  let decision:NativeCondition&{value?:boolean};
  if(reference.kind==='nominal'){
   if(left.tag!=='opaque'||right.tag!=='opaque')return fail('unresolved','Nominal equality requires the retained nominal origins');
   decision={status:'established',value:left.origin===right.origin&&left.scope===right.scope};
  }else if(selected.compare)decision=selected.compare(nativeCopy(left),nativeCopy(right));else return fail('unresolved','Value equality has no admitted comparison calculation');
  obligations.push({...reference,kind:'equality',arguments:[left,right],observation:'complete',status:decision.status,reason:decision.reason});usedInterfaces.push(reference);
  const failed=acceptCondition(decision);if(failed)return failed;
  return typeof decision.value==='boolean'?decision.value:fail('engine-failure','Equality calculation did not return a Boolean');
 };
 const callback=(value:Extract<NativeValue,{tag:'callable'}>,arguments_:readonly NativeValue[]):NativeEvaluation=>{
  spend();const selected=consumer.callbacks?.[value.reference.origin];
  if(!selected||!nativeReferenceEqual(selected.reference,value.reference)||!selected.consumerScopes.includes(consumer.scope)||selected.parameterTypes.length!==value.parameterTypes.length||selected.parameterTypes.some((type,i)=>type!==value.parameterTypes[i])||selected.resultType!==value.resultType)return fail('unresolved','Callback lacks an independently admitted exact interface or consumer scope');
  if(arguments_.length!==selected.parameterTypes.length||arguments_.some((x,i)=>nativeValueType(x)!==selected.parameterTypes[i]))return fail('refuted','Callback argument descriptors do not match its declared interface');
  const immutable=nativeCopy(arguments_),required=selected.requires(immutable,'complete');
  obligations.push({...value.reference,kind:'callback',arguments:immutable,observation:'complete',status:required.status,reason:required.reason});usedInterfaces.push(value.reference);
  const failed=acceptCondition(required);if(failed)return failed;
  const evaluated=selected.invoke(immutable);obligations.push(...(evaluated.obligations??[]));usedInterfaces.push(...(evaluated.usedInterfaces??[]));
  const rejected=acceptCondition(evaluated);if(rejected)return rejected;
  if(!evaluated.value)return fail('engine-failure','Established callback returned no mathematical value');
  const error=valid(evaluated.value);if(error||nativeValueType(evaluated.value)!==selected.resultType)return fail('engine-failure',error??'Callback result descriptor differs from its admitted interface');
  if(evaluated.obligations?.some(x=>x.status!=='established'))return fail('engine-failure','Callback claimed completion with an undischarged observation obligation');
  return good(evaluated.value);
 };
 const option=(type:string,value:NativeValue|null):NativeValue=>({tag:'option',elementType:type,value});
 const result=(type:string,errorType:string,value:NativeValue,ok=true):NativeValue=>({tag:'result',valueType:type,errorType,variant:ok?'Ok':'Error',value});
 const errorResult=(type:string,errorType:string):NativeValue=>result(type,errorType,{tag:'error',type:errorType},false);
 const compare=(a:bigint,b:bigint):NativeValue=>({tag:'ordering',value:a<b?'Less':a>b?'Greater':'Equal'});
 try{
  consumer=retainedConsumer(consumer);
  if(!Array.isArray(args))return fail('refuted','Native arguments must form a finite ordered list');
  if(typeof origin!=='string'){
   const error=valid(origin);if(error||origin.tag!=='callable')return fail('refuted',error??'Expected a native callable');
   for(const v of args){const problem=valid(v);if(problem)return fail('refuted',problem);}
   return callback(nativeCopy(origin),nativeCopy(args));
  }
  const authority=nativeInterfaceAuthority(origin,consumer.environment);
  if(typeof authority==='string')return fail('unresolved',authority);
  const {module,binding}=authority;usedInterfaces.push({origin,revision:module.revision,scope:module.origin});
  for(const v of args){const error=valid(v);if(error)return fail('refuted',error);}
  if(binding.type?.tag!=='callable'||args.length!==binding.type.parameters.length)return fail('refuted','Native application has the wrong argument count');
  const values:readonly NativeValue[]=nativeCopy(args),[a,b,d]=values,name=binding.name;
  const tags=(...expected:string[])=>expected.every((tag,i)=>values[i]?.tag===tag);
  if(module.name==='Integer'){
   if(!tags('integer','integer'))return fail('refuted','Integer interface requires exact Integer arguments');
   const x=(a as Extract<NativeValue,{tag:'integer'|'natural'}>).value,y=(b as Extract<NativeValue,{tag:'integer'|'natural'}>).value;
   if(name==='add'||name==='subtract'||name==='multiply')return good({tag:'integer',value:name==='add'?x+y:name==='subtract'?x-y:x*y});
   if(name==='compare')return good(compare(x,y));
   if(name==='divide'){
    const type=nativeType('Integer','Division'),error=nativeType('Integer','ZeroDivisor');if(y===0n)return good(errorResult(type,error));
    const modulus=y<0n?-y:y,remainder=((x%modulus)+modulus)%modulus;return good(result(type,error,{tag:'division',quotient:(x-remainder)/y,remainder}));
   }
  }
  if(module.name==='Rational'){
   const type=nativeType('Core','Rational'),error=nativeType('Rational','ZeroDivisor');
   if(name==='make'){
    if(!tags('integer','integer'))return fail('refuted','Rational::make requires exact Integer arguments');const x=(a as Extract<NativeValue,{tag:'integer'|'natural'}>).value,y=(b as Extract<NativeValue,{tag:'integer'|'natural'}>).value;
    return good(y===0n?errorResult(type,error):result(type,error,nativeFraction(x,y)));
   }
   if(!tags('rational','rational'))return fail('refuted','Rational interface requires canonical Rational arguments');
   const x=a as Extract<NativeValue,{tag:'rational'}>,y=b as Extract<NativeValue,{tag:'rational'}>;
   if(name==='compare')return good(compare(x.numerator*y.denominator,y.numerator*x.denominator));
   if(name==='divide')return good(y.numerator===0n?errorResult(type,error):result(type,error,nativeFraction(x.numerator*y.denominator,x.denominator*y.numerator)));
   if(name==='add'||name==='subtract')return good(nativeFraction(x.numerator*y.denominator+(name==='add'?1n:-1n)*y.numerator*x.denominator,x.denominator*y.denominator));
   if(name==='multiply')return good(nativeFraction(x.numerator*y.numerator,x.denominator*y.denominator));
  }
  if(module.name==='Text'){
   if(name==='decodeUtf8'){
    if(a.tag!=='bytes')return fail('refuted','Text::decodeUtf8 requires Bytes');const type=nativeType('Core','Text'),error=nativeType('Text','EncodingError');
    try{return good(result(type,error,{tag:'text',value:new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(Uint8Array.from(a.value))}));}catch(error_){if(error_ instanceof TypeError)return good(errorResult(type,error));throw error_;}
   }
   if(a.tag!=='text')return fail('refuted','Text interface requires Text');const scalars=[...a.value];
   if(name==='length')return good({tag:'natural',value:BigInt(scalars.length)});
   if(name==='encodeUtf8')return good({tag:'bytes',value:[...new TextEncoder().encode(a.value)]});
   if(name==='concat'||name==='equal'){if(b.tag!=='text')return fail('refuted','Text binary interface requires two Text arguments');return good(name==='concat'?{tag:'text',value:a.value+b.value}:{tag:'boolean',value:a.value===b.value});}
   if(b.tag!=='natural')return fail('refuted','Text position requires Natural');
   if(name==='at')return good(option(nativeType('Core','Scalar'),b.value>=BigInt(scalars.length)?null:{tag:'scalar',value:scalars[Number(b.value)]}));
   if(name==='slice'){
    if(d.tag!=='natural')return fail('refuted','Text end position requires Natural');const type=nativeType('Core','Text'),error=nativeType('Text','RangeError');
    return good(b.value>d.value||d.value>BigInt(scalars.length)?errorResult(type,error):result(type,error,{tag:'text',value:scalars.slice(Number(b.value),Number(d.value)).join('')}));
   }
  }
  if(module.name==='Bytes'){
   if(a.tag!=='bytes')return fail('refuted','Bytes interface requires Bytes');
   if(name==='length')return good({tag:'natural',value:BigInt(a.value.length)});
   if(name==='concat'){if(b.tag!=='bytes')return fail('refuted','Bytes::concat requires two byte sequences');return good({tag:'bytes',value:[...a.value,...b.value]});}
   if(name==='at'){if(b.tag!=='natural')return fail('refuted','Bytes::at position requires Natural');return good(option(nativeType('Core','Byte'),b.value>=BigInt(a.value.length)?null:{tag:'byte',value:a.value[Number(b.value)]}));}
  }
  if(module.name==='List'){
   const list=name==='map'?b:name==='foldLeft'?d:a;if(list.tag!=='list')return fail('refuted','List interface requires a typed finite List');
   if(name==='length')return good({tag:'natural',value:BigInt(list.items.length)});
   if(name==='headOption')return good(option(list.elementType,list.items[0]??null));
   if(name==='first'||name==='tail')return list.items.length?good(name==='first'?list.items[0]:{tag:'list',elementType:list.elementType,items:list.items.slice(1)}):fail('refuted','The exact list is empty, violating the nonempty precondition','refutation');
   if(a.tag!=='callable')return fail('refuted','List callback requires its exact callable interface');
   if(name==='map'){
    if(a.parameterTypes.length!==1||a.parameterTypes[0]!==list.elementType)return fail('refuted','List::map callback parameter descriptor mismatch');
    const items:NativeValue[]=[];for(const value of list.items){const r=callback(a,[value]);if(r.status!=='established')return r;items.push(r.value!);}return good({tag:'list',elementType:a.resultType,items});
   }
   if(name==='foldLeft'){
    if(a.parameterTypes.length!==2||a.parameterTypes[0]!==nativeValueType(b)||a.parameterTypes[1]!==list.elementType||a.resultType!==nativeValueType(b))return fail('refuted','List::foldLeft callback accumulator or element descriptor mismatch');
    let accumulator=b;for(const value of list.items){const r=callback(a,[accumulator,value]);if(r.status!=='established')return r;accumulator=r.value!;}return good(accumulator);
   }
  }
  if(module.name==='FiniteSet'){
   if(name==='make'){
    if(a.tag!=='list'||b.tag!=='equality'||a.elementType!==b.reference.type)return fail('refuted','FiniteSet::make requires a List and matching equality descriptor');
    const admitted=equalityContract(b.reference);if('status' in admitted)return admitted;
    const items:NativeValue[]=[];for(const x of a.items){let present=false;for(const y of items){const e=equal(b.reference,x,y);if(typeof e!=='boolean')return e;if(e){present=true;break;}}if(!present)items.push(x);}return good({tag:'finite-set',elementType:a.elementType,items,equality:b.reference});
   }
   if(a.tag!=='finite-set')return fail('refuted','FiniteSet interface requires a finite set retaining its equality');const admitted=equalityContract(a.equality);if('status' in admitted)return admitted;
   if(name==='contains'){
    if(nativeValueType(b)!==a.elementType)return fail('refuted','FiniteSet membership descriptor mismatch');
    for(const x of a.items){const e=equal(a.equality,x,b);if(typeof e!=='boolean')return e;if(e)return good({tag:'boolean',value:true});}return good({tag:'boolean',value:false});
   }
   if(b.tag!=='finite-set'||a.elementType!==b.elementType||!nativeEqualityEqual(a.equality,b.equality))return fail('refuted','Finite sets have incompatible retained equality meanings');
   const items:NativeValue[]=[];for(const x of name==='union'?[...a.items,...b.items]:a.items){let found=false;for(const y of name==='union'?items:b.items){const e=equal(a.equality,x,y);if(typeof e!=='boolean')return e;if(e){found=true;break;}}if(name==='union'?!found:found)items.push(x);}return good({tag:'finite-set',elementType:a.elementType,items,equality:a.equality});
  }
  if(module.name==='FiniteMap'){
   if(a.tag!=='finite-map'||nativeValueType(b)!==a.keyType)return fail('refuted','FiniteMap interface requires a map and key under its exact descriptor');
   const admitted=equalityContract(a.equality);if('status' in admitted)return admitted;
   if(name==='insert'&&nativeValueType(d)!==a.valueType)return fail('refuted','FiniteMap insertion value descriptor mismatch');
   for(let i=0;i<a.entries.length;i++)for(let j=0;j<i;j++){const e=equal(a.equality,a.entries[i].key,a.entries[j].key);if(typeof e!=='boolean')return e;if(e)return fail('refuted','FiniteMap input contains duplicate equal keys');}
   let found=-1;for(let i=0;i<a.entries.length;i++){const e=equal(a.equality,a.entries[i].key,b);if(typeof e!=='boolean')return e;if(e){if(found>=0)return fail('refuted','FiniteMap input contains duplicate equal keys');found=i;}}
   if(name==='lookup')return good(option(a.valueType,found<0?null:a.entries[found].value));
   const entries=a.entries.map(entry=>({...entry}));if(name==='remove'){if(found>=0)entries.splice(found,1);}else if(name==='insert'){if(found>=0)entries[found]={key:a.entries[found].key,value:d};else entries.push({key:b,value:d});}
   return good({tag:'finite-map',keyType:a.keyType,valueType:a.valueType,entries,equality:a.equality});
  }
  return fail('unresolved','No native finite calculation is implemented for the selected standard interface');
 }catch(error){return error&&typeof error==='object'&&'nativeLimit' in error?fail('unresolved','Native finite calculation exhausted its declared resource limit'):fail('engine-failure',error instanceof Error?error.message:String(error));}
}
