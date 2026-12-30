/** Explicit Appendix J.6–J.8 execution dependencies.
 * The earlier source and mathematical interface profile remains unchanged.
 * Signatures describe types and effects; they do not grant provider, resource,
 * relationship lifecycle or commitment authority.
 */
import {resolveLockedInterface,snapshotInterfaces,lockInterfaces,standardInterfaces,standardOrigin,type InterfaceBinding,type InterfaceEnvironment,type ModuleInterface} from './interfaces.ts';
import {TYPE,atom,application,callable,kindFunction,rigid,termKey,type GenericParameter,type TypeTerm} from './types.ts';

export const EXECUTION_REVISION='0.32.4' as const;
export const executionOrigin=(module:string,name:string)=>`pollyaxis:${module}@${EXECUTION_REVISION}::${name}`;
export const executionType=(module:string,name:string,...arguments_:TypeTerm[]):TypeTerm=>arguments_.length?application(atom(executionOrigin(module,name),kindFunction(arguments_.map(()=>TYPE))),arguments_,TYPE):atom(executionOrigin(module,name));
export const executionDescriptor=(module:string,name:string,...arguments_:string[]):string=>`@${executionOrigin(module,name)}${arguments_.length?`<${arguments_.join(',')}>`:''}`;
const core=(name:string)=>atom(standardOrigin('Core',name));
const result=(value:TypeTerm,error:TypeTerm)=>application(atom(standardOrigin('Core','Result'),kindFunction([TYPE,TYPE])),[value,error],TYPE);
const data=(module:string,name:string,arity=0):InterfaceBinding=>({name,origin:executionOrigin(module,name),category:'type',kind:kindFunction(Array.from({length:arity},()=>TYPE)),generics:Array.from({length:arity},(_,i)=>({name:`T${i}`,origin:`${executionOrigin(module,name)}::T${i}`,kind:TYPE})),representation:'abstract',injective:true});

/** Selecting this dependency set is explicit. All descriptors are included in
 * its lock; an equal display name is never a substitute for an exact digest.
 */
export function executionInterfaces():InterfaceEnvironment {
 const base=standardInterfaces(),modules=base.modules.map(m=>({...m,bindings:[...m.bindings]}));
 const module=(name:string)=>{let selected=modules.find(m=>m.name===name);if(selected){selected.revision=EXECUTION_REVISION;return selected;}selected={name,origin:`pollyaxis:${name}`,revision:EXECUTION_REVISION,bindings:[]};modules.push(selected);return selected;};
 const addData=(m:ModuleInterface,names:string[],arity=0)=>{m.bindings.push(...names.map(name=>data(m.name,name,arity)));};
 const effect=(m:ModuleInterface,name:string)=>{const origin=executionOrigin(m.name,name);m.bindings.push({name,origin,category:'effect'});return origin;};
 const fn=(m:ModuleInterface,name:string,parameters:TypeTerm[],output:TypeTerm,generics:GenericParameter[]=[],effects:string[]=[])=>{
  const category=effects.length?'operation':'fn',origin=executionOrigin(m.name,name);
  m.bindings.push({name,origin,category,generics,type:callable(parameters,output,category,generics,effects,[{origin:`${origin}/contract`,mode:'latent',source:`specification:${EXECUTION_REVISION}:J:${m.name}.${name}`,start:0,end:0,bindings:generics.map(g=>g.origin)}])});
 };

 const relations=module('Relations');
 addData(relations,['Description','Bindings','Observations','QueryContract','QueryResult','Occurrence','Observation','CreationContract','CreationError'],1);
 const observeEffect=effect(relations,'ObservationEffect');
 for(const name of ['solve','observe']){
  const generics=[{name:'T',origin:`${executionOrigin('Relations',name)}::T`,kind:TYPE}],t=rigid(generics[0].origin),r=(name:string)=>executionType('Relations',name,t);
  fn(relations,name,name==='solve'?[r('Description'),r('Bindings'),r('Observations'),r('QueryContract')]:[r('Occurrence'),r('Observations'),r('QueryContract')],r(name==='solve'?'QueryResult':'Observation'),generics,name==='observe'?[observeEffect]:[]);
 }

 {
  const generics=[{name:'T',origin:executionOrigin('Relations','create')+'::T',kind:TYPE}];
  const t=rigid(generics[0].origin),r=(name:string)=>executionType('Relations',name,t);
  fn(relations,'create',[r('Description'),r('Bindings'),r('CreationContract')],
     result(r('Occurrence'),r('CreationError')),generics,[effect(relations,'CreationEffect')]);
 }

 const changes=module('Changes');addData(changes,['Contribution','Description','Configuration','Assessment','CommitOutcome']);
 const changeEffect=effect(changes,'ChangeEffect'),change=(name:string)=>executionType('Changes',name);
 fn(changes,'contribute',[change('Contribution')],change('Description'));
 fn(changes,'compose',[change('Description'),change('Description')],change('Description'));
 fn(changes,'assess',[change('Configuration'),change('Description'),change('Configuration')],change('Assessment'));
 fn(changes,'commit',[change('Assessment')],change('CommitOutcome'),[],[changeEffect]);

 const files=module('Files');addData(files,['Path','OpenMode','File','FileError','WriteReceipt']);
 const fileEffect=effect(files,'FileEffect'),f=(name:string)=>executionType('Files',name);
 fn(files,'open',[f('Path'),f('OpenMode')],result(f('File'),f('FileError')),[],[fileEffect]);
 fn(files,'read',[f('File'),core('Natural')],result(core('Bytes'),f('FileError')),[],[fileEffect]);
 fn(files,'write',[f('File'),core('Bytes')],result(f('WriteReceipt'),f('FileError')),[],[fileEffect]);
 fn(files,'close',[f('File')],result(core('Unit'),f('FileError')),[],[fileEffect]);

 const network=module('Network');addData(network,['Request','NetworkPolicy','NetworkOutcome']);
 const networkEffect=effect(network,'NetworkEffect'),n=(name:string)=>executionType('Network',name);
 fn(network,'request',[n('Request'),n('NetworkPolicy')],n('NetworkOutcome'),[],[networkEffect]);

 const consoleModule=module('Console');addData(consoleModule,['WriteReceipt','ConsoleError','ReadContract']);
 const consoleEffect=effect(consoleModule,'ConsoleEffect'),c=(name:string)=>executionType('Console',name);
 fn(consoleModule,'write',[core('Text')],result(c('WriteReceipt'),c('ConsoleError')),[],[consoleEffect]);
 fn(consoleModule,'read',[c('ReadContract')],result(core('Text'),c('ConsoleError')),[],[consoleEffect]);

 const errors=module('Errors');addData(errors,['ApplicationError']);
 fn(errors,'describe',[executionType('Errors','ApplicationError')],core('Text'));
 return lockInterfaces({...base,modules});
}

let canonicalExecution:InterfaceEnvironment|undefined;
/** Native execution dispatch must establish the complete selected publishing
 * interface, not just recognise a function's spelling or origin.
 */
export function executionInterfaceAuthority(origin:string,environment:InterfaceEnvironment):{module:ModuleInterface;binding:InterfaceBinding}|string {
 const canonical=canonicalExecution??=snapshotInterfaces(executionInterfaces());
 const declared=canonical.modules.some(module=>['Relations','Changes','Files','Network','Console','Errors'].includes(module.name)&&module.bindings.some(binding=>binding.origin===origin&&binding.origin===executionOrigin(module.name,binding.name)&&['fn','operation'].includes(binding.category)));
 if(!declared)return 'No native execution signature is admitted for this binding';
 return resolveLockedInterface(origin,environment,canonical);
}

export const executionTermDescriptor=(type:TypeTerm)=>termKey(type);
