#!/usr/bin/env node
/** Appendix J.8 command adapter. Provider labels are data, never host commands.
 * The CLI selects the explicit execution standard dependency set. Applications
 * that admit other provider or trust interfaces supply them through the native
 * runner API; this transport does not manufacture that authority from JSON.
 */
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {executionInterfaces} from '../src/lib/pollyaxis/execution-interfaces.ts';
import {observation,createSourceExecutionSession,parseSourceExecutionRequest,prepareSourceExecution,type SourceExecutionOutcome,type SourceExecutionSession} from '../src/lib/pollyaxis/runner.ts';
import {exactObject,parseStrictJson,WireCodecError} from '../src/lib/pollyaxis/value-codec.ts';
import {loadUnicode18} from '../src/lib/pollyaxis/unicode18.ts';
import {combineExecutionExitCodes,finalExecutionExitCode,type ExecutionExitCode} from './execution-status.ts';

// Native hosts may bind an independently admitted mathematical environment.
 // No command or request payload supplies this authority.
export async function runSourceCli(environment=executionInterfaces(),options:Parameters<typeof prepareSourceExecution>[3]={}):Promise<void>{
const args=process.argv.slice(2),sessionMode=args.includes('--session'),pretty=args.includes('--pretty'),paths=args.filter(arg=>!arg.startsWith('--'));
const usage='Usage: node --experimental-strip-types tools/run-source.ts REQUEST.json|- [--pretty] | --session';
const invalidArgs=args.some(arg=>arg.startsWith('--')&&!['--session','--pretty'].includes(arg))||sessionMode&&(paths.length>0||pretty)||!sessionMode&&paths.length!==1||new Set(args.filter(a=>a.startsWith('--'))).size!==args.filter(a=>a.startsWith('--')).length;
const emit=(value:unknown)=>process.stdout.write(JSON.stringify(value,null,pretty?2:undefined)+'\n');
let commandExitStatus:ExecutionExitCode=0;
const latestOutcomes=new Map<string,SourceExecutionOutcome>();
const recordExit=(code:ExecutionExitCode)=>{commandExitStatus=combineExecutionExitCodes(commandExitStatus,code);};
const failure=(error:unknown)=>{
 const status=error instanceof WireCodecError?(error.category==='unsupported'?'unresolved':'invalid'):'engine-failure',exitCode=status==='invalid'?2:status==='unresolved'?3:4;
 recordExit(exitCode);emit({schema:'pollyaxis.source-execution/1',status,exitCode,diagnostics:[],reason:error instanceof Error?error.message:String(error),...(error instanceof WireCodecError?{code:error.code,path:error.path}:{})});
};
const text=(value:unknown,path:string):string=>{if(typeof value!=='string'||!value.length)throw new WireCodecError('Expected nonempty scalar text',path);return value;};
function programme(input:unknown,withRequest:boolean):{sources:{id:string;source:string}[];request?:unknown} {
 const envelope=exactObject(input,withRequest?['schema','interfaces','sources','request']:['schema','interfaces','sources']);
 if(envelope.schema!=='pollyaxis.run-source/1'||envelope.interfaces!=='execution-standard/0.32.4')throw new WireCodecError('Unsupported programme or dependency profile','$','unsupported');
 if(!Array.isArray(envelope.sources))throw new WireCodecError('Programme sources must be an array','$.sources');
 const ids=new Set<string>(),sources=envelope.sources.map((input,index)=>{const item=exactObject(input,['id','source'],`$.sources[${index}]`),id=text(item.id,`$.sources[${index}].id`);if(ids.has(id))throw new WireCodecError('Duplicate source identity',`$.sources[${index}].id`);ids.add(id);if(typeof item.source!=='string')throw new WireCodecError('Source must be exact scalar text',`$.sources[${index}].source`);return {id,source:item.source};});
 return {sources,...(withRequest?{request:envelope.request}:{})};
}
function decode(bytes:Uint8Array):string {try{return new TextDecoder('utf-8',{fatal:true}).decode(bytes);}catch{throw new WireCodecError('Request bytes are not well-formed UTF-8');}}
async function* lines():AsyncGenerator<string> {
 const decoder=new TextDecoder('utf-8',{fatal:true});let buffer='';
 for await(const chunk of process.stdin){try{buffer+=decoder.decode(chunk as Uint8Array,{stream:true});}catch{throw new WireCodecError('Session bytes are not well-formed UTF-8');}let end:number;while((end=buffer.indexOf('\n'))>=0){const line=buffer.slice(0,end);buffer=buffer.slice(end+1);if(line.trim())yield line;}}
 try{buffer+=decoder.decode();}catch{throw new WireCodecError('Session ends inside a UTF-8 scalar');}if(buffer.trim())yield buffer;
}
const tables=()=>loadUnicode18(fileURLToPath(new URL('../src/lib/pollyaxis/unicode18-data/',import.meta.url)));
async function open(input:unknown):Promise<SourceExecutionSession> {
 const selected=programme(input,false),prepared=await prepareSourceExecution(selected.sources,tables(),environment,options);
 emit({schema:'pollyaxis.execution-session/1',status:'prepared',profile:prepared.profile,normativeSpecification:prepared.normativeSpecification,preparationStatus:prepared.status,sourceDigests:prepared.sourceDigests,interfaceDigests:prepared.interfaceDigests,entries:prepared.entries,diagnostics:prepared.diagnostics});
 return createSourceExecutionSession(prepared);
}
function recordOutcome(result:SourceExecutionOutcome):void {
 latestOutcomes.set(result.id,result);
 // Invalid commands and engine failures must remain visible even when a final
 // request history supersedes an earlier unsuccessful observation command.
 if(result.status==='invalid'||result.status==='engine-failure')recordExit(result.exitCode??4);
}
function outcome(result:SourceExecutionOutcome):void {emit(result);recordOutcome(result);}
async function protocol(existing?:SourceExecutionSession):Promise<void> {
 let session=existing,closed=false;const pending=new Set<Promise<void>>();
 const schedule=(run:Promise<SourceExecutionOutcome>)=>{const task=run.then(outcome).catch(failure);pending.add(task);void task.finally(()=>pending.delete(task));};
 const close=()=>{
  if(!session)return;
  const result=session.close();closed=true;emit({schema:'pollyaxis.execution-session/1',...result});
 };
 try{
  for await(const line of lines()){
   try{
    const input=parseStrictJson(line);if(!input||typeof input!=='object'||Array.isArray(input))throw new WireCodecError('Session command must be an object');
    const command=(input as Record<string,unknown>).command;
    if(command==='open'){const object=exactObject(input,['command','programme']);if(session)throw new WireCodecError('This session already has an immutable programme');session=await open(object.programme);continue;}
    if(!session)throw new WireCodecError('Open a programme before sending observation requests');
    if(command==='run'){const object=exactObject(input,['command','request']);schedule(session.run(parseSourceExecutionRequest(object.request)));}
    else if(command==='cancel'){
     const object=exactObject(input,'reason' in input?['command','id','reason']:['command','id']);if(object.reason!==undefined&&typeof object.reason!=='string')throw new WireCodecError('Cancellation reason must be text');
     emit({schema:'pollyaxis.execution-session/1',command:'cancel',...session.cancel(text(object.id,'$.id'),object.reason as string|undefined)});
    }else if(command==='observe'){
     const object=exactObject(input,'observation' in input?['command','id','observation']:'id' in input?['command','id']:['command']);
     if('observation' in object)schedule(session.requestObservation(text(object.id,'$.id'),observation(object.observation)));
     else emit({schema:'pollyaxis.execution-session/1',command:'observe',outcomes:session.observe(object.id===undefined?undefined:text(object.id,'$.id'))});
    }else if(command==='close'){exactObject(input,['command']);close();break;}
    else throw new WireCodecError('Unknown session command');
   }catch(error){failure(error);}
  }
 }finally{
  if(!closed)close();
  await Promise.allSettled(pending);
  if(session){const final=session.observe();emit({schema:'pollyaxis.execution-session/1',status:'final-observations',outcomes:final});for(const result of final)recordOutcome(result);}
 }
}

if(invalidArgs){emit({schema:'pollyaxis.source-execution/1',status:'invalid',exitCode:2,diagnostics:[],reason:usage});process.exitCode=2;}
else {
 try {
  if(sessionMode)await protocol();
  else {
   const path=paths[0],envelope=programme(parseStrictJson(decode(path==='-'?readFileSync(0):readFileSync(resolve(path)))),true);
   const request=parseSourceExecutionRequest(envelope.request),prepared=await prepareSourceExecution(envelope.sources,tables(),environment,options),session=createSourceExecutionSession(prepared);
   const result=await session.run(request);outcome(result);
   if(result.status==='continuing'){
    emit({schema:'pollyaxis.execution-session/1',status:'continuing',reason:'The admitted interaction remains available through session commands on standard input.'});
    await protocol(session);
   }
  }
 }catch(error){failure(error);}
 process.exitCode=finalExecutionExitCode(latestOutcomes.values(),commandExitStatus);
}
}
if(import.meta.main)await runSourceCli();
