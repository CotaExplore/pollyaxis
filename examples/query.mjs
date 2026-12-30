// Handbook host for the finite integer exercises. The Pollyaxis entry performs the query.
import {readFileSync} from 'node:fs'
import {join} from 'node:path'
import {pathToFileURL,fileURLToPath} from 'node:url'
const lib=fileURLToPath(new URL('../src/lib/pollyaxis/',import.meta.url))
const load=name=>import(pathToFileURL(join(lib,name+'.ts')))
const {loadUnicode18}=await load('unicode18')
const {prepareSourceExecution,runSourceExecution}=await load('runner')
const {executionInterfaces}=await load('execution-interfaces')
const {standardOrigin}=await load('interfaces')
const {sourceRelation}=await load('source-relations')
const {makeRelationDomain}=await load('relations')
const {bindRelationBindings,bindRelationDescription,bindRelationObservations,bindRelationQueryContract,createRelationRuntime,relationRuntimeHandle}=await load('relation-runtime')
const tables=loadUnicode18(join(lib,'unicode18-data'))
function take(r){if(r.status!=='established') throw Error(r.reason||r.status);return r.value}
const read=file=>readFileSync(file,'utf8')
const scope='module:Ask::query/signature', environment=executionInterfaces()
const ref=origin=>({origin,revision:'1',scope})
const integer='@'+standardOrigin('Core','Integer')
function int(n){if(!Number.isSafeInteger(n)) throw Error('Use a whole number');return {tag:'integer',value:BigInt(n)}}
async function ask(file){
 const q=JSON.parse(read(file))
 const input=[q.source,'query.plyx'].map(id=>({id,source:read(id)}))
 const p=await prepareSourceExecution(input,tables,environment,{relations:{consumerScopes:[scope]}})
 if(p.status!=='prepared') throw Error(JSON.stringify(p.diagnostics))
 const schema=take(sourceRelation(p.relations,q.relation))
 const runtime=createRelationRuntime({native:{environment,scope}})
 const domains={}
 for(const field of schema.fields){
  const [lo,hi]=q.domains[field.name]
  if(!Number.isSafeInteger(lo)||!Number.isSafeInteger(hi)||hi<lo||hi-lo>30)throw Error('Use 1 to 31 consecutive integers per field')
  domains[field.name]=take(makeRelationDomain(ref('range:'+field.name),integer,
   Array.from({length:hi-lo+1},(_,i)=>int(lo+i)),{consumerScopes:[scope],coverage:'complete'}))
 }
 const supplied=Object.fromEntries(Object.entries(q.given).map(([k,v])=>[k,int(v)]))
 const args=[bindRelationDescription(runtime,schema,integer),
  bindRelationBindings(runtime,schema,supplied,integer),
  bindRelationObservations(runtime,schema,q.show,integer),
  bindRelationQueryContract(runtime,schema,{scope:ref('exercise'),domains,claim:'complete'},integer)]
  .map(take).map(v=>({schema:'pollyaxis.typed-value/1',kind:'handle',type:v.type,handle:v.origin,origin:v.origin,scope:v.scope,observation:'Relations::'+relationRuntimeHandle(runtime,v).category}))
 const r=await runSourceExecution(p,{id:'handbook',profile:p.profile,normativeSpecification:p.normativeSpecification,sourceDigests:{...p.sourceDigests},interfaceDigests:{...p.interfaceDigests},arguments:args},{relations:runtime})
 if(r.status!=='completed')throw Error(r.reason||JSON.stringify(r.diagnostics))
 const result=r.observations.content
 console.log(result.outcome)
 for(const row of result.observations) console.log(q.show.map(k=>k+'='+row[k].decimal).join('  '))
}
try{if(process.argv.length!==3)throw Error('Supply one query JSON file');await ask(process.argv[2])}
catch(e){console.error(e.message);process.exitCode=1}
