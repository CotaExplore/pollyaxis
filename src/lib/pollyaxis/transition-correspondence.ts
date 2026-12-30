/** 15.8.2 and I.11: verification of an explicitly supplied finite interpretation.
 * This is a verifier of the stated finite model, not an execution representation,
 * a provider admission mechanism or a universal contextual equivalence theorem.
 * Every visible edge denotes one complete collective commitment. Private
 * preparation must leave its interpreted configuration and observations intact.
 */
export type TransitionEvent={occurrence:string;interface:string;subject:string;payload:unknown};
export type TransitionBundle={description:unknown;events:readonly TransitionEvent[];precedes:readonly (readonly [string,string])[];boundary?:readonly TransitionEvent[]};
export type ModelEdge={start:string;end:string;bundle:TransitionBundle|null};
export type FiniteTransitionModel={views:Readonly<Record<string,unknown>>;initial:readonly string[];edges:readonly ModelEdge[];complete:boolean;scope:string};
export type TransitionVerification={status:'established'|'refuted'|'unresolved'|'invalid'|'engine-failure';reason?:string;value?:Readonly<Record<string,unknown>>};
class ModelInvalid extends Error {}
const fail=(message:string):never=>{throw new ModelInvalid(message);};
const name=(value:unknown):value is string=>typeof value==='string'&&value.length>0;
const plain=(value:unknown):value is Record<string,unknown>=>!!value&&typeof value==='object'&&!Array.isArray(value)&&(Object.getPrototypeOf(value)===Object.prototype||Object.getPrototypeOf(value)===null);
const lexical=(a:string,b:string)=>a<b?-1:a>b?1:0;

/** Distinct host representations cannot collapse by JSON number conversion,
 * discarded undefined fields, special object prototypes or object key order.
 */
function dataKeys(value:object):string[] {
 const keys=Object.keys(value);
 const array=Array.isArray(value);
 if(Reflect.ownKeys(value).length!==keys.length+(array?1:0)
    ||array&&(Object.getPrototypeOf(value)!==Array.prototype||keys.length!==value.length||keys.some((key,i)=>key!==String(i)))
    ||keys.some(key=>!Object.hasOwn(Object.getOwnPropertyDescriptor(value,key)!,'value')))
  fail('Observation requires dense native arrays and explicit, enumerable string data fields');
 return keys;
}
// The model containers must be data too. Otherwise even the private/commit
// distinction or an event payload could change between validation and use.
function dataRecord(value:unknown):value is Record<string,unknown> {
 if(!plain(value))return false;
 dataKeys(value);return true;
}
function canonical(value:unknown,active=new Set<object>()):string {
 if(value===null)return 'null';
 if(typeof value==='string')return `string:${JSON.stringify(value)}`;
 if(typeof value==='boolean')return value?'boolean:true':'boolean:false';
 if(typeof value==='bigint')return `bigint:${value}`;
 if(typeof value==='number'){if(!Number.isFinite(value))fail('Nonfinite observation payload');return `number:${Object.is(value,-0)?'-0':value}`;}
 if(!Array.isArray(value)&&!plain(value))return fail('Unsupported observation payload representation');
 if(active.has(value))return fail('Cyclic observation payload');
 const keys=dataKeys(value);active.add(value);
 const result=Array.isArray(value)?`array:[${value.map(v=>canonical(v,active)).join(',')}]`:`object:{${keys.sort(lexical).map(key=>`${JSON.stringify(key)}:${canonical(value[key],active)}`).join(',')}}`;
 active.delete(value);return result;
}

/** Array order is not event order. Only the acyclic declared precedence and its
 * transitive consequences are part of the observed causal relationship.
 */
export function transitionBundleKey(bundle:TransitionBundle):string {
 if(!dataRecord(bundle)||bundle.description===null||bundle.description===undefined||!Array.isArray(bundle.events)||!Array.isArray(bundle.precedes)||bundle.boundary!==undefined&&!Array.isArray(bundle.boundary))return fail('Complete transition description, events or precedence absent');
 dataKeys(bundle.events);dataKeys(bundle.precedes);if(bundle.boundary)dataKeys(bundle.boundary);
 const ids=new Set<string>();
 for(const event of [...bundle.events,...(bundle.boundary??[])]){if(!dataRecord(event)||!name(event.occurrence)||!name(event.interface)||!name(event.subject)||ids.has(event.occurrence))fail('Duplicate or unformed event occurrence, interface or subject');ids.add(event.occurrence);canonical(event.payload);}
 const relation=new Map<string,Set<string>>([...ids].map(id=>[id,new Set()]));
 for(const pair of bundle.precedes){if(!Array.isArray(pair)||pair.length!==2)fail('Expected a causal pair');dataKeys(pair);if(!ids.has(pair[0])||!ids.has(pair[1]))fail('Causal edge is outside the observed event extent');relation.get(pair[0])!.add(pair[1]);}
 for(const through of ids)for(const from of ids)if(relation.get(from)!.has(through))for(const to of relation.get(through)!)relation.get(from)!.add(to);
 if([...ids].some(id=>relation.get(id)!.has(id)))fail('Cyclic strict event precedence');
 const edges=[...relation].flatMap(([from,ends])=>[...ends].map(to=>[from,to])).sort((a,b)=>lexical(JSON.stringify(a),JSON.stringify(b)));
 const events=(values:readonly TransitionEvent[])=>[...values].sort((a,b)=>lexical(a.occurrence,b.occurrence)).map(e=>({occurrence:e.occurrence,interface:e.interface,subject:e.subject,payload:e.payload}));
 return canonical({description:bundle.description,events:events(bundle.events),boundary:events(bundle.boundary??[]),precedes:edges});
}

type ModelIndex={model:FiniteTransitionModel;outgoing:Map<string,ModelEdge[]>;keys:Map<ModelEdge,string>};
function validate(model:FiniteTransitionModel,semantic=false):ModelIndex {
 if(!dataRecord(model)||!plain(model.views)||!name(model.scope)||typeof model.complete!=='boolean'||!Array.isArray(model.initial)||!Array.isArray(model.edges))return fail('Model scope, state extent or coverage absent');
 dataKeys(model.initial);dataKeys(model.edges);
 const states=dataKeys(model.views);if(states.some(id=>!name(id)))fail('Unformed state identity');
 if(!model.initial.length||new Set(model.initial).size!==model.initial.length||model.initial.some(id=>!name(id)||!Object.hasOwn(model.views,id)))fail('Invalid initial state extent');
 for(const value of Object.values(model.views))canonical(value);
 const outgoing=new Map<string,ModelEdge[]>(states.map(id=>[id,[]])),keys=new Map<ModelEdge,string>();
 for(const edge of model.edges){if(!dataRecord(edge)||!name(edge.start)||!name(edge.end)||!outgoing.has(edge.start)||!outgoing.has(edge.end))fail('Transition endpoint outside model');if(edge.bundle===null){if(semantic)fail('Semantic model contains a private implementation step');}else keys.set(edge,transitionBundleKey(edge.bundle));outgoing.get(edge.start)!.push(edge);}
 return {model,outgoing,keys};
}
function reachable(index:ModelIndex):{states:Set<string>;parents:Map<string,ModelEdge|null>} {
 const states=new Set(index.model.initial),parents=new Map<string,ModelEdge|null>(index.model.initial.map(id=>[id,null])),todo=[...states].sort(lexical);
 for(let i=0;i<todo.length;i++)for(const edge of index.outgoing.get(todo[i])!)if(!states.has(edge.end)){states.add(edge.end);todo.push(edge.end);parents.set(edge.end,edge);}
 return {states,parents};
}
const result=(status:TransitionVerification['status'],reason?:string,value?:Record<string,unknown>):TransitionVerification=>({status,...(reason?{reason}:{}),...(value?{value}:{})});
const caught=(error:unknown):TransitionVerification=>result(error instanceof ModelInvalid?'invalid':'engine-failure',String(error));

/** Normal execution requires inclusion in permitted complete changes. Complete
 * analysis additionally requires every admitted outgoing change from every
 * reachable representation after finitely many private preparation steps.
 * Neither claim establishes completion of an observation request.
 */
export function verifyTransitionCorrespondence(semantic:FiniteTransitionModel,implementation:FiniteTransitionModel,image:Readonly<Record<string,string>>,claim:'normal'|'complete'='normal'):TransitionVerification {
 try {
  if(!['normal','complete'].includes(claim)||!plain(image))fail('Invalid correspondence claim or interpretation map');
  dataKeys(image);
  const meaning=validate(semantic,true),storage=validate(implementation);
  if(semantic.scope!==implementation.scope)fail('Observation profile mismatch');
  if(!semantic.complete||!implementation.complete)return result('unresolved','Complete finite model coverage required');
  const {states,parents}=reachable(storage);
  for(const state of states)if(!Object.hasOwn(image,state)||!name(image[state])||!Object.hasOwn(semantic.views,image[state]))fail('Interpretation map omits a reachable state or names an unknown target');
  for(const state of implementation.initial)if(!semantic.initial.includes(image[state]))return result('refuted','Initialisation mismatch',{state});
  if(claim==='complete'&&new Set(implementation.initial.map(state=>image[state])).size!==semantic.initial.length)return result('refuted','Complete analysis omits an admitted initial configuration');
  const abstract=new Set(semantic.edges.map(edge=>canonical([edge.start,meaning.keys.get(edge),edge.end])));
  const witness=(state:string)=>{const path:{start:string;end:string;kind:'private'|'commit'}[]=[];for(let edge=parents.get(state);edge;edge=parents.get(edge.start))path.push({start:edge.start,end:edge.end,kind:edge.bundle===null?'private':'commit'});return path.reverse();};
  for(const state of [...states].sort(lexical)){
   if(canonical(implementation.views[state])!==canonical(semantic.views[image[state]]))return result('refuted','Observable configuration or scoped metadata mismatch',{state,path:witness(state)});
   for(const edge of storage.outgoing.get(state)!){
    if(edge.bundle===null){if(image[state]!==image[edge.end])return result('refuted','Private preparation changes the interpreted configuration',{edge:[state,edge.end],path:witness(state)});}
    else if(!abstract.has(canonical([image[state],storage.keys.get(edge),image[edge.end]])))return result('refuted','No matching complete semantic commitment',{edge:[state,edge.end],bundle:edge.bundle,path:witness(state)});
   }
  }
  if(claim==='complete')for(const state of [...states].sort(lexical)){
   const privateStates=new Set([state]),todo=[state];
   for(let i=0;i<todo.length;i++)for(const edge of storage.outgoing.get(todo[i])!)if(edge.bundle===null&&!privateStates.has(edge.end)){privateStates.add(edge.end);todo.push(edge.end);}
   const realised=new Set([...privateStates].flatMap(s=>storage.outgoing.get(s)!.filter(edge=>edge.bundle!==null).map(edge=>canonical([storage.keys.get(edge),image[edge.end]]))));
   const missing=meaning.outgoing.get(image[state])!.filter(edge=>!realised.has(canonical([meaning.keys.get(edge),edge.end])));
   if(missing.length)return result('refuted','Complete continuation coverage missing',{state,missing:missing.length,path:witness(state)});
  }
  return result('established',undefined,{claim,reachableRepresentations:states.size,checkedEdges:[...states].reduce((count,state)=>count+storage.outgoing.get(state)!.length,0),scope:semantic.scope,completionChecked:false});
 }catch(error){return caught(error);}
}

/** Check the separately requested all-maximal-paths completion property in the
 * supplied finite model, without adding a fairness assumption or stopping
 * other requests. A constructive rank witnesses every established result.
 */
export function verifyFiniteCompletion(model:FiniteTransitionModel,completed:readonly string[]):TransitionVerification {
 try {
  const index=validate(model);
  if(!Array.isArray(completed))fail('Expected a completion extent');
  dataKeys(completed);
  if(new Set(completed).size!==completed.length||completed.some(state=>!name(state)||!Object.hasOwn(model.views,state)))fail('Completion extent outside the model');
  if(!model.complete)return result('unresolved','Incomplete transition coverage');
  const done=new Set(completed),pending=new Set(model.initial.filter(state=>!done.has(state))),todo=[...pending];
  for(let i=0;i<todo.length;i++)for(const edge of index.outgoing.get(todo[i])!)if(!done.has(edge.end)&&!pending.has(edge.end)){pending.add(edge.end);todo.push(edge.end);}
  for(const state of [...pending].sort(lexical))if(!index.outgoing.get(state)!.length)return result('refuted','Pending dead end violates requested completion',{state});
  // Sink removal supplies a rank iff the pending finite directed graph is acyclic.
  const ranks=new Map(completed.map(state=>[state,0])),remaining=new Set(pending);
  while(remaining.size){const ready=[...remaining].filter(state=>index.outgoing.get(state)!.every(edge=>ranks.has(edge.end)));
   if(!ready.length){
    const positions=new Map<string,number>(),path:string[]=[];let state=[...remaining].sort(lexical)[0];
    while(!positions.has(state)){positions.set(state,path.length);path.push(state);state=index.outgoing.get(state)!.find(edge=>remaining.has(edge.end))!.end;}
    return result('refuted','Infinite pending path violates requested completion',{cycle:[...path.slice(positions.get(state)),state]});
   }
   for(const state of ready){ranks.set(state,1+Math.max(...index.outgoing.get(state)!.map(edge=>ranks.get(edge.end)!)));remaining.delete(state);}
  }
  return result('established',undefined,{claim:'all-maximal',rank:Object.fromEntries([...ranks].filter(([state])=>pending.has(state)||done.has(state)).sort(([a],[b])=>lexical(a,b))),fairnessAssumed:false});
 }catch(error){return caught(error);}
}

/** Stronger sufficient test for a complete representation. In addition to
 * matching all choices, every private run must be finite. This rules out
 * silent divergence without assuming fairness. It does not demand that the
 * semantic system itself terminate or that a particular request complete. */
export function verifyProductiveCorrespondence(semantic:FiniteTransitionModel,implementation:FiniteTransitionModel,
 image:Readonly<Record<string,string>>):TransitionVerification {
 try {
  const matched=verifyTransitionCorrespondence(semantic,implementation,image,'complete');
  if(matched.status!=='established')return matched;
  const index=validate(implementation),{states}=reachable(index);
  const incoming=new Map<string,string[]>(),count=new Map<string,number>();
  for(const s of states)incoming.set(s,[]);
  const rank=new Map<string,number>(),queue:string[]=[];
  for(const s of states){
   const silent=index.outgoing.get(s)!.filter(e=>e.bundle===null);
   for(const e of silent)incoming.get(e.end)!.push(s);
   count.set(s,silent.length);
   if(!silent.length){rank.set(s,0);queue.push(s);}
  }
  for(let i=0;i<queue.length;i++){
   const t=queue[i];
   for(const s of incoming.get(t)!){
    rank.set(s,Math.max(rank.get(s)??0,1+rank.get(t)!));
    count.set(s,count.get(s)!-1);
    if(count.get(s)===0)queue.push(s);
   }
  }
  if(queue.length!==states.size){
   const pending=[...states].filter(s=>count.get(s)!>0),at=new Map<string,number>(),path:string[]=[];
   let s=pending[0];
   while(!at.has(s)){
    at.set(s,path.length);path.push(s);
    s=index.outgoing.get(s)!.find(e=>e.bundle===null&&count.get(e.end)!>0)!.end;
   }
   return result('refuted','A reachable private cycle violates the finite-preparation premise',{cycle:[...path.slice(at.get(s)),s]});
  }
  return result('established',undefined,{...matched.value,claim:'complete-with-finite-preparation',
   privateRank:Object.fromEntries(rank),fairnessAssumed:false,universalContextualEquivalence:false});
 }catch(error){return caught(error);}
}
