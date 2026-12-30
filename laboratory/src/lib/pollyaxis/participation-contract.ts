/** One selectable family of I.3/I.4 contracts. A policy requires a separate
 * admitted checker. It changes no default authority or source vocabulary. */
import {isDeepStrictEqual as same} from 'node:util';
import {executionDigest,executionEstablished,executionFailure,executionFreeze,executionReferenceKey as key,
  validExecutionReference,type RuntimeOccurrence,type ExecutionChecker,type ExecutionLawDescription,
  type ChangeContribution} from './execution.ts';
import {executionOrigin,EXECUTION_REVISION} from './execution-interfaces.ts';
import type {NativeReference} from './interfaces.ts';
import {participationFacts} from './participation.ts';

type Action='change'|'suspend'|'reactivate'|'terminate';
type Phase='active'|'idle'|'suspended'|'ended';
export type MembershipPolicy={
  kind:NativeReference;authority:NativeReference;checker:NativeReference;
  roles:readonly string[];minimum:bigint;maximum?:bigint;
  operations:Partial<Record<Action,NativeReference>>;
  /** Conservation applies only to edits, including joint edits. */
  conserveOccupied:boolean;
  observable:readonly Phase[];
  creation?:{condition:NativeReference;initial:readonly Exclude<Phase,'ended'>[]};
};
const reject=(why:string)=>executionFailure<boolean>('refuted',why,'participation');
const unknown=(why:string)=>executionFailure<boolean>('unresolved',why,'participation');
const pass=()=>executionEstablished(true);
const text=(value:string)=>({tag:'text' as const,value});
const phases:Phase[]=['active','idle','suspended','ended'];
const actions:Action[]=['change','suspend','reactivate','terminate'];
const editable=(o:RuntimeOccurrence)=>o.exists&&(o.activity==='active'||o.activity==='idle');
const suspended=(o:RuntimeOccurrence)=>o.exists&&o.activity==='suspended';
const occupied=(o:RuntimeOccurrence)=>Number(o.exists&&o.activity==='active'&&participationFacts(o).hasParticipants===true);

export function membershipContribution(id:string,operation:NativeReference,old:RuntimeOccurrence,next:RuntimeOccurrence):ChangeContribution{
  return {occurrence:id,operation,arguments:[key(old.reference),key(old.kind),executionDigest(old),executionDigest(next)].map(text),resourceUses:[]};
}
export function membershipContract(input:MembershipPolicy){
  const p=executionFreeze(input),scope=p.authority.scope;
  const create={origin:executionOrigin('Relations','create'),revision:EXECUTION_REVISION,scope};
  const observe={origin:executionOrigin('Relations','observe'),revision:EXECUTION_REVISION,scope};
  const ops=Object.entries(p.operations) as [Action,NativeReference][];
  const refs=[p.authority,p.checker,...ops.map(([,r])=>r),...(p.creation?[p.creation.condition]:[])];
  if(!validExecutionReference(p.kind)||refs.some(r=>!validExecutionReference(r)||r.scope!==scope)||
     new Set([...refs,create,observe].map(key)).size!==refs.length+2||
     ops.some(([name])=>!actions.includes(name))||p.roles.some(r=>typeof r!=='string'||!r)||
     typeof p.minimum!=='bigint'||p.minimum<0n||typeof p.conserveOccupied!=='boolean'||
     p.maximum!==undefined&&(typeof p.maximum!=='bigint'||p.maximum<p.minimum)||
     p.observable.some(v=>!phases.includes(v))||p.creation?.initial.some(v=>!phases.slice(0,3).includes(v)))
    throw new TypeError('Invalid membership policy, bounds or operation references');
  const sourceDigest=executionDigest(['membership/1',p]);
  const description:ExecutionLawDescription=executionFreeze({reference:p.authority,checker:p.checker,
    purpose:'continuity',consumerScopes:[scope],sourceDigest,statement:{tag:'atom',origin:'membership:'+sourceDigest}});
  function valid(o:RuntimeOccurrence){
    if(!same(o.kind,p.kind)||!phases.includes(o.activity as Phase)||o.exists===(o.activity==='ended'))
      return reject('Kind, existence or activity outside the chosen interpretation');
    const facts=participationFacts(o);
    if(facts.roles.some(role=>!p.roles.includes(role)))return reject('Unknown role');
    const max=o.exists?p.maximum:0n;
    if(max!==undefined&&(facts.known==='infinite'||BigInt(facts.known)>max))return reject('Too many participations');
    if(!facts.determined)return unknown('Incomplete extent cannot establish a complete edit');
    if(o.exists&&facts.known!=='infinite'&&BigInt(facts.known)<p.minimum)return reject('Lower bound violated');
    return pass();
  }
  const evaluate:ExecutionChecker['evaluate']=(c,law,consumer)=>{
    if(consumer.scope!==scope||law.key!==executionDigest(description)||!c.before.data.conditions.some(r=>same(r,p.authority)))
      return unknown('This complete change lacks the selected membership law');
    const start=c.before.data,end=c.after,[d]=c.description;
    if(!d)return reject('Missing operation');
    const before=new Map(start.occurrences.map(o=>[key(o.reference),o]));
    if(same(d.operation,observe)||same(d.operation,create)){
      const birth=same(d.operation,create),event=end.observations.events.at(-1);
      const owner=birth?end.occurrences.at(-1):event&&before.get(key(event.subject));
      if(!owner||!same(owner.kind,p.kind)||c.description.length!==1)return reject('Wrong observed or created occurrence');
      const expected={occurrence:d.occurrence,operation:d.operation,arguments:birth?d.arguments:[],resourceUses:[],
        ...(birth?{creates:[owner.reference]}:{})};
      if(!same(d,expected))return reject('Unexpected contribution or effect');
      if(birth){
        if(!p.creation||!owner.exists||!p.creation.initial.some(a=>a===owner.activity)||d.arguments.length!==3||
           !same(owner.conditions,[p.creation.condition]))return reject('Creation not admitted by this policy');
        const formed=valid(owner);
        if(formed.status!=='established')return formed;
      }else{
        if(!p.observable.some(a=>a===owner.activity))return unknown('This activity has no admitted observation');
        // A partial projection may be observed as partial. It cannot justify an edit.
        const check=valid(owner);
        if(check.status==='refuted')return check;
      }
      const receipt={occurrence:d.occurrence,interface:d.operation,subject:owner.reference,payload:text(executionDigest(owner))};
      const full={...start,occurrences:birth?[...start.occurrences,owner]:start.occurrences,
        observations:{...start.observations,events:[...start.observations.events,receipt]}};
      return same(full,end)?pass():reject('Observation or creation carries a different effect');
    }
    if(c.identities.length||!same(c.afterKnownOrigins,c.before.knownOrigins)||
       !same({...start,occurrences:[]},{...end,occurrences:[]})||end.occurrences.length!==before.size)
      return reject('The edit changes an unrelated projection or identity');
    const after=new Map(end.occurrences.map(o=>[key(o.reference),o]));
    const edited=new Set<string>();
    let balance=0,incomplete=false;
    for(const part of c.description){
      const owner=part.arguments[0],action=ops.find(([,r])=>same(part.operation,r))?.[0];
      if(!action||owner?.tag!=='text'||edited.has(owner.value))return reject('Missing operation or repeated owner');
      const from=before.get(owner.value),to=after.get(owner.value);
      if(!from||!to||!same(part,membershipContribution(part.occurrence,part.operation,from,to)))
        return reject('The contribution does not identify the proposed change');
      for(const o of [from,to]){
        const state=valid(o);
        if(state.status==='unresolved')incomplete=true;
        else if(state.status!=='established')return state;
      }
      if(!from.exists||!same(from.reference,to.reference)||
         !(action==='change'?editable(from)&&editable(to):
           action==='suspend'?editable(from)&&suspended(to):
           action==='reactivate'?suspended(from)&&editable(to):!to.exists))
        return reject('The selected operation does not permit these endpoints');
      // Only existence, activity and the participation map may vary.
      const fixed=(o:RuntimeOccurrence)=>({...o,exists:null,activity:null,participation:null,
        participationStatus:null,participationDescription:null});
      if(!same(fixed(from),fixed(to)))return reject('An owned term, condition or independent state changed');
      balance+=occupied(to)-occupied(from);
      edited.add(owner.value);
    }
    for(const [id,o] of before)if(!edited.has(id)&&!same(o,after.get(id)))return reject('Undeclared edit');
    // Unknown participation cannot hide a separately decisive violation.
    if(incomplete)return unknown('A complete edit requires determined participation');
    if(p.conserveOccupied&&balance!==0)return reject('Complete occupied count changed');
    return pass();
  };
  return {description,evaluate,valid};
}
