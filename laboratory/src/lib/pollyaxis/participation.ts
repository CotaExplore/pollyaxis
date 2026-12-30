/** I.3. An exact, finite description of a possibly infinite participation
 * map. Indices are local to an owner. There is no enumeration threshold. */
import type {NativeValue} from './interfaces.ts';
import type {RuntimeOccurrence,RuntimeParticipation} from './execution.ts';

export type ParticipationRun = {
  first:bigint; past:bigint|null; role:string; slope:bigint; offset:bigint;
};
type Extent = Pick<RuntimeOccurrence,'participation'|'participationStatus'|'participationDescription'>;
const format = 'pollyaxis.affine-participation/1';
const decimal = (s:unknown):s is string => typeof s==='string' && /^(0|-?[1-9][0-9]*)$/u.test(s);

/** Canonical decimal strings keep the entire description wire-safe. Sorted
 * disjoint half-open intervals make the index-to-target map single valued.
 * Equal endpoints denote an empty interval. Only the last run can be open. */
export function participationRuns(value?:NativeValue):ParticipationRun[]|undefined {
  if(value?.tag!=='text')return;
  try{
    const doc:unknown=JSON.parse(value.value);
    if(!Array.isArray(doc)||doc.length!==2||doc[0]!==format||!Array.isArray(doc[1])||
       JSON.stringify(doc)!==value.value)return;
    const runs:ParticipationRun[]=[];
    let lower:bigint|null=0n;
    for(const row of doc[1]){
      if(!Array.isArray(row)||row.length!==5||lower===null)return;
      const [lo,hi,role,a,b]=row;
      if(!decimal(lo)||(hi!==null&&!decimal(hi))||typeof role!=='string'||!role||
         !decimal(a)||!decimal(b))return;
      const first=BigInt(lo),past=hi===null?null:BigInt(hi);
      if(first<lower||(past!==null&&first>past))return;
      runs.push({first,past,role,slope:BigInt(a),offset:BigInt(b)});
      lower=past;
    }
    return runs;
  }catch{return;}
}
export function symbolicParticipation(runs:readonly ParticipationRun[]){
  const rows=runs.map(r=>[String(r.first),r.past===null?null:String(r.past),r.role,String(r.slope),String(r.offset)]);
  const description={tag:'text' as const,value:JSON.stringify([format,rows])};
  if(!participationRuns(description))throw new TypeError('Malformed or overlapping affine participation intervals');
  return {participation:[],participationStatus:'symbolic' as const,participationDescription:description};
}
export type ParticipationFacts={
  determined:boolean;hasParticipants:boolean|'unresolved';cardinality:`${bigint}`|'infinite'|'unresolved';
  /** Lower bound from the identified rows, or the exact count for a closed map. */
  known:`${bigint}`|'infinite';roles:readonly string[];
};
function checkedRuns(o:Extent){
  const runs=participationRuns(o.participationDescription);
  if(!runs||o.participation.length)throw new TypeError('Expected one complete symbolic map without additional rows');
  return runs;
}
/** Applied to a formation-checked projection. No inference from activity,
 * existence or the assignment relation. */
export function participationFacts(o:Extent):ParticipationFacts{
  let known:bigint|'infinite'=BigInt(o.participation.length);
  const roles=new Set(o.participation.map(p=>p.role));
  if(o.participationStatus==='symbolic'){
    for(const r of checkedRuns(o)){
      if(r.past===r.first)continue;
      roles.add(r.role);
      if(r.past===null){known='infinite';break;}
      known+=r.past-r.first;
    }
  }
  const determined=o.participationStatus!=='unresolved';
  const count=known==='infinite'?known:`${known}` as const;
  return {determined,known:count,roles:[...roles],cardinality:determined?count:'unresolved',
    hasParticipants:known!==0n?true:determined?false:'unresolved'};
}
export function participationAt(o:Extent,index:string):RuntimeParticipation|'absent'|'unresolved'{
  if(o.participationStatus==='symbolic'){
    const runs=checkedRuns(o);
    if(!decimal(index))return 'absent';
    const i=BigInt(index),r=runs.find(r=>r.first<=i&&(r.past===null||i<r.past));
    return r?{index,role:r.role,target:{tag:'integer',value:r.slope*i+r.offset}}:'absent';
  }
  return o.participation.find(p=>p.index===index)??(o.participationStatus==='unresolved'?'unresolved':'absent');
}
/** Integer target multiplicity, counting indices, including constant runs. */
export function integerMultiplicity(o:Extent,target:bigint,role?:string):bigint|'infinite'|'unresolved'{
  if(o.participationStatus==='unresolved')return 'unresolved';
  if(o.participationStatus!=='symbolic')return BigInt(o.participation.filter(p=>
    (role===undefined||p.role===role)&&'tag' in p.target&&p.target.tag==='integer'&&p.target.value===target).length);
  let count=0n;
  for(const {first,past,role:name,slope,offset} of checkedRuns(o)){
    if(role!==undefined&&role!==name)continue;
    const d=target-offset;
    if(slope===0n){
      if(d!==0n)continue;
      if(past===null)return 'infinite';
      count+=past-first;
    }else if(d%slope===0n&&d/slope>=first&&(past===null||d/slope<past))count++;
  }
  return count;
}
