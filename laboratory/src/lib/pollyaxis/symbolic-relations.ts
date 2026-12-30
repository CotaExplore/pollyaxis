/** Appendix I.5. Finite unions of correlated affine images over Z. The small
 * witness list is for inspection only. The image, including its parameter
 * sharing, is the complete answer when the coverage flag is set. */
import {integerFibre} from './integer-fibres.ts';
import {checkedIntegerModel} from './source-relations.ts';
import {relationDigest,relationFreeze,type RelationContext,type RelationQuery,type RelationSchema,
 type RelationProcedures,type RelationObligation,type RelationQueryResult,type RelationWitness} from './relations.ts';
import type {NativeValue} from './interfaces.ts';

type Image={base:string[];directions:string[][]};
export type IntegerCoverage={
 method:'integer-affine/1';scopeDigest:string;fields:string[];requested:readonly string[];
 complete:boolean;images:Image[];observationsAreSamples:true;
};
const integer=(value:bigint):NativeValue=>({tag:'integer',value});
const numberOf=(v:NativeValue)=>{
 if(v.tag!=='integer'||typeof v.value!=='bigint')throw new TypeError('Expected an exact integer');
 return v.value;
};
const different=(a:bigint[],b:bigint[])=>a.some((v,i)=>v!==b[i]);

export function solveIntegerQuery(schema:RelationSchema,q:RelationQuery,context:RelationContext,
 procedures:RelationProcedures,maxAssignments:number,maxResults:number):RelationQueryResult {
 const fields=schema.fields.map(f=>f.name),requested=q.observations;
 const domains=fields.map(field=>({field,key:q.domains[field].key,coverage:q.domains[field].coverage}));
 const completeDomains=domains.every(d=>d.coverage==='complete');
 const witnesses:RelationWitness[]=[],observations:RelationWitness['observation'][]=[];
 const obligations:RelationObligation[]=[],images:Image[]=[];
 const scopeDigest=relationDigest([schema.key,q.scope,domains,q.supplied,requested,q.claim,context.native.scope]);
 let candidates=1n,examined=0,satisfying=0,failed=false,truncated=false;
 const residual=(role:string,reason:string)=>obligations.push({role,status:'unresolved',reason});
 const choices=fields.map(field=>{
  const d=q.domains[field],bound=Object.hasOwn(q.supplied!,field)?numberOfOrUndefined(q.supplied![field]):undefined;
  if(d.tag==='integer-coset'){
   if(bound===undefined)return [{offset:d.residue,stride:d.step}];
   return (bound-d.residue)%d.step===0n ? [{offset:bound,stride:0n}] : [];
  }
  if(d.values.some(v=>v.tag!=='integer'))return [];
  const values=[...new Set(d.values.map(numberOf))];
  return values.filter(v=>bound===undefined||v===bound).map(offset=>({offset,stride:0n}));
 });
 for(const list of choices)candidates*=BigInt(list.length);
 if(!completeDomains)residual('domain-coverage','A finite component is only a partial sample');
 function finish(status:RelationQueryResult['status'],outcome:RelationQueryResult['outcome'],reason?:string):RelationQueryResult{
  const remaining=candidates-BigInt(examined),exhaustive=!failed&&remaining===0n;
  if(remaining>0n)residual('search-coverage',String(remaining)+' symbolic branches remain');
  if(truncated)residual('representation-coverage','Result budget cannot retain every required image or witness');
  const complete=exhaustive&&completeDomains&&!truncated;
  return relationFreeze({status,outcome,claim:q.claim,target:schema.key,witnesses,observations,obligations,
   ...(reason?{reason}:{}),symbolic:{method:'integer-affine/1',scopeDigest,fields,requested,complete,images,observationsAreSamples:true},
   search:{target:schema.key,configuration:q.scope,domains,unit:'integer-fibres',candidates:String(candidates),
    examined,satisfying,exhaustive,completeDomains,observationEqualityComplete:!failed,residualCandidates:String(remaining)}});
 }
 function reject(status:'unresolved'|'invalid'|'engine-failure',reason:string):RelationQueryResult{
  failed=true;obligations.push({role:'symbolic-query',status,reason});
  if(status!=='unresolved'){witnesses.length=observations.length=images.length=0;}
  return finish(status,status,reason);
 }
 const model=checkedIntegerModel(schema,requested,context);
 if(!model.value)return reject(model.status==='engine-failure'?'engine-failure':model.status==='invalid'?'invalid':'unresolved',model.reason??'No complete interpretation');
 if(fields.some(f=>{const d=q.domains[f];return d.tag==='relation-domain'&&d.equality;}))
  return reject('unresolved','No coset membership rule for a custom domain equality');
 const {rows,projection}=model.value;
 const project=(v:bigint[])=>projection.map(i=>v[i]);
 const seen=new Set<string>(),imageKeys=new Set<string>();
 function witness(v:bigint[]):RelationQueryResult|undefined {
  const assignment=relationFreeze(Object.fromEntries(fields.map((f,i)=>[f,integer(v[i])])));
  const check=procedures.evaluate(assignment,context);
  if(check.status!=='established'||check.value!==true){
   obligations.push(...check.obligations);
   return reject(check.status==='unresolved'?'unresolved':'engine-failure',check.reason??'Symbolic witness disagrees with source');
  }
  const values=project(v),key=JSON.stringify(values.map(String));
  if(seen.has(key))return;
  if(witnesses.length>=maxResults){if(q.claim!=='complete')truncated=true;return;}
  const observation=Object.fromEntries(requested.map((name,i)=>[name,integer(values[i])]));
  seen.add(key);witnesses.push({assignment,observation});observations.push(observation);
 }
 let first:bigint[]|undefined,distinct=false;
 const indices=fields.map(()=>0);
 let evaluations=0;
 while(BigInt(examined)<candidates&&examined<maxAssignments){
  const cell=choices.map((list,i)=>list[indices[i]]);
  const free=fields.map((_,i)=>i).filter(i=>cell[i].stride!==0n);
  // Substitute every fixed quantity and every coset at once.
  const reduced=rows.map(row=>[...free.map(i=>row[i]*cell[i].stride),
   cell.reduce((v,c,i)=>v-row[i]*c.offset,row[fields.length])]);
  const result=integerFibre(free.length,reduced);
  if(result){
   if(evaluations>=maxAssignments)break;
   const lift=(coordinates:bigint[],point:boolean)=>{
    const v=cell.map(c=>point?c.offset:0n);
    free.forEach((i,j)=>{v[i]+=cell[i].stride*coordinates[j];});return v;
   };
   const base=lift(result.base,true),directions=result.directions.map(d=>lift(d,false));
   const observed=project(base),visible=directions.filter(d=>project(d).some(x=>x!==0n));
   const img={base:observed.map(String),directions:visible.map(d=>project(d).map(String))};
   const invalid=witness(base);evaluations++;if(invalid)return invalid;
   if(!first)first=observed;
   distinct ||= different(observed,first)||visible.length!==0;
   const key=JSON.stringify(img);
   if(!imageKeys.has(key)){
    if(images.length>=maxResults)truncated=true;
    else {imageKeys.add(key);images.push(img);}
   }
   if(visible.length&&witnesses.length<2&&witnesses.length<maxResults&&evaluations<maxAssignments&&
      (q.claim==='unique'||q.claim==='collection')){
    const extra=witness(base.map((x,i)=>x+visible[0][i]));evaluations++;if(extra)return extra;
   }
   satisfying++;
  }
  examined++;
  if(satisfying&&(q.claim==='one'||q.claim==='none'||q.claim==='unique'&&distinct))break;
  for(let j=indices.length-1;j>=0;j--){if(++indices[j]<choices[j].length)break;indices[j]=0;}
 }
 const full=completeDomains&&BigInt(examined)===candidates&&!truncated;
 if(q.claim==='collection')return finish('established','collection');
 if(q.claim==='complete')return full?finish('established','complete'):finish('unresolved','collection','Symbolic representation is incomplete');
 if(!satisfying)return full?finish('established','no-solution'):finish('unresolved','unresolved','No complete emptiness proof');
 if(!witnesses.length)return finish('unresolved','unresolved','No retained witness');
 if(q.claim==='none')return finish('refuted','witness','Checked assignment disproves emptiness');
 if(q.claim==='one')return finish('established','witness');
 if(distinct&&witnesses.length>=2)return finish('refuted','nonunique','Two distinct checked requested values');
 if(distinct)return reject('unresolved','Budget did not retain both distinct witnesses');
 return full?finish('established','unique'):finish('unresolved','unresolved','Observation uniqueness needs complete coverage');
}

function numberOfOrUndefined(v:NativeValue){return v.tag==='integer'?v.value:undefined;}
