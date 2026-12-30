/** §§5.4, I.5. Conditional mathematics on complete query results. These pure
 * comparisons do not authenticate reports. The execution contract recomputes
 * both queries from the actual occurrences and admitted immutable schemas. */
import {integerFibre,type IntegerFibre} from './integer-fibres.ts';
import {relationEstablished as ok,relationFailure as fail,relationFreeze,
 type RelationQueryResult,type RelationResult} from './relations.ts';

type Vector=bigint[];
type Matrix=Vector[];
type Fields={from:string[];to:string[]};
export type IntegerPlan=Fields & {
 // Affine rows have their offset last. Extra columns are free integer directions.
 map:Matrix;extra:Matrix;left:Matrix;right:Matrix;
};
export type ChangeFacts={contained:boolean;covered:boolean;commutes:boolean;losesInput:boolean};
export type IntegerFacts=ChangeFacts & {
 sourceRanks:number[];targetRanks:number[];imageRanks:number[];addedRank:number;
};
const valid=<T>(xs:readonly T[],test:(x:T)=>boolean)=>Array.isArray(xs)&&
 Array.from(xs).every((x,i)=>Object.hasOwn(xs,i)&&test(x));
const names=(xs:string[])=>valid(xs,x=>typeof x==='string'&&!!x)&&new Set(xs).size===xs.length;
const matrix=(m:Matrix,n:number)=>valid(m,row=>valid(row,x=>typeof x==='bigint')&&row.length===n);
const complete=(q:RelationQueryResult,fields:string[])=>{
 const s=q.search;
 if(q.status!=='established'||q.claim!=='complete'||q.outcome!=='complete'||
  !s?.completeDomains||!s.exhaustive||!s.observationEqualityComplete||s.target!==q.target)return false;
 if(s.domains.length!==fields.length||!fields.every(x=>s.domains.some(d=>d.field===x)))return false;
 const sym=q.symbolic;
 return sym?sym.method==='integer-affine/1'&&sym.complete&&sym.requested.length===fields.length&&
  fields.every(x=>sym.requested.includes(x)):s.unit!=='integer-fibres'&&q.observations.every(o=>
   Object.keys(o).length===fields.length&&fields.every(x=>Object.hasOwn(o,x)));
};
function read(q:RelationQueryResult,fields:string[]):IntegerFibre[] {
 if(q.symbolic){
  // Coordinate presentation is a named basis, never the evaluation order.
  const indices=fields.map(x=>q.symbolic!.requested.indexOf(x));
  const vector=(v:string[])=>indices.map(i=>BigInt(v[i]));
  return q.symbolic.images.map(i=>({base:vector(i.base),directions:i.directions.map(vector)}));
 }
 return q.observations.map(o=>({base:fields.map(n=>{
  const v=o[n];if(v.tag!=='integer'||typeof v.value!=='bigint')throw new TypeError('Expected integer coordinates');
  return v.value;
 }),directions:[]}));
}
const zero=(v:Vector)=>v.every(x=>x===0n);
const sub=(a:Vector,b:Vector)=>a.map((x,i)=>x-b[i]);
const apply=(rows:Matrix,v:Vector,point=false)=>rows.map(r=>v.reduce((s,x,i)=>s+x*r[i],point?r[v.length]:0n));
// Solve D z = residual, retaining the entire kernel, including dependent columns.
const solve=(columns:Matrix,residual:Vector)=>integerFibre(columns.length,
 residual.map((b,i)=>[...columns.map(c=>c[i]),b]));
const rank=(columns:Matrix,n:number)=>columns.length-solve(columns,Array<bigint>(n).fill(0n))!.directions.length;
const has=(a:IntegerFibre,x:Vector)=>!!solve(a.directions,sub(x,a.base));
// Index in Z^n of the span of columns. Zero denotes infinite index. Project
// to one coordinate and continue on its exact kernel (see Task 45 proof).
function indexOfSpan(columns:Matrix,n:number):bigint{
 let size=1n;
 for(let i=0;i<n;i++){
  const row=columns.map(c=>c[0]);
  let g=0n;
  for(const v of row){
   let r=v<0n?-v:v;
   while(r!==0n)[g,r]=[r,g%r];
  }
  if(g===0n)return 0n;
  size*=g;
  const kernel=integerFibre(row.length,[[...row,0n]])!;
  const rest=Array.from({length:n-i-1},(_,j)=>columns.map(c=>c[j+1]));
  columns=kernel.directions.map(v=>apply(rest,v));
 }
 return size;
}
// All parameters t such that a.base + A t belongs to b.
function preimage(a:IntegerFibre,b:IntegerFibre):IntegerFibre|null{
 const solutions=solve([...a.directions,...b.directions.map(v=>v.map(x=>-x))],sub(b.base,a.base));
 if(!solutions)return null;
 const keep=(v:Vector)=>v.slice(0,a.directions.length);
 return {base:keep(solutions.base),directions:solutions.directions.map(keep).filter(v=>!zero(v))};
}
function jointCover(x:IntegerFibre,targets:IntegerFibre[]):boolean|undefined{
 if(targets.length>8)return undefined; // finite inclusion-exclusion work limit
 const n=x.directions.length;
 const parts:IntegerFibre[]=[];
 for(const y of targets){
  const param=preimage(x,y);
  if(param)parts.push(param);
 }
 let numerator=0n,denominator=1n;
 function accumulate(a:IntegerFibre,next:number,sign:bigint){
  const index=indexOfSpan(a.directions,n);
  if(!index)return; // neither this intersection nor any subset has positive density
  numerator=numerator*index+sign*denominator;
  denominator*=index;
  const rows=a.base.map((v,i)=>[...a.directions.map(d=>d[i]),v]);
  for(let j=next;j<parts.length;j++){
   const overlap=preimage(a,parts[j]);
   if(overlap)accumulate({base:apply(rows,overlap.base,true),
    directions:overlap.directions.map(v=>apply(rows,v)).filter(v=>!zero(v))},j+1,-sign);
  }
 }
 parts.forEach((a,i)=>accumulate(a,i+1,1n));
 return numerator===denominator;
}
export function inclusion(a:IntegerFibre[],b:IntegerFibre[]):boolean|undefined {
 // A coset is contained in ONE coset iff the translated base and each
 // direction belong. Cover by several cosets can require a separate proof.
 const finite=b.every(x=>x.directions.every(zero));
 const points=finite?new Set(b.map(x=>x.base.join(','))):undefined;
 let missing=false;
 for(const x of a){
  if(points){
   if(!x.directions.every(zero)||!points.has(x.base.join(',')))return false;
  }else if(!b.some(y=>has(y,x.base)&&x.directions.every(d=>solve(y.directions,d)))){
   if(!b.some(y=>has(y,x.base)))return false;
   if(b.length===1)return false;
   const proof=jointCover(x,b);
   if(proof===false)return false;
   if(proof===undefined)missing=true;
  }
 }
 return missing?undefined:true;
}
function loses(source:IntegerFibre[],image:IntegerFibre[],p:IntegerPlan):boolean {
 if(!p.extra.length&&source.every(x=>!x.directions.length)){
  const seen=new Map<string,string>();
  for(const [i,x] of source.entries()){
   const k=image[i].base.join(','),v=x.base.join(',');
   if(seen.has(k)&&seen.get(k)!==v)return true;
   seen.set(k,v);
  }
  return false;
 }
 // Solve F(x)-F(x') + H w = 0. The same output is ambiguous exactly
 // when x-x' is not identically zero on one of these solution fibres.
 for(let i=0;i<source.length;i++)for(let j=0;j<=i;j++){
  const a=source[i],b=source[j],delta=sub(a.base,b.base);
  const d=[...a.directions,...b.directions.map(v=>v.map(x=>-x))];
  const fibre=solve([...d.map(v=>apply(p.map,v)),...p.extra],sub(image[j].base,image[i].base));
  if(!fibre)continue;
  const variation=(v:Vector)=>delta.map((_,k)=>d.reduce((s,col,h)=>s+col[k]*v[h],0n));
  if(!zero(sub(variation(fibre.base),sub(b.base,a.base)))||
     fibre.directions.some(v=>!zero(variation(v))))return true;
 }
 return false;
}
export function analyseIntegerChange(before:RelationQueryResult,after:RelationQueryResult,p:IntegerPlan):RelationResult<IntegerFacts>{
 const invalid=(s:string)=>fail<IntegerFacts>('invalid',s,'integer-change');
 const unknown=(s:string)=>fail<IntegerFacts>('unresolved',s,'integer-change');
 try{
  if(!names(p.from)||!names(p.to)||!matrix(p.map,p.from.length+1)||p.map.length!==p.to.length||
     !matrix(p.extra,p.to.length)||!matrix(p.left,p.from.length+1)||!matrix(p.right,p.to.length+1)||
     p.left.length!==p.right.length)return invalid('Malformed field correspondence or affine rows');
  if(!complete(before,p.from)||!complete(after,p.to))return unknown('Both full joint projections must be complete');
  const source=read(before,p.from),target=read(after,p.to);
  if(!source.length||!target.length)return fail('refuted','A required assignment relation is empty','integer-change');
  if([source,target].some((a,i)=>a.some(x=>!matrix([x.base,...x.directions],i?p.to.length:p.from.length))))
   return invalid('Image width differs from the selected coordinates');
  const image=source.map(x=>({base:apply(p.map,x.base,true),
   directions:[...x.directions.map(d=>apply(p.map,d)),...p.extra]}));
  const commutes=p.extra.every(d=>zero(apply(p.right,d)))&&source.every((x,i)=>
   zero(sub(apply(p.left,x.base,true),apply(p.right,image[i].base,true)))&&
   x.directions.every(d=>zero(sub(apply(p.left,d),apply(p.right,apply(p.map,d))))));
  const contained=inclusion(image,target),covered=inclusion(target,image);
  if(contained===undefined||covered===undefined)return unknown('Joint cover by several integer cosets is unproved');
  const ranks=(xs:IntegerFibre[])=>xs.map(x=>rank(x.directions,x.base.length));
  return ok(relationFreeze({contained,covered,commutes,losesInput:loses(source,image,p),
    sourceRanks:ranks(source),targetRanks:ranks(target),imageRanks:ranks(image),addedRank:rank(p.extra,p.to.length)}));
 }catch(error){return invalid(String(error));}
}

// An explicitly finite nonnumeric kind. Both tables name joint tuples and
// their observational classes. Edges relate individual tuples, not classes.
export type LabelPlan=Fields & {
 source:{tuple:string[];label:string}[];target:{tuple:string[];label:string}[];
 pairs:[string[],string[]][];
};
export function analyseLabelChange(before:RelationQueryResult,after:RelationQueryResult,p:LabelPlan):RelationResult<ChangeFacts>{
 const bad=(s:string)=>fail<ChangeFacts>('invalid',s,'label-change');
 try{
  if(!names(p.from)||!names(p.to))return bad('Repeated field or invalid label coordinate');
  if(!complete(before,p.from)||!complete(after,p.to)||before.symbolic||after.symbolic)
   return fail('unresolved','Expected complete finite tuple projections','label-change');
  const code=(row:string[],width:number)=>{
   if(!valid(row,x=>typeof x==='string')||row.length!==width)throw new TypeError('Bad label tuple');
   return JSON.stringify(row);
  };
  const index=(q:RelationQueryResult,fields:string[],table:LabelPlan['source'])=>{
   const rows=new Set(q.observations.map(o=>code(fields.map(n=>{
    const v=o[n];if(v.tag!=='text')throw new TypeError('Text required');return v.value;
   }),fields.length)));
   const labels=new Map<string,string>();
   for(const {tuple,label} of table){
    const k=code(tuple,fields.length);
    if(typeof label!=='string'||labels.has(k)||!rows.has(k))throw new TypeError('Unformed observation table');
    labels.set(k,label);
   }
   return labels.size===rows.size?labels:undefined;
  };
  const a=index(before,p.from,p.source),b=index(after,p.to,p.target);
  if(!a||!b)return fail('unresolved','Observation equality not given on every tuple','label-change');
  if(!a.size||!b.size)return fail('refuted','A required label relation is empty','label-change');
  const domain=new Set<string>(),preimage=new Map<string,string>();
  let commutes=true,losesInput=false;
  for(const edge of p.pairs){
   if(!Array.isArray(edge)||edge.length!==2)return bad('Malformed correspondence');
   const x=code(edge[0],p.from.length),y=code(edge[1],p.to.length);
   if(!a.has(x)||!b.has(y))return bad('Undeclared endpoint in label correspondence');
   domain.add(x);
   if(preimage.has(y)&&preimage.get(y)!==x)losesInput=true;
   preimage.set(y,x);
   if(a.get(x)!==b.get(y))commutes=false;
  }
  if(domain.size!==a.size)return fail('refuted','An admitted source tuple has no image','label-change');
  return ok(relationFreeze({contained:true,covered:preimage.size===b.size,commutes,losesInput}));
 }catch(error){return bad(String(error));}
}
