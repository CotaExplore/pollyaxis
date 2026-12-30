/** §6.6 · Separate judgements on complete joint interpretations.
 * Pure mathematics conditional on actual solveRelation reports with ordinary
 * primitive field equality. A caller must bind both interpretations, their
 * carriers and the requested rule to its configuration and authority. None of
 * these conclusions transfers a nominal identity or certifies substitution.
 */
import {integerFibre,type IntegerFibre} from './integer-fibres.ts';
import {inclusion} from './relationship-structure.ts';
import {relationEstablished as established,relationFailure as failure,relationFreeze,
 type RelationQueryResult,type RelationResult} from './relations.ts';

type Matrix=bigint[][];
type Fields={from:string[];to:string[]};
type Equality={kind:'equality';carrier:'integer'|'text';fields:string[]};
type Isomorphism=Fields & {kind:'isomorphism';map:Matrix};
type Observation=Fields & {kind:'observation';left:Matrix;right:Matrix};
type Table=({kind:'quotient'}|{kind:'relational'})&{fields:string[];carrier:'text';universe:string[][];pairs:[number,number][]};
export type EquivalenceRule=Equality|Isomorphism|Observation|Table;
type Query=RelationQueryResult;
type Decision=RelationResult<boolean>;
const invalid=(reason:string)=>failure<boolean>('invalid',reason,'equivalence');
const unknown=(reason:string)=>failure<boolean>('unresolved',reason,'equivalence');
const decide=(holds:boolean,reason:string):Decision=>holds?established(true):failure('refuted',reason,'equivalence');

function data(x:unknown,k:PropertyKey){
 const d=Object.getOwnPropertyDescriptor(x,k);
 return d?.enumerable&&Object.hasOwn(d,'value');
}
function exact(x:object,keys:string[]){
 return x&&typeof x==='object'&&[Object.prototype,null].includes(Object.getPrototypeOf(x))&&
  Reflect.ownKeys(x).length===keys.length&&keys.every(k=>data(x,k));
}
function dense<T>(xs:readonly T[],accept:(x:T)=>boolean){
 if(!Array.isArray(xs)||Reflect.ownKeys(xs).length!==xs.length+1)return false;
 for(let i=0;i<xs.length;i++)if(!data(xs,i)||!accept(xs[i]))return false;
 return true;
}
const string=(x:string)=>typeof x==='string'&&!/[\uD800-\uDFFF]/u.test(x);
const names=(xs:readonly string[])=>dense(xs,x=>string(x)&&x.length>0)&&new Set(xs).size===xs.length;
const matrix=(m:Matrix,n:number)=>dense(m,row=>dense(row,x=>typeof x==='bigint')&&row.length===n+1);

function complete(q:Query,fields:string[]):Decision|undefined {
 if(q.status==='invalid'||q.status==='engine-failure')return failure(q.status,q.reason??'Invalid source query','equivalence');
 const s=q.search;
 if(q.status!=='established'||q.claim!=='complete'||q.outcome!=='complete'||!q.target||s?.target!==q.target||
    !s.completeDomains||!s.exhaustive||!s.observationEqualityComplete||
    !dense(s.domains,d=>d.coverage==='complete'))return unknown('A complete joint query is required');
 if(s.domains.length!==fields.length||!fields.every(n=>s.domains.some(d=>d.field===n)))
  return invalid('Rule fields differ from the joint interpretation');
 const sym=q.symbolic;
 if(sym){
  if(s.unit!=='integer-fibres'||sym.method!=='integer-affine/1'||!sym.complete||!names(sym.requested)||
     sym.requested.length!==fields.length||!fields.every(n=>sym.requested.includes(n)))
   return unknown('The joint symbolic projection is unavailable');
  const vector=(v:string[])=>dense(v,w=>typeof w==='string'&&/^(0|-?[1-9][0-9]*)$/.test(w))&&v.length===fields.length;
  if(!dense(sym.images,x=>vector(x.base)&&dense(x.directions,vector))||!!sym.images.length!==!!s.satisfying)
   return invalid('Incomplete or malformed symbolic image');
 }else{
  if(s.unit==='integer-fibres'||!dense(q.observations,o=>!!exact(o,fields))||!!q.observations.length!==!!s.satisfying)
   return unknown('A complete joint tuple projection is required');
 }
}

function integers(q:Query,fields:string[]):IntegerFibre[]{
 const sym=q.symbolic;
 if(sym){
  const indices=fields.map(n=>sym.requested.indexOf(n));
  const vector=(v:string[])=>indices.map(i=>BigInt(v[i]));
  return sym.images.map(x=>({base:vector(x.base),directions:x.directions.map(vector)}));
 }
 return q.observations.map(o=>({base:fields.map(n=>{
  const v=o[n];
  if(v.tag!=='integer'||typeof v.value!=='bigint')throw new TypeError('Expected primitive integers');
  return v.value;
 }),directions:[]}));
}

function image(input:IntegerFibre[],map:Matrix):IntegerFibre[]{
 const apply=(v:bigint[],point=false)=>map.map(r=>v.reduce((s,x,i)=>s+x*r[i],point?r[v.length]:0n));
 return input.map(x=>({base:apply(x.base,true),directions:x.directions.map(d=>apply(d))}));
}

// The kernel of the matrix of differences gives the annihilator of the
// rational direction space. Clearing denominators makes the rank test exact.
function affineDimension(xs:IntegerFibre[]){
 if(!xs.length)return -1;
 const p=xs[0].base;
 const rows=xs.flatMap(x=>[x.base.map((v,i)=>v-p[i]),...x.directions]).map(v=>[...v,0n]);
 return p.length-integerFibre(p.length,rows)!.directions.length;
}
function imageEquality(x:IntegerFibre[],y:IntegerFibre[],reason:string):Decision{
 const a=inclusion(x,y),b=inclusion(y,x);
 if(a===false||b===false)return decide(false,reason);
 if(a===undefined||b===undefined)return unknown('A joint image inclusion is unproved');
 return established(true);
}

const code=(tuple:string[])=>JSON.stringify(tuple);
function words(q:Query,fields:string[]){
 if(q.symbolic)throw new TypeError('Text expected, received symbolic integers');
 return new Set(q.observations.map(o=>code(fields.map(n=>{
  const v=o[n];
  if(v.tag!=='text'||!string(v.value))throw new TypeError('Expected primitive text');
  return v.value;
 }))));
}

function partition(rule:Table){
 const {fields,universe,pairs}=rule;
 if(!exact(rule,['kind','fields','carrier','universe','pairs'])||rule.carrier!=='text'||!names(fields)||
    !dense(universe,t=>dense(t,string)&&t.length===fields.length))throw new TypeError('Malformed finite universe');
 const index=new Map(universe.map((t,i)=>[code(t),i]));
 if(index.size!==universe.length)throw new TypeError('Repeated element in the declared universe');
 const rows=universe.map(()=>new Set<number>());
 if(!dense(pairs,p=>dense(p,i=>Number.isSafeInteger(i)&&i>=0&&i<rows.length)&&p.length===2))
  throw new TypeError('Relation contains an unformed pair or an unknown index');
 for(const [i,j] of pairs)rows[i].add(j);
 // Every row must already be a class. Check each class once, including
 // elements absent from the two reports. Never close a defective relation.
 const done=new Set<number>(),classes:string[][][]=[];
 for(const [i,row] of rows.entries()){
  if(done.has(i))continue;
  if(!row.has(i))throw new TypeError('Relation lacks reflexivity');
  for(const j of row){
   if(done.has(j)||rows[j].size!==row.size||!Array.from(rows[j]).every(k=>row.has(k)))
    throw new TypeError('Relation lacks symmetry or transitivity');
   done.add(j);
  }
  classes.push(Array.from(row,j=>universe[j]));
 }
 return {index,rows,classes};
}

/** Each class is given by its entire extension. Array indices, iteration order
 * and selected representatives are not identities of the quotient. */
export function quotientClasses(rule:Table):RelationResult<string[][][]>{
 try{
  if(!data(rule,'kind')||rule.kind!=='quotient')throw new TypeError('Expected a quotient construction');
  return established(relationFreeze(partition(rule).classes));
 }catch(error){return failure('invalid',String(error),'quotient');}
}

function compare(a:Query,b:Query,rule:EquivalenceRule):Decision{
 try{
  if(!data(rule,'kind'))return invalid('Missing comparison kind');
  const keys=rule.kind==='equality'?['kind','carrier','fields']:
   rule.kind==='isomorphism'?['kind','from','to','map']:
   rule.kind==='observation'?['kind','from','to','left','right']:['kind','fields','carrier','universe','pairs'];
  if(!exact(rule,keys))return invalid('Malformed comparison rule');
  const from='fields' in rule?rule.fields:rule.from,to='fields' in rule?rule.fields:rule.to;
  if(!names(from)||!names(to))return invalid('Field names must be explicit and distinct');
  if(rule.kind==='isomorphism'&&(!matrix(rule.map,from.length)||rule.map.length!==to.length))
   return invalid('Malformed affine map');
  if(rule.kind==='observation'&&(!matrix(rule.left,from.length)||!matrix(rule.right,to.length)||
     rule.left.length!==rule.right.length))return invalid('Malformed affine observations');
  const table=rule.kind==='quotient'||rule.kind==='relational'?partition(rule):undefined;
  if(!table&&rule.kind!=='isomorphism'&&rule.kind!=='observation'&&
    (rule.kind!=='equality'||!['text','integer'].includes(rule.carrier)))return invalid('Unknown comparison or carrier');
  const first=complete(a,from),second=complete(b,to);
  const issue=[first,second].find(x=>x&&x.status!=='unresolved')??first??second;
  if(issue)return issue;
  if('carrier' in rule&&rule.carrier==='text'){
   const x=words(a,from),y=words(b,to);
   if(rule.kind==='equality')return decide(x.size===y.size&&[...x].every(k=>y.has(k)),'Text assignment sets differ');
   if(!table)return invalid('Expected a complete equivalence table');
   const {index,classes,rows}=table;
   if([...x,...y].some(k=>!index.has(k)))return invalid('A tuple is outside the declared equivalence universe');
   if(rule.kind==='quotient'){
    const meets=(side:Set<string>,c:string[][])=>c.some(t=>side.has(code(t)));
    return decide(classes.every(c=>meets(x,c)===meets(y,c)),'Quotient images differ');
   }
   const covers=(l:Set<string>,r:Set<string>)=>[...l].every(k=>
    [...rows[index.get(k)!]].some(j=>r.has(code(rule.universe[j]))));
   return decide(covers(x,y)&&covers(y,x),'Bidirectional relational coverage fails');
  }
  const x=integers(a,from),y=integers(b,to);
  if(rule.kind==='equality')return imageEquality(x,y,'Integer assignment sets differ');
  if(rule.kind==='observation')return imageEquality(image(x,rule.left),image(y,rule.right),'Joint observation sets differ');
  if(rule.kind!=='isomorphism')return invalid('Unknown integer comparison');
  const mapped=image(x,rule.map);
  if(affineDimension(mapped)!==affineDimension(x))return decide(false,'Map fails to reflect affine dependencies');
  return imageEquality(mapped,y,'The specified affine map does not identify the full assignment sets');
 }catch(error){return invalid(String(error));}
}

function select<T extends EquivalenceRule>(kind:T['kind']){
 return (a:Query,b:Query,rule:T):Decision=>rule&&data(rule,'kind')&&rule.kind===kind?
  compare(a,b,rule):invalid('The supplied rule does not establish the requested judgement');
}
export const mathematicalEquality=select<Equality>('equality');
export const structuralIsomorphism=select<Isomorphism>('isomorphism');
export const observationalEquivalence=select<Observation>('observation');
export const relationalEquivalence=select<Table&{kind:'relational'}>('relational');
export const quotientEquality=select<Table&{kind:'quotient'}>('quotient');
export const assessEquivalence=compare;
