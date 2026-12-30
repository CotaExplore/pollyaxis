/** §5.4. Interpret only what this particular assignment query established.
 * Never infer a singleton from a truncated representation or a witness alone. */
import {compareRelationValues,type RelationContext,type RelationField,type RelationQueryResult} from './relations.ts';
import type {NativeValue} from './interfaces.ts';

export type TermConclusion =
 | {status:'determined';value:NativeValue}
 | {status:'unresolved'|'contradictory'|'underdetermined'};

export function projectTerm(q:RelationQueryResult,field:RelationField,context:RelationContext,
 supplied?:NativeValue):TermConclusion {
 const unknown={status:'unresolved' as const};
 if(q.status==='invalid'||q.status==='engine-failure')return unknown;
 if(q.outcome==='no-solution'||q.search?.completeDomains&&q.search.exhaustive&&!q.search.satisfying)
  return {status:'contradictory'};
 if(!q.search?.satisfying)return unknown;
 // Every assignment in this query is restricted to these bindings.
 if(supplied!==undefined)return {status:'determined',value:supplied};
 const complete=q.status==='established'&&(q.outcome==='complete'||q.outcome==='unique');
 if(q.symbolic){
  const i=q.symbolic.requested.indexOf(field.name);
  if(i<0)return unknown;
  const images=q.symbolic.images;
  if(images.some(x=>x.base[i]!==images[0].base[i]||x.directions.some(v=>v[i]!=='0')))
   return {status:'underdetermined'};
  if(q.symbolic.complete&&images.length)
   return {status:'determined',value:{tag:'integer',value:BigInt(images[0].base[i])}};
 }
 const values=q.observations.filter(o=>Object.hasOwn(o,field.name)).map(o=>o[field.name]);
 if(!values.length)return unknown;
 let proved=true;
 for(let j=1;j<values.length;j++){
  const cmp=compareRelationValues(values[0],values[j],context,field.equality);
  if(cmp.status==='engine-failure'||cmp.status==='invalid')throw new Error(cmp.reason??'Term comparison failed');
  if(cmp.status!=='established')proved=false;
  else if(!cmp.value)return {status:'underdetermined'};
 }
 return complete&&proved?{status:'determined',value:values[0]}:unknown;
}
