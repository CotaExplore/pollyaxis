import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import type { SyntaxNode } from './ast.ts';
import type { SourceSpan } from './source.ts';

export type ConfusableWarning={code:'W_CONFUSABLE_IDENTIFIER';name:string;other:string;span:SourceSpan;otherSpan:SourceSpan;scope:string};
export type ConfusableMapping={source:string;target:string};
/** PDF-derived Unicode 18 mappings. The manifest verifies extraction integrity, not publisher byte identity. */
export function loadConfusables(directory:string):ConfusableMapping[]{
 const bytes=readFileSync(join(directory,'confusables-extracted.txt'));
 const manifest=JSON.parse(readFileSync(join(directory,'confusables-extracted-manifest.json'),'utf8')) as {sha256:string;bytes:number;mappingCount:number};
 if(bytes.length!==manifest.bytes||createHash('sha256').update(bytes).digest('hex')!==manifest.sha256)throw new Error('Confusables extraction integrity failure');
 const result:ConfusableMapping[]=[];
 for(const line of bytes.toString('utf8').trimEnd().split('\n')){
  const parts=line.split(';').map(x=>x.trim());
  if(parts.length!==3||parts[2]!=='MA')throw new Error('Invalid confusables mapping');
  const decode=(part:string)=>part.split(/\s+/).map(x=>String.fromCodePoint(parseInt(x,16))).join('');
  result.push({source:decode(parts[0]),target:decode(parts[1])});
 }
 if(result.length!==manifest.mappingCount||result.length!==6712)throw new Error('Incomplete confusables mapping');
 return result;
}
export function skeleton(name:string,mappings:ConfusableMapping[],nfd:(value:string)=>string):string {
 const map=new Map(mappings.map(m=>[m.source,m.target]));
 const decomposed=nfd(name);
 // UTS #39 permits multi-scalar source mappings; longest match takes priority.
 const sources=[...map.keys()].sort((a,b)=>[...b].length-[...a].length);
 let mapped='';
 for(let i=0;i<decomposed.length;){
  const match=sources.find(key=>decomposed.startsWith(key,i));
  if(match){mapped+=map.get(match);i+=match.length;}
  else {const cp=decomposed.codePointAt(i)!;mapped+=String.fromCodePoint(cp);i+=cp>0xffff?2:1;}
 }
 return nfd(mapped);
}
/** Advisory lexical visibility comparison. No skeleton is used to resolve an identifier. */
export function warnConfusableBindings(items:SyntaxNode[],mappings:ConfusableMapping[],nfc:(s:string)=>string,nfd:(s:string)=>string):ConfusableWarning[]{
 const warnings:ConfusableWarning[]=[];
 type Binding={name:string;span:SourceSpan;segmentSpans?:SourceSpan[]};
 const bindings=new Map<string,Binding[]>();
 const bindingKinds=new Set(['let','fn','axis','predicate','record','variant','alias','operation','operator-declaration','proof','relation','module','external','external-evidence','group-declaration','parameter','generic-parameter','pattern-binding','proof-assumption','term','condition','observation']);
 function put(name:string,span:SourceSpan,scope:string,visible:Binding[]=[],segmentSpans?:SourceSpan[]){
  const normalized=nfc(name),key=skeleton(normalized,mappings,nfd);
  const list=bindings.get(scope)??[];
  for(const old of [...visible,...list])if(old.name!==normalized&&skeleton(old.name,mappings,nfd)===key){
   if(segmentSpans&&old.segmentSpans){
    const parts=normalized.split('::'),otherParts=old.name.split('::');
    const i=parts.findIndex((part,index)=>part!==otherParts[index]);
    if(i>=0&&segmentSpans[i]&&old.segmentSpans[i]){warnings.push({code:'W_CONFUSABLE_IDENTIFIER',name:parts[i],other:otherParts[i],span:segmentSpans[i],otherSpan:old.segmentSpans[i],scope});continue;}
   }
   warnings.push({code:'W_CONFUSABLE_IDENTIFIER',name:normalized,other:old.name,span,otherSpan:old.span,scope});
  }
  list.push({name:normalized,span,segmentSpans});bindings.set(scope,list);
 }
 function declarations(nodes:SyntaxNode[],scope:string,quantifiers:{name:string;span:SourceSpan}[]=[]){
  for(const n of nodes){
   if(n.name&&bindingKinds.has(n.kind))put(n.name,n.nameSpan??n.span,scope,[],n.kind==='module'?n.segmentSpans:undefined);
   if(n.kind==='import'){
    if(n.category==='namespace'){
     const alias=n.alias??n.namespace?.split('::').at(-1);
     if(alias)put(alias,n.aliasSpan??n.children?.find(c=>c.kind==='reference')?.segmentSpans?.at(-1)??n.nameSpan??n.span,scope);
    } else for(const entry of n.children??[]){
     const entries=entry.kind==='import-list'?entry.children??[]:[entry];
     for(const item of entries)if(item.kind==='import-entry'){
      const alias=item.alias??item.name?.split('::').at(-1);
      if(alias)put(alias,item.aliasSpan??item.children?.find(c=>c.kind==='reference')?.segmentSpans?.at(-1)??item.nameSpan??item.span,scope);
     }
    }
   }
  }
  for(const n of nodes)walk(n,scope,quantifiers);
 }
 let counter=0;
 function childScope(parent:string,n:SyntaxNode){return parent+'::'+(n.name??n.kind)+'@'+n.span.start+'#'+(++counter);}
 function walk(n:SyntaxNode,scope:string,quantifiers:{name:string;span:SourceSpan}[]=[]):void{
  if(n.kind==='module'){declarations(n.items??n.children?.filter(x=>x.kind==='module-body').flatMap(x=>x.children??[])??[],scope+'::'+n.name);return;}
  if(n.kind==='local'){
   const inner=childScope(scope,n);declarations(n.items??n.children?.filter(x=>x!==n.body)??[],inner,quantifiers);
   if(n.body)walk(n.body,inner,quantifiers);return;
  }
  if(n.kind==='recursive'){
   // Recursive declarations are visible in the containing scope, not a new namespace.
   if(n.contract)walk(n.contract,scope,quantifiers);declarations(n.items??[],scope,quantifiers);return;
  }
  if(['fn','predicate','operation','operator-declaration','lambda','callable-descriptor','proof','relation','external','external-evidence','record','variant','alias','constructor'].includes(n.kind)){
   const inner=childScope(scope,n);
   for(const p of [...(n.genericParameters??[]),...(n.parameters??[])])if(p.name&&['parameter','generic-parameter'].includes(p.kind))put(p.name,p.nameSpan??p.span,inner);
   if(n.kind==='proof')for(const c of n.children??[]){
    if(c.kind==='proof-assumptions')for(const a of c.children??[])if(a.name)put(a.name,a.nameSpan??a.span,inner);
    if(c.kind==='evidence-step'&&c.name)put(c.name,c.nameSpan??c.span,inner);
   }
   if(n.kind==='relation')for(const c of n.children??[])if(['term','condition','observation'].includes(c.kind)&&c.name)put(c.name,c.nameSpan??c.span,inner);
   if(n.kind==='record'||n.kind==='variant'){const memberScope=inner+'::members';const list=n.children?.find(c=>c.kind===(n.kind==='record'?'field-list':'constructor-list'));for(const m of list?.children??[])if(m.name)put(m.name,m.nameSpan??m.span,memberScope);}
   const nested=n.children??[];
   for(const c of nested)walk(c,inner,quantifiers);return;
  }
  if(n.kind==='quantifier'){
   const [binder,domain,body]=n.children??[];
   if(domain)walk(domain,scope,quantifiers);
   if(binder?.name){const inner=childScope(scope,n);const span=binder.nameSpan??binder.span;put(binder.name,span,inner,quantifiers);if(body)walk(body,inner,[...quantifiers,{name:nfc(binder.name),span}]);}
   else if(body)walk(body,scope,quantifiers);
   return;
  }
  if(n.kind==='match-arm'){
   const inner=childScope(scope,n);
   for(const c of n.children??[])if(c.kind==='pattern-bindings')for(const p of c.children??[])if(p.name&&(p.name!=='_'||p.escaped))put(p.name,p.nameSpan??p.span,inner);
   for(const c of n.children??[])if(c.kind!=='pattern-bindings')walk(c,inner,quantifiers);
   return;
  }
  for(const c of n.children??[])walk(c,scope,quantifiers);
 }
 declarations(items,'source');return warnings;
}
