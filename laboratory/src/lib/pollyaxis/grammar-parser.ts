import { GRAMMAR } from './grammar-data.ts';
import type { Token } from './lexer.ts';
import { SourceError, type SourceSpan } from './source.ts';

export type ConcreteNode = {name: string; children: ConcreteNode[]; span: SourceSpan; token?: Token};
type Symbol = string | {terminal: string} | {category: string};
type Rule = {name: string; symbols: readonly Symbol[]};
type Forest = {id: number; name: string; start: number; end: number; token?: Token; families: Forest[][]; keys: Set<string>};
type State = {rule: number; dot: number; start: number; node: Forest};
export class AnalysisLimit extends Error {
  constructor(message: string) { super(message); this.name = 'AnalysisLimit'; }
}
export type GrammarOptions = {maxStates?: number; maxTrees?: number; maxExpansion?: number};
export type GrammarResult = {trees: ConcreteNode[]; states: number; productions: string[]};
const itemContexts=['source-item','module-item','local-item','recursive-item','relation-item'] as const;
export type ItemContext=typeof itemContexts[number];
/** A fragment uses exactly the same written productions and must consume all input. */
export function parseItemFragment(tokens:readonly Token[],context:ItemContext,options:GrammarOptions={}):GrammarResult {
 return recognise(tokens,options,context,false);
}

/** Contextual > slicing is available only to the literal generic-closer production. */
function tokenPositions(tokens: readonly Token[]) {
  const positions: {token: Token; wholeEnd: number; closeEnd?: number}[] = [];
  for (const token of tokens) {
    const count = token.kind === 'SYMBOL' ? (/^>+/.exec(token.spelling)?.[0].length ?? 0) : 0;
    const width = count ? count + (count < token.spelling.length ? 1 : 0) : 1;
    const begin = positions.length, wholeEnd = begin + width;
    for (let offset = 0; offset < width; offset++) {
      const spelling = token.spelling.slice(offset), value = token.value.slice(offset);
      const sliced = offset === 0 ? token : {...token, spelling, value,
        kind: value === '=' ? 'EQ' : value === '->' ? 'ARROW' : 'SYMBOL',
        span:{...token.span,start:token.span.start + offset,column:token.span.column + offset}};
      positions.push({token:sliced,wholeEnd,closeEnd:offset<count?begin+offset+1:undefined});
    }
  }
  return positions;
}

/** Earley recognition with a packed forest. No first-tree or type-directed choice. */
export function parseGrammar(tokens: readonly Token[], options: GrammarOptions = {}): GrammarResult {
 return recognise(tokens,options,'source',false);
}
/** Recovery-only markers have original spans and never enter ordinary grammar recognition. */
export function parseRecoveredGrammar(tokens:readonly Token[],options:GrammarOptions={},start:'source'|ItemContext='source'):GrammarResult {
 return recognise(tokens,options,start,true);
}
function recognise(tokens:readonly Token[],options:GrammarOptions,start:'source'|ItemContext,recovery:boolean):GrammarResult {
 const eof=tokens.at(-1);
 if(eof?.kind!=='EOF')throw new SourceError('Expected end-of-source marker',eof?.span??{start:0,end:0,line:1,column:0});
 const RULES:readonly Rule[]=[...GRAMMAR,...(recovery?itemContexts.map(name=>({name,symbols:[{category:'RECOVERY_INVALID_ITEM'}]})):[]),{name:'$accept',symbols:start==='source'?['source']:[start,{category:'EOF'}]}];
 const byName=new Map<string,number[]>();RULES.forEach((rule,index)=>byName.set(rule.name,[...(byName.get(rule.name)??[]),index]));
  const positions = tokenPositions(tokens), end = positions.length;
  const charts: Map<string,State>[] = Array.from({length:end+1},()=>new Map());
  const queues: State[][] = Array.from({length:end+1},()=>[]);
  const nodes = new Map<string,Forest>(); let serial = 0, stateCount = 0;
  const maxStates=options.maxStates ?? 250000, maxTrees=options.maxTrees ?? 128;
  function node(name:string,start:number,finish:number,token?:Token):Forest {
    const key=`${name}/${start}/${finish}`;
    let found=nodes.get(key);
    if(!found) { found={id:serial++,name,start,end:finish,token,families:[],keys:new Set()}; nodes.set(key,found); }
    return found;
  }
  function family(target:Forest,children:Forest[]) {
    const key=children.map(c=>c.id).join(',');
    if(!target.keys.has(key)){target.keys.add(key);target.families.push(children);}
  }
  function add(at:number,rule:number,dot:number,start:number,previous?:Forest,child?:Forest) {
    const key=`${rule}/${dot}/${start}`; let state=charts[at].get(key);
    if(!state) {
      if(++stateCount>maxStates)throw new AnalysisLimit(`Grammar state budget ${maxStates} reached`);
      state={rule,dot,start,node:node(`@${rule}:${dot}`,start,at)};
      charts[at].set(key,state);queues[at].push(state);
    }
    family(state.node,previous&&child?[previous,child]:[]);
    return state;
  }
  add(0,RULES.length-1,0,0);
  let furthest=0;
  for(let at=0;at<=end;at++) {
    if(queues[at].length)furthest=at;
    for(let q=0;q<queues[at].length;q++) {
      const state=queues[at][q],rule=RULES[state.rule],symbol=rule.symbols[state.dot];
      if(symbol===undefined) {
        const completed=node(rule.name,state.start,at);family(completed,[state.node]);
        for(const parent of charts[state.start].values())
          if(RULES[parent.rule].symbols[parent.dot]===rule.name)add(at,parent.rule,parent.dot+1,parent.start,parent.node,completed);
      } else if(typeof symbol==='string') {
        for(const index of byName.get(symbol) ?? [])add(at,index,0,at);
        // A nullable symbol may already have completed before this waiter arrived.
        const empty=nodes.get(`${symbol}/${at}/${at}`);
        if(empty)add(at,state.rule,state.dot+1,state.start,state.node,empty);
      } else if(at<end) {
        const pos=positions[at],t=pos.token;
        let match=false,finish=pos.wholeEnd,matched=t;
        if('category' in symbol)match=t.kind===symbol.category &&
          (t.kind!=='RECOVERY_INVALID_ITEM'||t.value===rule.name);
        else if(symbol.terminal==='>'&&pos.closeEnd!==undefined) {
          match=true;finish=pos.closeEnd;
          matched={...t,spelling:'>',value:'>',kind:'SYMBOL',span:{...t.span,end:t.span.start+1}};
        } else match=t.value===symbol.terminal && !['IDENT','TEXT','SCALAR','NUMBER','EOF'].includes(t.kind);
        if(match) {
          const leaf=node(`#${t.kind}:${matched.spelling}`,at,finish,matched);
          add(finish,state.rule,state.dot+1,state.start,state.node,leaf);
        }
      }
    }
  }
  const root=nodes.get(`${start}/0/${start==='source'?end:end-1}`);
  if(!root) {
    const t=positions[Math.min(furthest,end-1)]?.token ?? tokens[tokens.length-1];
    const expected=[...new Set([...charts[furthest].values()].flatMap(s=>{
      const next=RULES[s.rule].symbols[s.dot];
      return typeof next==='object'?['category' in next?next.category:JSON.stringify(next.terminal)]:[];
    }))];
    throw new SourceError(`Expected ${expected.slice(0,12).join(' or ') || 'complete source construct'}; found ${t.kind==='EOF'?'end of source':JSON.stringify(t.spelling)}`,t.span);
  }
  let expansions=0;
  const memo=new Map<number,ConcreteNode[][]>(),active=new Set<number>(),productions=new Set<string>();
  const maxExpansion=options.maxExpansion ?? 100000;
  const span=(n:Forest):SourceSpan=>{
    const first=positions[n.start]?.token ?? tokens[tokens.length-1];
    const last=positions[n.end]?.token;
    // Child terminals determine exact ends (including split generic closers).
    return {...first.span,end:last?.span.start ?? tokens[tokens.length-1].span.end};
  };
  function expand(n:Forest):ConcreteNode[][] {
    const cached=memo.get(n.id);if(cached)return cached;
    if(++expansions>maxExpansion)throw new AnalysisLimit('Parse forest expansion budget reached');
    if(active.has(n.id))throw new AnalysisLimit('Cyclic parse forest needs an explicit disambiguation rule');
    if(n.token)return [[{name:n.token.kind,children:[],span:n.token.span,token:n.token}]];
    active.add(n.id);
    const variants:ConcreteNode[][]=[],seen=new Set<string>();
    for(const f of n.families) {
      let parts:ConcreteNode[][]=[[]];
      for(const child of f) {
        const next:ConcreteNode[][]=[];
        for(const a of parts)for(const b of expand(child)) {
          next.push([...a,...b]);
          if(next.length>maxTrees)throw new AnalysisLimit('Parse alternatives exceed declared analysis budget');
        }
        parts=next;
      }
      for(const p of parts) {
        const out=n.name.startsWith('@')||n.name.startsWith('$')?p:[{
          name:n.name,children:p,span:p.length?{...p[0].span,end:p[p.length-1].span.end}:span(n)
        }];
        const key=JSON.stringify(out);
        if(!seen.has(key)){seen.add(key);variants.push(out);}
        if(variants.length>maxTrees)throw new AnalysisLimit('Parse alternatives exceed declared analysis budget');
      }
    }
    if(!n.name.startsWith('@')&&!n.name.startsWith('$'))productions.add(n.name);
    active.delete(n.id);memo.set(n.id,variants);return variants;
  }
  try {
    const trees=expand(root).map(v=>v[0]);
    return {trees,states:stateCount,productions:[...productions].sort()};
  } catch(error) {
    // Expanding a finite packed forest can exceed the host stack before the
    // state or expansion counters run out. This makes no syntax judgement.
    if(error instanceof RangeError && /call stack|recursion/i.test(error.message))
      throw new AnalysisLimit('Parse forest exceeds host expansion capacity');
    throw error;
  }
}
