import type { SyntaxNode } from './ast.ts';
import { AnalysisLimit } from './grammar-parser.ts';

export type Fixity = 'prefix' | 'infix' | 'postfix';
export type SyntaxGroup = {origin:string;association:'left'|'right'|'none'};
export type SyntaxOperator = {origin:string;glyph:string;fixity:Fixity;group:string};
export type GroupingTree = {kind:'operand';node:SyntaxNode} | {
  kind:'apply';operator:SyntaxNode;fixity:Fixity;group:string;origins:string[];children:GroupingTree[];
};
export type GroupingResult = {status:'unique'|'invalid'|'ambiguous'|'unresolved';trees:GroupingTree[];syntaxAlternatives?:GroupingTree[];reason?:string};
export class GroupingEnvironment {
  readonly groups = new Map<string,SyntaxGroup>();
  readonly reach = new Map<string,Set<string>>();
  constructor(groups: readonly SyntaxGroup[], edges: readonly [string,string][]) {
    for(const group of groups) {
      const old=this.groups.get(group.origin);
      if(old&&old.association!==group.association)throw new Error('Conflicting group association: '+group.origin);
      if(!['left','right','none'].includes(group.association))throw new Error('Invalid association: '+group.origin);
      this.groups.set(group.origin,group);
    }
    const direct=new Map([...this.groups.keys()].map(x=>[x,new Set<string>()]));
    for(const [a,b] of edges) {
      if(!direct.has(a)||!direct.has(b))throw new Error('Unformed precedence endpoint');
      direct.get(a)!.add(b);
    }
    for(const g of this.groups.keys()) {
      const seen=new Set<string>(), todo=[...direct.get(g)!];
      while(todo.length){const next=todo.pop()!;if(!seen.has(next)){seen.add(next);todo.push(...direct.get(next)!);}}
      if(seen.has(g))throw new Error('Cyclic precedence: '+g);
      this.reach.set(g,seen);
    }
  }
  childAllowed(parent:string,child:GroupingTree,side:'left'|'right'):boolean {
    if(child.kind==='operand')return true;
    // Implies has the separate explicit-parenthesis rule from §10.4.
    if(parent==='Logic::Implies')return child.group==='Logic::Not';
    if(child.group==='Logic::Implies')return false;
    if(this.reach.get(child.group)?.has(parent))return true;
    return parent===child.group&&this.groups.get(parent)?.association===side;
  }
}
export const LOGICAL_GROUPS:SyntaxGroup[]=[
  {origin:'Logic::Not',association:'right'},{origin:'Logic::And',association:'left'},
  {origin:'Logic::Or',association:'left'},{origin:'Logic::Implies',association:'none'},
];
export const LOGICAL_EDGES:[string,string][]=[['Logic::Not','Logic::And'],['Logic::And','Logic::Or']];
export const LOGICAL_OPERATORS:SyntaxOperator[]=[
  {origin:'Logic::not',glyph:'not',fixity:'prefix',group:'Logic::Not'},
  {origin:'Logic::and',glyph:'and',fixity:'infix',group:'Logic::And'},
  {origin:'Logic::or',glyph:'or',fixity:'infix',group:'Logic::Or'},
  {origin:'Logic::implies',glyph:'implies',fixity:'infix',group:'Logic::Implies'},
];
export function groupingShape(tree:GroupingTree):unknown {
  return tree.kind==='operand'?['operand',tree.node.span.start,tree.node.span.end]:
    [tree.fixity,tree.operator.span.start,tree.operator.value,tree.children.map(groupingShape)];
}

/** E.5 interval parser: retains every fixity/partial-order-consistent tree. */
export function groupChain(chain:SyntaxNode, environment:GroupingEnvironment,
  candidates:(occurrence:SyntaxNode)=>readonly SyntaxOperator[]|undefined, maxWork=200000):GroupingResult {
  const entries=chain.children??[], choices=new Map<number,SyntaxOperator[]>();
  for(let i=0;i<entries.length;i++)if(entries[i].kind==='operator') {
    const found=candidates(entries[i]);
    if(found===undefined)return {status:'unresolved',trees:[],reason:'Required syntax interface is unavailable'};
    const by=new Map<string,SyntaxOperator>();
    for(const op of found) {
      if(!environment.groups.has(op.group))return {status:'unresolved',trees:[],reason:'Operator group is unformed: '+op.group};
      const old=by.get(op.origin);
      if(old&&JSON.stringify(old)!==JSON.stringify(op))return {status:'invalid',trees:[],reason:'Conflicting syntax for one operator origin'};
      by.set(op.origin,op);
    }
    choices.set(i,[...by.values()]);
  }
  let work=0;
  const memo=new Map<string,GroupingTree[]>();
  function build(lo:number,hi:number):GroupingTree[] {
    const key=`${lo}:${hi}`;const old=memo.get(key);if(old)return old;
    if(hi<=lo)return [];
    if(hi-lo===1&&entries[lo].kind!=='operator')return [{kind:'operand',node:entries[lo]}];
    const out=new Map<string,GroupingTree>();
    const put=(position:number,op:SyntaxOperator,children:GroupingTree[])=>{
      if(++work>maxWork)throw new AnalysisLimit(`Operator grouping budget ${maxWork} reached`);
      const tree:GroupingTree={kind:'apply',operator:entries[position],fixity:op.fixity,group:op.group,origins:[op.origin],children};
      // Intermediate alternatives retain group identity for checking the enclosing relation.
      const metadata=(t:GroupingTree):unknown=>t.kind==='operand'?groupingShape(t):
        [t.fixity,t.operator.span.start,t.operator.value,t.group,t.children.map(metadata)];
      const k=JSON.stringify(metadata(tree));
      const existing=out.get(k);
      const mergeOrigins=(a:GroupingTree,b:GroupingTree):void=>{
        if(a.kind==='apply'&&b.kind==='apply'){
          a.origins=[...new Set([...a.origins,...b.origins])].sort();
          a.children.forEach((child,i)=>mergeOrigins(child,b.children[i]));
        }
      };
      if(existing)mergeOrigins(existing,tree);
      else out.set(k,tree);
    };
    for(const op of choices.get(lo)??[])if(op.fixity==='prefix')for(const child of build(lo+1,hi))
      if(environment.childAllowed(op.group,child,'right'))put(lo,op,[child]);
    for(const op of choices.get(hi-1)??[])if(op.fixity==='postfix')for(const child of build(lo,hi-1))
      if(environment.childAllowed(op.group,child,'left'))put(hi-1,op,[child]);
    for(let k=lo+1;k<hi-1;k++)for(const op of choices.get(k)??[])if(op.fixity==='infix')
      for(const left of build(lo,k))for(const right of build(k+1,hi))
        if(environment.childAllowed(op.group,left,'left')&&environment.childAllowed(op.group,right,'right'))put(k,op,[left,right]);
    const result=[...out.values()];memo.set(key,result);return result;
  }
  const all=build(0,entries.length), unique=new Map<string,GroupingTree>();
  for(const tree of all)unique.set(JSON.stringify(groupingShape(tree)),tree);
  return {status:unique.size===1?'unique':unique.size?'ambiguous':'invalid',trees:[...unique.values()],syntaxAlternatives:all};
}
