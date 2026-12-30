/** Source operator elaboration retains resolved identities and original locations. */
import type {SyntaxNode} from './ast.ts';
import type {BindingGraph} from './bindings.ts';
import type {SourceSpan} from './source.ts';
import type {TypeTerm} from './types.ts';
import type {OperatorSelection} from './operators.ts';

export type OperatorTree={kind:'operand';node:SyntaxNode;type:TypeTerm}|{
 kind:'application';source:string;span:SourceSpan;operator:SyntaxNode;origin:string;
 origins:string[];children:OperatorTree[];type:TypeTerm;substitution:Record<string,TypeTerm>;
 logical?:string;selection?:OperatorSelection;
};
export type SourceOperatorCandidate={origin:string;revision:string;definition?:SyntaxNode;
 signature:'solved'|'conflict'|'unresolved';type:Extract<TypeTerm,{tag:'callable'}>;
 substitution:Record<string,TypeTerm>;};
export type SourceOperatorRequest={source:string;node:SyntaxNode;operator:SyntaxNode;
 scope:string;generic:boolean;arguments:OperatorTree[];candidates:SourceOperatorCandidate[];};
export type SourceOperatorResolver=(request:SourceOperatorRequest)=>OperatorSelection;
export type SourceOperatorResolution={source:string;span:SourceSpan;status:OperatorSelection['status'];
 alternatives:number;tree?:OperatorTree;selections:OperatorSelection[];origins:string[];reason?:string;};

/** This is a private Pollyaxis callable AST, not a host language translation. */
export function elaborateOperatorTree(graph:BindingGraph,tree:OperatorTree,scopeNode?:SyntaxNode):SyntaxNode {
 if(tree.kind==='operand')return tree.node;
 const scope=graph.nodeScopes.get(tree.operator)??(scopeNode&&graph.nodeScopes.get(scopeNode));
 const children=tree.children.map(t=>elaborateOperatorTree(graph,t,scopeNode));
 const put=(node:SyntaxNode)=>{if(scope)graph.nodeScopes.set(node,scope);return node;};
 if(tree.logical){
  const op=put({...tree.operator,value:tree.logical}),wrapped=children.map(n=>put({kind:'group',span:n.span,children:[n]}));
  return put({kind:'operator-chain',span:tree.span,logicalOperator:tree.logical,children:tree.logical==='not'?[op,wrapped[0]]:[wrapped[0],op,wrapped[1]]});
 }
 const symbol=graph.symbols.get(tree.origin);
 const target=put({kind:'reference',name:symbol?.name??tree.origin,span:tree.operator.span});
 if(symbol)graph.references.set(target,{status:'resolved',access:[{symbol,representation:true}]});
 const call=put({kind:'call',span:tree.span,children:[target,...children],operatorOrigin:tree.origin});
 graph.callSubstitutions.set(call,new Map(Object.entries(tree.substitution)));
 return call;
}

export function installOperatorApplications(graph:BindingGraph,records:readonly SourceOperatorResolution[]):void {
 const nodes=[...graph.nodeScopes.keys()];
 for(const record of records){
  if(!record.tree||!['selected','conditional'].includes(record.status))continue;
  const node=nodes.find(n=>n.kind==='operator-chain'&&graph.nodeScopes.get(n)?.source===record.source&&n.span.start===record.span.start&&n.span.end===record.span.end);
  if(node)graph.operatorApplications.set(node,elaborateOperatorTree(graph,record.tree,node));
 }
}
