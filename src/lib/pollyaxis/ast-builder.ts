import type { ConcreteNode } from './grammar-parser.ts';
import type { SyntaxNode } from './ast.ts';

const declarations:Record<string,string> = {
  'value-declaration':'let','function-declaration':'fn','axis-declaration':'axis',
  'predicate-declaration':'predicate','check-item':'check','module-declaration':'module',
  'record-declaration':'record','variant-declaration':'variant','alias-declaration':'alias',
  'operation-declaration':'operation','external-declaration':'external','entry-declaration':'entry',
  'recursive-declaration':'recursive','group-declaration':'group-declaration',
  'precedence-declaration':'precedence','operator-declaration':'operator-declaration',
  'proof-declaration':'proof','external-evidence-declaration':'external-evidence',
  'relation-declaration':'relation','term-declaration':'term','condition-declaration':'condition',
  'observation-declaration':'observation',
};
const transparent = new Set(['item','source-item','module-item','local-item','recursive-item',
  'descriptor','result-descriptor','generic-argument','relation-item','pattern-binding']);
const lists = new Set(['parameters','generic-parameters','expression-list','descriptor-list',
  'field-list','constructor-list','field-initialisers','import-list','export-list',
  'effect-list','pattern-bindings','module-body','callable-parameters']);

const cache=new WeakMap<ConcreteNode,SyntaxNode>();
export function buildAst(c:ConcreteNode):SyntaxNode {
  const previous=cache.get(c);if(previous)return previous;
  const result=elaborate(c);cache.set(c,result);return result;
}
/** Structural elaboration only. Every operation and proposition still needs its own checking. */
function elaborate(c:ConcreteNode):SyntaxNode {
  const direct=(name:string)=>c.children.find(n=>n.name===name);
  const directAll=(name:string)=>c.children.filter(n=>n.name===name);
  const terminals=c.children.filter(n=>n.token);
  const meaningful=c.children.filter(n=>!n.token);
  const node=(kind:string,children:SyntaxNode[]=[],fields:Partial<SyntaxNode>={}):SyntaxNode=>
    ({kind,span:c.span,production:c.name,children,...fields});
  if(c.token) {
    const t=c.token;if(t.kind==='RECOVERY_INVALID_ITEM')return node('invalid');
    return node(t.kind==='IDENT'?'identifier':'token',[],{value:t.value,
      ...(t.kind==='IDENT'?{name:t.value,nameSpan:t.span,escaped:t.spelling.startsWith('`')}:{}),literalKind:t.kind});
  }
  if(transparent.has(c.name))return buildAst(meaningful[0] ?? c.children[0]);
  if(c.name==='source')return node('source',meaningful.map(buildAst));
  if(c.name==='reference-name') {
    const segments=terminals.filter(n=>n.token?.kind==='IDENT').map(n=>n.token!.value);
    return node('reference',[],{name:segments.join('::'),value:segments.join('::'),segments,segmentSpans:terminals.filter(n=>n.token?.kind==='IDENT').map(n=>n.span),nameSpan:terminals.find(n=>n.token?.kind==='IDENT')?.span});
  }
  if(c.name==='literal') {
    const t=terminals[0].token!;
    return node('literal',[],{value:t.value,literalKind:t.kind==='KEYWORD'?'BOOLEAN':t.kind,spelling:t.spelling});
  }
  if(c.name==='expression')return buildAst(meaningful[0]);
  if(c.name==='operator-chain') {
    const children=meaningful.map(buildAst);
    return children.length===1?children[0]:node('operator-chain',children);
  }
  if(c.name==='operator') {
    if(direct('qualified-symbol'))return buildAst(direct('qualified-symbol')!);
    return node('operator',[],{value:terminals[0].token!.value});
  }
  if(c.name==='qualified-symbol') {
    return node('operator',[],{value:terminals.find(n=>n.token!.kind==='SYMBOL')!.token!.value,
      qualifier:buildAst(direct('reference-name')!).value});
  }
  if(c.name==='primary'||c.name==='descriptor-atom'||c.name==='grouped-callable-descriptor') {
    const child=buildAst(meaningful[0]);
    return terminals.some(n=>n.token!.value==='(')?node('group',[child]):child;
  }
  if(c.name==='postfix'||c.name==='named-descriptor') {
    let subject=buildAst(meaningful[0]);
    for(const suffix of meaningful.slice(1)) {
      const s=buildAst(suffix);
      const kind=s.kind==='call-suffix'?'call':s.kind==='index-suffix'?'index':s.kind==='generic-suffix'?'generic':'field';
      subject={kind,span:{...subject.span,end:s.span.end},production:suffix.name,children:[subject,...(s.children??[])],
        ...(kind==='field'?{name:s.name,value:s.name}:{})};
    }
    return subject;
  }
  if(c.name==='postfix-suffix')return buildAst(meaningful[0]);
  if(['call-suffix','index-suffix','generic-suffix'].includes(c.name)) {
    const list=direct('expression-list');
    return node(c.name,list?(buildAst(list).children??[]):meaningful.map(buildAst));
  }
  if(c.name==='field-suffix') {
    return node(c.name,[],{name:terminals.find(n=>n.token!.kind==='IDENT')!.token!.value});
  }
  if(lists.has(c.name)) {
    // callable-parameters wraps either the all-named or all-unnamed list.
    if(c.name==='callable-parameters')return buildAst(meaningful[0]);
    return node(c.name,meaningful.map(buildAst));
  }
  if(['parameter','generic-parameter','field','constructor','field-initialiser','proof-assumption','evidence-step'].includes(c.name)) {
    const name=terminals.find(n=>n.token!.kind==='IDENT')?.token!.value;
    const children=meaningful.map(buildAst);
    const result=node(c.name,children,{name,nameSpan:terminals.find(n=>n.token?.kind==='IDENT')?.span});
    if(direct('descriptor'))result.annotation=buildAst(direct('descriptor')!);
    if(direct('expression'))result.body=buildAst(direct('expression')!);
    if(direct('parameters'))result.parameters=buildAst(direct('parameters')!).children;
    return result;
  }
  if(c.name==='quantified-expression') {
    const binder=buildAst(terminals.find(n=>n.token!.kind==='IDENT')!);
    const domain=buildAst(direct('operator-chain')!),body=buildAst(direct('quantified-body')!);
    return node('quantifier',[binder,domain,body],{value:direct('quantifier')!.children[0].token!.value,name:binder.name});
  }
  if(c.name==='quantified-body') {
    const child=buildAst(meaningful[0]);
    const nots=terminals.filter(n=>n.token!.value==='not').map(n=>({kind:'operator',value:'not',span:n.span,children:[]}));
    return nots.length?node('operator-chain',[...nots,child]):child;
  }
  if(c.name==='local-expression') {
    const items=directAll('local-item').map(buildAst),body=buildAst(direct('expression')!);
    return node('local',[...items,body],{items,body});
  }
  if(c.name==='if-expression')return node('if',directAll('expression').map(buildAst));
  if(c.name==='match-expression')return node('match',meaningful.map(buildAst));
  if(c.name==='match-arm')return node('match-arm',meaningful.map(buildAst),{category:terminals[0].token!.value});
  if(c.name==='record-expression')return node('record-expression',meaningful.map(buildAst));
  if(c.name==='lambda-expression'||c.name==='unannotated-callable-descriptor') {
    const result=node(c.name==='lambda-expression'?'lambda':'callable-descriptor',meaningful.map(buildAst));
    result.category=terminals[0].token!.value==='operation'?'operation':'fn';
    const parameters=direct('parameters')??direct('callable-parameters');
    result.parameters=parameters?(buildAst(parameters).children??[]):[];
    result.result=buildAst(direct('result-descriptor')!);
    if(direct('obligation-clause'))result.contract=buildAst(direct('obligation-clause')!);
    if(direct('expression'))result.body=buildAst(direct('expression')!);
    return result;
  }
  if(c.name==='callable-descriptor') {
    const base=buildAst(direct('unannotated-callable-descriptor')!);
    const clause=direct('obligation-clause');
    return {...base,span:c.span,...(clause?{contract:buildAst(clause),children:[...(base.children??[]),buildAst(clause)]}:{})};
  }
  if(c.name==='obligation-clause'||c.name==='applicability-clause') {
    return node(c.name,meaningful.map(buildAst),{mode:terminals.some(n=>n.token!.value==='...')?'partial':'complete'});
  }
  if(c.name==='obligation-entry')return buildAst(direct('expression')!);
  if(c.name==='import-entry'||c.name==='export-entry') {
    return node(c.name,[buildAst(direct('reference-name')!)],{
      name:buildAst(direct('reference-name')!).value,
      nameSpan:buildAst(direct('reference-name')!).nameSpan,
      alias:terminals.some(n=>n.token?.value==='as')?terminals.filter(n=>n.token!.kind==='IDENT').at(-1)?.token!.value:undefined,
      aliasSpan:terminals.some(n=>n.token?.value==='as')?terminals.filter(n=>n.token!.kind==='IDENT').at(-1)?.span:undefined,
      activation:terminals.some(n=>n.token!.value==='operator'),
      representation:terminals.some(n=>n.token!.value==='..')});
  }
  if(c.name==='import-declaration') {
    const namespace=buildAst(direct('reference-name')!).value!;
    return node('import',meaningful.map(buildAst),{namespace,
      category:terminals[0].token!.value==='from'?'selected':'namespace',
      alias:terminals.some(n=>n.token?.value==='as')?terminals.filter(n=>n.token!.kind==='IDENT').at(-1)?.token!.value:undefined,
      aliasSpan:terminals.some(n=>n.token?.value==='as')?terminals.filter(n=>n.token!.kind==='IDENT').at(-1)?.span:undefined});
  }
  if(c.name==='export-declaration')return node('export',direct('export-list')?(buildAst(direct('export-list')!).children??[]):[]);
  if(c.name==='group-declaration') {
    const name=terminals.find(n=>n.token!.kind==='IDENT')!.token!.value;
    return node('group-declaration',[],{name,nameSpan:terminals.find(n=>n.token?.kind==='IDENT')?.span,association:direct('association')!.children[0].token!.value});
  }
  if(c.name==='fixity')return node('fixity',[],{value:terminals[0].token!.value});
  if(declarations[c.name]) {
    const children=meaningful.map(buildAst);
    const name=terminals.find(n=>n.token!.kind==='IDENT')?.token!.value;
    const out=node(declarations[c.name],children,{name,nameSpan:terminals.find(n=>n.token?.kind==='IDENT')?.span});
    if(direct('generic-parameters'))out.genericParameters=buildAst(direct('generic-parameters')!).children;
    if(direct('parameters'))out.parameters=buildAst(direct('parameters')!).children;
    const desc=direct('result-descriptor')??direct('descriptor');
    if(desc)out.result=buildAst(desc);
    if(direct('expression'))out.body=buildAst(direct('expression')!);
    if(direct('obligation-clause'))out.contract=buildAst(direct('obligation-clause')!);
    if(c.name==='recursive-declaration') {
      out.contract=out.body;out.items=directAll('recursive-item').map(buildAst);
    }
    if(c.name==='module-declaration') {
      const reference=buildAst(direct('reference-name')!);out.name=reference.value;out.nameSpan=reference.nameSpan;out.segments=reference.segments;out.segmentSpans=reference.segmentSpans;out.items=buildAst(direct('module-body')!).children;
    }
    if(c.name==='operator-declaration') {
      out.value=terminals.find(n=>n.token!.kind==='TEXT')!.token!.value;
      out.fixity=buildAst(direct('fixity')!).value;
      out.groupName=buildAst(direct('reference-name')!).value;
    }
    if(c.name==='external-declaration'){out.category=terminals[1].token!.value;out.value=terminals.find(n=>n.token?.kind==='TEXT')?.token!.value;}
    if(c.name==='external-evidence-declaration')out.value=terminals.find(n=>n.token?.kind==='TEXT')?.token!.value;
    if(c.name==='relation-declaration')out.namespace=buildAst(direct('reference-name')!).value;
    return out;
  }
  return node(c.name,meaningful.map(buildAst));
}
