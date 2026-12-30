import type { SyntaxNode, ParseDiagnostic, ParseResult } from './ast.ts';
import { collectSyntaxInterfaces, type DependencySyntaxModule, type ExternalSyntaxModule } from './syntax-environment.ts';
import { groupChain, type GroupingResult } from './grouping.ts';
import type { Unicode18Tables } from './unicode18.ts';
import { lex } from './lexer.ts';
import { PollyaxisSource } from './source.ts';
/** Static source-grammar checks, not proof, binding resolution, or semantic admission. */
export function validateSourceSyntax(tree:ParseResult,tables?:Unicode18Tables,external:ExternalSyntaxModule[]=[],dependencies:DependencySyntaxModule[]=[],sourceIdentity?:string):{diagnostics:ParseDiagnostic[];groupings:{node:SyntaxNode;result:GroupingResult}[]} {
 const interfaces=collectSyntaxInterfaces(tree,external,tables?.nfc,dependencies,sourceIdentity);
 const out:ParseDiagnostic[]=[...tree.diagnostics];
 const groupings:{node:SyntaxNode;result:GroupingResult}[]=[];
 const report=(code:string,message:string,n:SyntaxNode)=>out.push({code,message,span:n.span,phase:'syntax',judgement:'established-invalidity'});
 function walk(n:SyntaxNode,active:Set<string>):void {
  const children=n.children||[];
  if(n.kind==='quantifier'){
   const binder=children[0],domain=children[1],body=children[2];
   if(binder?.name&&active.has(binder.name))report('E_BINDER_SHADOW',`Overlapping quantifier binder ${binder.name}`,binder);
   if(domain)walk(domain,active);
   if(body)walk(body,new Set([...active,...(binder?.name?[binder.name]:[])]));
   return;
  }
  if(n.kind==='operator-declaration') {
   const arity=n.parameters?.length??0;
   if(arity!==(n.fixity==='infix'?2:1))report('E_OPERATOR_ARITY','Operator parameter count disagrees with its fixity',n);
   if(tables) {
    try {
     const glyph=lex(new PollyaxisSource('operator glyph',n.value??''),tables);
     if(glyph.length!==2||glyph[0].kind!=='SYMBOL'||glyph[0].spelling!==n.value)report('E_OPERATOR_GLYPH','Operator declaration requires exactly one nonstructural symbolic spelling',n);
    } catch {report('E_OPERATOR_GLYPH','Invalid operator spelling',n);}
   } else out.push({code:'E_OPERATOR_GLYPH_UNCHECKED',message:'Glyph validation requires the pinned Unicode tables',span:n.span,phase:'syntax',judgement:'unresolved'});
  }
  if(n.kind==='operator-chain'){
   const ops=children.filter(x=>x.kind==='operator').map(x=>x.value);
   if(ops.filter(x=>x==='implies').length>1||(ops.includes('implies')&&ops.some(x=>x==='and'||x==='or')))
    report('E_IMPLICATION_GROUPING','Implication must be grouped explicitly',n);
   if(interfaces.environment) {
    const result=groupChain(n,interfaces.environment,op=>interfaces.candidates(n,op));groupings.push({node:n,result});
    if(result.status!=='unique')out.push({
      code:'E_OPERATOR_GROUPING',message:result.reason??(result.status==='ambiguous'?'Several syntax trees survive the declared grouping rules':'No syntax tree satisfies the available fixity and grouping rules'),
      span:n.span,phase:'syntax',judgement:result.status==='unresolved'?'unresolved':result.status==='ambiguous'?'established-ambiguity':'established-invalidity'
    });
   }
  }
  for(const child of children)walk(child,active);
 }
 for(const item of tree.items)walk(item,new Set());
 return {diagnostics:[...out,...interfaces.diagnostics],groupings};
}

export function validateSyntax(tree:ParseResult,tables?:Unicode18Tables,external:ExternalSyntaxModule[]=[]):ParseDiagnostic[] {
 return validateSourceSyntax(tree,tables,external).diagnostics;
}
