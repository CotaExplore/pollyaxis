import { lex, type Token } from './lexer.ts';
import { PollyaxisSource, SourceError, POLLYAXIS_PROFILE, type SourceSpan } from './source.ts';
import type { Unicode18Tables } from './unicode18.ts';
import { parseGrammar, type GrammarOptions, type ConcreteNode } from './grammar-parser.ts';
import { buildAst } from './ast-builder.ts';
import type { SyntaxNode, ParseDiagnostic } from './ast.ts';
export type Expression = SyntaxNode;
export type Item = SyntaxNode;
export type ParseResult = {kind:'source'; profile:typeof POLLYAXIS_PROFILE; span:SourceSpan; items:Item[]; tokens:Token[];
 diagnostics:ParseDiagnostic[]; concrete:ConcreteNode; productions:string[]; states:number};
/** Recognise the entire K.4 grammar. Interpretation and operator grouping are separate judgements. */
export function parseSource(source:PollyaxisSource,tables:Unicode18Tables,options:GrammarOptions={}):ParseResult {
 const tokens=lex(source,tables), result=parseGrammar(tokens,options);
 const asts=result.trees.map(buildAst);
 const keys=new Map(asts.map((ast,index)=>[JSON.stringify(ast),index]));
 if(keys.size!==1)throw new SourceError('Ambiguous source grammar: several distinct syntax trees remain',result.trees[0].span);
 const index=keys.values().next().value as number;
 const ast=asts[index];
 return {kind:'source',profile:POLLYAXIS_PROFILE,span:ast.span,items:ast.children??[],tokens,diagnostics:[],
  concrete:result.trees[index],productions:result.productions,states:result.states};
}
