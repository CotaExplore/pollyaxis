import type { SourceSpan } from './source.ts';
/** All semantic children occur once in children; named fields are accessors to them. */
export type SyntaxNode = {
  kind: string; span: SourceSpan; syntaxFailureSpan?: SourceSpan; nameSpan?: SourceSpan; aliasSpan?: SourceSpan; name?: string; value?: string; children?: SyntaxNode[];
  production?: string; escaped?: boolean; literalKind?: string; qualifier?: string;
  body?: SyntaxNode; result?: SyntaxNode; annotation?: SyntaxNode; contract?: SyntaxNode;
  parameters?: SyntaxNode[]; genericParameters?: SyntaxNode[]; items?: SyntaxNode[];
  association?: string; fixity?: string; groupName?: string; namespace?: string;
  alias?: string; representation?: boolean; activation?: boolean; category?: string;
  segments?: string[]; segmentSpans?: SourceSpan[]; mode?: 'complete' | 'partial';
  [key: string]: unknown;
};
export type ParseDiagnostic = { code: string; message: string; span: SourceSpan; phase: 'syntax'; source?:string; judgement?: 'established-invalidity' | 'established-ambiguity' | 'unresolved'; related?: SourceSpan[] };
export type ParseResult = { kind: 'source'; span: SourceSpan; items: SyntaxNode[]; diagnostics: ParseDiagnostic[]; profile?: string };
