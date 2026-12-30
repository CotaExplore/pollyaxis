import { POLLYAXIS_PROFILE, type SourceSpan } from './source.ts';
import { GRAMMAR_METADATA } from './grammar-data.ts';
export const SOURCE_AUTHORITY = Object.freeze({normativeSpecification: GRAMMAR_METADATA.authority, normativeSha256: GRAMMAR_METADATA.authoritySha256, processingSpecificationSha256: GRAMMAR_METADATA.specificationSha256, grammarSha256: GRAMMAR_METADATA.grammarSha256, unicode:'18.0.0' as const});
export type Phase='lexical'|'syntax'|'binding'|'kind'|'type'|'applicability'|'contract'|'evidence'|'recursion'|'effect'|'execution'|'engine';
export type Judgement='established-invalidity'|'established-contradiction'|'established-ambiguity'|'unresolved'|'engine-failure';
export type Diagnostic = {
  schema:'pollyaxis.diagnostic/1';profile:typeof POLLYAXIS_PROFILE;authority:typeof SOURCE_AUTHORITY;code:string;phase:Phase;judgement:Judgement;
  primary:{source:string;span:SourceSpan};related:{source:string;span:SourceSpan;role:string}[];
  message:string;obligations:unknown[];evidence:unknown[];dependencies:string[];
  capability?:{kind:string;detail:string};
};
export function diagnostic(source:string,span:SourceSpan,code:string,phase:Phase,judgement:Judgement,message:string):Diagnostic {
  return {schema:'pollyaxis.diagnostic/1',profile:POLLYAXIS_PROFILE,authority:SOURCE_AUTHORITY,code,phase,judgement,
    primary:{source,span},related:[],message,obligations:[],evidence:[],dependencies:[]};
}

/** K.5 identity is independent of the route or display order. */
export function diagnosticReference(d:Diagnostic):string {
  const {source,span}=d.primary;
  return JSON.stringify([d.schema,d.profile,source,span.start,span.end,d.code,d.phase,d.judgement,d.message]);
}
export function linkCause(effect:Diagnostic,cause:Diagnostic):void {
  const ref=diagnosticReference(cause);
  if(ref===diagnosticReference(effect)||effect.dependencies.includes(ref))return;
  effect.dependencies.push(ref);
  effect.related.push({...cause.primary,role:'causal diagnostic'});
}
