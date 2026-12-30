import { loadConfusables, warnConfusableBindings, type ConfusableWarning } from './confusables.ts';
import { lex, type Token } from './lexer.ts';
import { parseGrammar, parseRecoveredGrammar, parseItemFragment, AnalysisLimit, type GrammarOptions, type ItemContext } from './grammar-parser.ts';
import { buildAst } from './ast-builder.ts';
import { validateSourceSyntax } from './validate.ts';
import { PollyaxisSource, SourceError, POLLYAXIS_PROFILE, type SourceSpan } from './source.ts';
import { diagnostic, SOURCE_AUTHORITY, type Diagnostic } from './diagnostics.ts';
import type { SyntaxNode, ParseResult } from './ast.ts';
import { MissingUnicode18Data, requireUnicode18, type Unicode18Tables } from './unicode18-profile.ts';
import type { ExternalSyntaxModule, DependencySyntaxModule } from './syntax-environment.ts';
import { groupingShape, type GroupingResult } from './grouping.ts';

export type SourceProcessingResult = {
  profile:typeof POLLYAXIS_PROFILE;authority:typeof SOURCE_AUTHORITY;source:string;sourceSha256:string;
  status:'valid-source'|'invalid-source'|'unresolved'|'engine-failure';
  semanticAdmission:'not-checked';confusableWarnings:ConfusableWarning[];items:SyntaxNode[];tokens:Token[];comments:Token[];
  diagnostics:Diagnostic[];groupings:{node:SyntaxNode;result:GroupingResult}[];
  productions:string[];coverage:{parsed:SourceSpan[];invalid:SourceSpan[];unchecked:SourceSpan[]};
};
// A supplied field or tag is an identifier value (including escaped
// keywords). Keep the lexer's admitted interpreter off the public result.
// Reconstructed source objects cannot select the host Unicode release.
const identifierTables=new WeakMap<SourceProcessingResult,Pick<Unicode18Tables,'start'|'continue'|'ignorable'|'nfc'>>();
export function suppliedIdentifier(source:SourceProcessingResult|undefined,raw:string):string|null|undefined {
 const unicode=source&&identifierTables.get(source);
 if(!unicode)return undefined;
 if(!raw)return null;
 let first=true;
 for(const c of raw){
  const cp=c.codePointAt(0)!;
  if(unicode.ignorable(cp)||!(first?c==='_'||unicode.start(cp):unicode.continue(cp)))return null;
  first=false;
 }
 return unicode.nfc(raw);
}
export type SourceOptions=GrammarOptions&{recover?:boolean;maxRecoveryItems?:number;maxRecoveryAttempts?:number;maxDiagnostics?:number;externalSyntax?:ExternalSyntaxModule[];dependencyModules?:DependencySyntaxModule[];maxSourceBytes?:number;confusablesDirectory?:string};
const whole=(source:PollyaxisSource):SourceSpan=>({start:0,end:source.bytes.length,line:1,column:0});

/** Compute boundaries on original tokens. Nested separators, including those
 * inside contextual generic applications, never end the containing item. */
const starters: Record<ItemContext, ReadonlySet<string>> = {
  'source-item': new Set('module entry let fn axis predicate check import from export record variant alias operation external recursive group precedence operator proof relation'.split(' ')),
  'module-item': new Set('let fn axis predicate check import from export record variant alias operation external recursive group precedence operator proof relation'.split(' ')),
  'local-item': new Set(['let','fn','predicate','check','recursive','proof']),
  'recursive-item': new Set(['let','fn','predicate','check']),
  'relation-item': new Set(['term','condition','observation']),
};
function recoveryChunks(tokens:Token[],context:ItemContext):Token[][] {
  const chunks:Token[][]=[];
  const stack:string[]=[];
  const expected:Record<string,string>={'(':')','[':']','{':'}'};
  let begin=0, damaged=false, operatorBody=false, groupSeen=false;
  function flush(end:number) {
    if(end>begin)chunks.push(tokens.slice(begin,end));
    begin=end;operatorBody=false;groupSeen=false;
  }
  for(let i=0;i<tokens.length;i++) {
    const t=tokens[i],prev=tokens[i-1],first=tokens[begin];
    if(damaged)break;
    if(!stack.length){
      if(t.kind===';'){flush(i+1);continue;}
      if(t.kind==='EQ')operatorBody=true;
      if(i>begin && t.kind==='KEYWORD' && starters[context].has(t.value)) {
        const head=first.kind==='KEYWORD'?first.value:'';
        const callable=['fn','operation'].includes(t.value) &&
          (['COLON','ARROW'].includes(prev.kind) ||
           (head==='alias'&&prev.kind==='EQ') || (head==='external'&&i===begin+1));
        const clause=t.value==='group'&&head==='operator'&&!operatorBody&&!groupSeen;
        if(clause)groupSeen=true;
        const selected=t.value==='import'&&head==='from'&&!tokens.slice(begin+1,i).some(x=>x.kind==='KEYWORD'&&x.value==='import');
        if(!callable&&!clause&&!selected)flush(i);
      }
    }
    if(Object.hasOwn(expected,t.kind))stack.push(expected[t.kind]);
    else if([')',']','}'].includes(t.kind)){if(stack.pop()!==t.kind)damaged=true;}
    else if(t.kind==='SYMBOL'&&t.spelling==='<'&&prev?.kind==='DCOLON')stack.push('>');
    else if(t.kind==='SYMBOL'){
      for(const scalar of t.spelling){if(scalar!=='>'||stack.at(-1)!=='>')break;stack.pop();}
    }
  }
  flush(tokens.length);
  return chunks;
}

/** Only matched braces of candidate item lists are considered. A complete
 * parse of the outer skeleton below must confirm every proposed context. */
function containers(tokens:Token[]) {
  const stack:{open:number;close:string;context?:ItemContext}[]=[];
  const pairs:{open:number;end:number;context:ItemContext}[]=[];
  const matches=new Map<number,number>();
  const expected:Record<string,string>={'(':')','[':']','{':'}'};
  for(let i=0;i<tokens.length;i++){
    const token=tokens[i];
    if(Object.hasOwn(expected,token.kind)){
      let context:ItemContext|undefined;
      if(token.kind==='{'){
        let j=i-1;
        if(tokens[j]?.kind==='IDENT'){
          j--;while(tokens[j]?.kind==='DCOLON'&&tokens[j-1]?.kind==='IDENT')j-=2;
        }else if(tokens[j]?.kind===')')j=(matches.get(j)??0)-1;
        if(tokens[j]?.kind==='KEYWORD'){
          switch(tokens[j].value){
            case 'module':context='module-item';break;
            case 'local':context='local-item';break;
            case 'recursive':context='recursive-item';break;
            case 'semantics':context='relation-item';break;
          }
        }
      }
      stack.push({open:i,close:expected[token.kind],context});
    }else if([')',']','}'].includes(token.kind)){
      const top=stack.pop();if(top?.close!==token.kind)return [];
      matches.set(i,top.open);
      if(top.context)pairs.push({open:top.open,end:i,context:top.context});
    }
  }
  return stack.length?[]:pairs;
}
function eofAfter(tokens:Token[],fallback:Token,source:PollyaxisSource):Token {
  const last=tokens.at(-1);if(!last)return fallback;
  return {kind:'EOF',value:'',spelling:'',span:source.byteSpan(last.span.end,last.span.end)};
}

export async function processSource(id:string,input:Uint8Array|string,tables:Unicode18Tables,options:SourceOptions={}):Promise<SourceProcessingResult> {
  const inputBytes=typeof input==='string'?new TextEncoder().encode(input):new Uint8Array(input);
  const digest=await globalThis.crypto.subtle.digest('SHA-256',new Uint8Array(inputBytes));
  const sourceSha256=[...new Uint8Array(digest)].map(x=>x.toString(16).padStart(2,'0')).join('');
  const result:SourceProcessingResult={profile:POLLYAXIS_PROFILE,authority:SOURCE_AUTHORITY,source:id,sourceSha256,status:'valid-source',semanticAdmission:'not-checked',confusableWarnings:[],
    items:[],tokens:[],comments:[],diagnostics:[],groupings:[],productions:[],coverage:{parsed:[],invalid:[],unchecked:[]}};
  // Supplied labels need the same admitted interpreter even when decoding
  // fails before tokenisation. Keep encoding and lexical diagnostics primary.
  try {
    const unicode=requireUnicode18(tables);
    identifierTables.set(result,{start:unicode.start,continue:unicode.continue,ignorable:unicode.ignorable,nfc:unicode.nfc});
  } catch(error) {
    // The lexer reports unavailable data at its ordinary source boundary.
    if(!(error instanceof MissingUnicode18Data))throw error;
  }
  let source:PollyaxisSource;
  try{source=new PollyaxisSource(id,typeof input==='string'?input:inputBytes);}
  catch(error) {
    if(!(error instanceof SourceError))throw error;
    result.status='invalid-source';result.diagnostics.push(diagnostic(id,error.span,'E_SOURCE_ENCODING','lexical','established-invalidity',error.message));
    result.coverage.invalid.push(error.span);result.coverage.unchecked.push({start:0,end:inputBytes.length,line:1,column:0});return result;
  }
  if(source.bytes.length>(options.maxSourceBytes??1000000)) {
    result.status='unresolved';const d=diagnostic(id,whole(source),'E_ANALYSIS_LIMIT','engine','unresolved','Source exceeds the configured processing budget');
    d.capability={kind:'resource-limit',detail:`maxSourceBytes=${options.maxSourceBytes??1000000}`};result.diagnostics.push(d);result.coverage.unchecked.push(whole(source));return result;
  }
  try{
    result.tokens=lex(source,tables,result.comments);
  }
  catch(error) {
    if(error instanceof SourceError) {
      result.status='invalid-source';result.diagnostics.push(diagnostic(id,error.span,'E_LEXICAL','lexical','established-invalidity',error.message));
      result.coverage.invalid.push(error.span);result.coverage.unchecked.push(whole(source));return result;
    }
    if(error instanceof MissingUnicode18Data) {
      result.status='unresolved';const d=diagnostic(id,whole(source),'E_UNICODE_DATA','engine','unresolved',error.message);
      d.capability={kind:'missing-or-invalid-input',detail:'Pinned Unicode data not admitted'};result.diagnostics.push(d);
    } else {
      result.status='engine-failure';result.diagnostics.push(diagnostic(id,whole(source),'E_ENGINE','engine','engine-failure',String(error)));
    }
    result.coverage.unchecked.push(whole(source));return result;
  }
  function parse(tokens:Token[]):SyntaxNode[] {
    const parsed=parseGrammar(tokens,options),asts=parsed.trees.map(buildAst);
    result.productions=[...new Set([...result.productions,...parsed.productions])].sort();
    const unique=new Map(asts.map(ast=>[JSON.stringify(ast),ast]));
    if(unique.size!==1){
      const d=diagnostic(id,asts[0].span,'E_GRAMMAR_AMBIGUITY','syntax','established-ambiguity','Several distinct source syntax trees remain');
      d.evidence=[...unique.values()];result.diagnostics.push(d);result.coverage.invalid.push(asts[0].span);return [{kind:'invalid',span:asts[0].span,children:[]}];
    }
    return unique.values().next().value!.children??[];
  }
  // Recognise each real member independently. Context-tagged private leaves
  // stand for exactly those spans while validating the enclosing grammar.
  // Reattach parsed nodes only if the skeleton has a unique interpretation.
  type Failure={span:SourceSpan;cause:SourceError};
  type Member={node:SyntaxNode;failures:Failure[];productions:string[]};
  const members=new Map<number,Member>();
  const nextToken=new Map(result.tokens.slice(0,-1).map((t,i)=>[t.span.end,result.tokens[i+1]]));
  let remaining=options.maxRecoveryItems??10000;
  function member(chunk:Token[],context:ItemContext):Member {
    if(remaining--<=0)throw new AnalysisLimit('Source recovery item budget reached');
    const span={...chunk[0].span,end:chunk.at(-1)!.span.end};
    const sequence=context!=='relation-item'&&chunk.at(-1)!.kind===';'?chunk.slice(0,-1):chunk;
    const end=eofAfter(sequence,result.tokens.at(-1)!,source);
    const input=[...sequence,end];
    const nested=sequence.filter(t=>t.kind==='RECOVERY_INVALID_ITEM');
    try{
      if(!sequence.length)throw new SourceError('Empty item',span);
      const parsed=nested.length?parseRecoveredGrammar(input,options,context):parseItemFragment(input,context,options);
      const trees=parsed.trees.map(buildAst);
      const unique=new Map(trees.map(n=>[JSON.stringify(n),n]));
      if(unique.size!==1)throw new SourceError('Ambiguous containing item',span);
      const node=trees[0],failures:Failure[]=[],productions=new Set(parsed.productions);
      const pending=[node];
      let restored=0;
      while(pending.length){
        const n=pending.pop()!;
        if(n.kind!=='invalid'){pending.push(...(n.children??[]));continue;}
        const child=members.get(n.span.start);
        if(!child)throw new SourceError('Unrecognised containing item',span);
        Object.assign(n,child.node);
        failures.push(...child.failures);
        for(const p of child.productions)productions.add(p);
        restored++;
      }
      if(restored!==nested.length)throw new SourceError('Incomplete containing item',span);
      return {node,failures,productions:[...productions]};
    }catch(error){
      if(!(error instanceof SourceError))throw error;
      // Preserve the actual boundary, including intervening comments, whitespace
      // and the closing delimiter or keyword of the next independent member.
      const boundary=nextToken.get(end.span.start);
      const cause=sequence.length&&boundary&&error.span.start===end.span.start
        ?new SourceError(error.message.replace('found end of source','found '+(boundary.kind==='EOF'?'end of source':JSON.stringify(boundary.spelling))),boundary.span):error;
      return {node:{kind:'invalid',span,syntaxFailureSpan:cause.span,children:[]},failures:[{span,cause}],productions:[]};
    }
  }
  let uncheckedFrom:number|undefined;
  function recoverItem(chunk:Token[]):Member {
    const replacements=new Map<number,{end:number;tokens:Token[]}>();
    function slice(start:number,end:number) {
      const out:Token[]=[];
      for(let i=start;i<end;i++){
        const list=replacements.get(i);
        if(list){out.push(...list.tokens);i=list.end-1;}else out.push(chunk[i]);
      }
      return out;
    }
    for(const {open,end,context} of containers(chunk)){
      const parts=recoveryChunks(slice(open+1,end),context);
      if(!parts.length)continue;
      // Recover a prefix only within a grammar-confirmed module. Validate
      // the enclosing skeleton before publishing any of its bindings.
      const children:Member[]=[];
      let reports=result.diagnostics.length;
      for(const part of parts){
        if(context==='module-item'&&reports>=(options.maxDiagnostics??Infinity)){
          uncheckedFrom=part[0].span.start;
          break;
        }
        const child=member(part,context);
        children.push(child);
        reports+=child.failures.length;
      }
      // K.4 requires a nonempty recursive body. Damage alone cannot supply it.
      if(context==='recursive-item'&&!children.some(c=>c.node.kind!=='invalid'&&!c.failures.length)){
        for(const start of replacements.keys())if(start>open&&start<end)replacements.delete(start);
        continue;
      }
      const tokens=parts.slice(0,children.length).map((part,i)=>{
        const span={...part[0].span,end:part.at(-1)!.span.end};
        members.set(span.start,children[i]);
        return {kind:'RECOVERY_INVALID_ITEM',spelling:'',value:context,span};
      });
      replacements.set(open+1,{end,tokens});
    }
    const recovered=member(slice(0,chunk.length),'source-item');
    // A rejected container has no interior scope. Keep the original error
    // position instead of the location of any private recognition marker.
    if(recovered.node.kind==='invalid'&&replacements.size){
      const input=[...chunk,eofAfter(chunk,result.tokens.at(-1)!,source)];
      try{parseGrammar(input,options);}catch(e){
        if(!(e instanceof SourceError))throw e;
        recovered.failures[0].cause=e;recovered.node.syntaxFailureSpan=e.span;
      }
    }
    return recovered;
  }
  function limit(error:AnalysisLimit,span:SourceSpan) {
    const d=diagnostic(id,span,'E_ANALYSIS_LIMIT','engine','unresolved',error.message);
    d.capability={kind:'resource-limit',detail:error.message};result.diagnostics.push(d);result.coverage.unchecked.push(span);
  }
  try{result.items=parse(result.tokens);}
  catch(error) {
    if(error instanceof AnalysisLimit)limit(error,whole(source));
    else if(error instanceof SourceError) {
      if(options.recover===false){result.diagnostics.push(diagnostic(id,error.span,'E_SYNTAX','syntax','established-invalidity',error.message));result.coverage.invalid.push(whole(source));}
      else {
        const chunks=recoveryChunks(result.tokens.slice(0,-1),'source-item');
        let attempts=0;
        for(const chunk of chunks) {
          const exhausted=attempts>=(options.maxRecoveryAttempts??Infinity)?'Recovery attempt':
            result.diagnostics.length>=(options.maxDiagnostics??Infinity)?'Diagnostic reporting':undefined;
          if(exhausted){
            limit(new AnalysisLimit(exhausted+' budget reached'),source.byteSpan(chunk[0].span.start,source.bytes.length));
            break;
          }
          attempts++;
          const span={...chunk[0].span,end:chunk.at(-1)!.span.end};
          try {
            const recovered=recoverItem(chunk);
            // A local/recursive body is atomic if its container cannot be
            // validated independently. Never publish an unchecked binding.
            const room=(options.maxDiagnostics??Infinity)-result.diagnostics.length;
            if(recovered.failures.length>room){
              const failed=recovered.failures.sort((a,b)=>a.span.start-b.span.start).slice(0,room);
              for(const f of failed){
                result.diagnostics.push(diagnostic(id,f.cause.span,'E_SYNTAX','syntax','established-invalidity',f.cause.message));
                result.coverage.invalid.push(f.span);
              }
              limit(new AnalysisLimit('Diagnostic reporting budget reached'),source.byteSpan(span.start,source.bytes.length));
              break;
            }
            result.items.push(recovered.node);
            result.productions=[...new Set([...result.productions,...recovered.productions])].sort();
            for(const f of recovered.failures){
              result.diagnostics.push(diagnostic(id,f.cause.span,'E_SYNTAX','syntax','established-invalidity',f.cause.message));
              result.coverage.invalid.push(f.span);
            }
            if(uncheckedFrom!==undefined){
              limit(new AnalysisLimit('Diagnostic reporting budget reached'),source.byteSpan(uncheckedFrom,source.bytes.length));
              break;
            }
          } catch(cause) {
            if(cause instanceof AnalysisLimit){limit(cause,source.byteSpan(span.start,source.bytes.length));break;}
            else throw cause;
          }
        }
        if(!result.diagnostics.some(d=>d.code==='E_SYNTAX')&&!(result.coverage.unchecked.length&&(options.maxRecoveryAttempts!==undefined||options.maxDiagnostics!==undefined))){
          result.diagnostics.push(diagnostic(id,error.span,'E_SYNTAX','syntax','established-invalidity',error.message));
          if(!result.coverage.unchecked.length)result.coverage.invalid.push(whole(source));
        }
      }
    }else {result.diagnostics.push(diagnostic(id,whole(source),'E_ENGINE','engine','engine-failure',String(error)));result.coverage.unchecked.push(whole(source));}
  }
  result.coverage.invalid.sort((a,b)=>a.start-b.start);
  // Parsed coverage cannot include a rejected nested item.
  result.coverage.parsed=result.items.filter(n=>n.kind!=='invalid').flatMap(n=>{
    let spans=[n.span];for(const cut of [...result.coverage.invalid,...result.coverage.unchecked])spans=spans.flatMap(s=>cut.start>=s.end||cut.end<=s.start?[s]:[...(cut.start>s.start?[source.byteSpan(s.start,cut.start)]:[]),...(cut.end<s.end?[source.byteSpan(cut.end,s.end)]:[])]);
    return spans;
  });
  const tree:ParseResult={kind:'source',profile:POLLYAXIS_PROFILE,span:whole(source),items:result.items.filter(n=>n.kind!=='invalid'),diagnostics:[]};
  try {
    const checked=validateSourceSyntax(tree,tables,options.externalSyntax,options.dependencyModules,id);result.groupings=checked.groupings;
    for(const d of checked.diagnostics) {
      const full=diagnostic(d.source??id,d.span,d.code,'syntax',d.judgement??'established-invalidity',d.message);
      if(d.code==='E_OPERATOR_GROUPING'){
        const group=checked.groupings.find(g=>g.node.span.start===d.span.start&&g.node.span.end===d.span.end);
        if(group)full.evidence=group.result.trees.map(groupingShape);
      }
      full.related=(d.related??[]).map(span=>({source:id,span,role:'related syntax'}));result.diagnostics.push(full);
    }
  }catch(error){
    if(error instanceof AnalysisLimit)limit(error,whole(source));
    else {result.diagnostics.push(diagnostic(id,whole(source),'E_ENGINE','engine','engine-failure',(error as Error).message));result.coverage.unchecked.push(whole(source));}
  }
  if(options.confusablesDirectory){
    try{if(!tables.nfd)throw new MissingUnicode18Data("Pinned canonical decomposition is required for confusable diagnostics");const mappings=loadConfusables(options.confusablesDirectory);result.confusableWarnings=warnConfusableBindings(result.items,mappings,tables.nfc,tables.nfd);}
    catch(error){const d=diagnostic(id,whole(source),'E_CONFUSABLE_DATA','engine','unresolved',String(error));d.capability={kind:'missing-or-invalid-input',detail:'Confusables data could not be validated'};result.diagnostics.push(d);}
  }
  result.diagnostics.sort((a,b)=>a.primary.span.start-b.primary.span.start||a.code.localeCompare(b.code));
  if(result.diagnostics.some(d=>d.judgement.startsWith('established-')))result.status='invalid-source';
  else if(result.diagnostics.some(d=>d.judgement==='engine-failure'))result.status='engine-failure';
  else if(result.diagnostics.length)result.status='unresolved';
  return result;
}
