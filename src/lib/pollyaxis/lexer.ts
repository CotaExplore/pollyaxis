import { PollyaxisSource, SourceError, type SourceSpan } from './source.ts';
import { requireUnicode18, type Unicode18Tables } from './unicode18-profile.ts';
export type Token = {kind:string; spelling:string; value:string; span:SourceSpan};
export const KEYWORDS = new Set(`let fn axis predicate check forall exists in not and or implies true false module import from as export record variant alias local lambda if else match case operation effects external type entry requires recursive operator prefix infix postfix group associativity precedence above applies proof assumes proves evidence by conclude relation semantics term condition observation`.split(' '));
const operatorChars = '!$%&*+-/<=>?@^|~';
const punctuation = '()[]{},;';
const controls = new Set([0x85,0x2028,0x2029,0x061c,0x200e,0x200f,...Array.from({length:5},(_,i)=>0x202a+i),...Array.from({length:4},(_,i)=>0x2066+i)]);
const scalarArray = (text:string) => [...text];
export function lex(source: PollyaxisSource, suppliedTables?: Unicode18Tables, comments?: Token[]): Token[] {
  const unicode = requireUnicode18(suppliedTables);
  const chars = scalarArray(source.text), result:Token[] = [];
  let i=0;
  const fail=(message:string,start=i,end=start+1):never=>{throw new SourceError(message,source.span(start,end));};
  const emit=(kind:string,start:number,end:number,value?:string)=>result.push({kind,spelling:chars.slice(start,end).join(''),value:value??chars.slice(start,end).join(''),span:source.span(start,end)});
  const at=(p:number,s:string)=>chars.slice(p,p+[...s].length).join('')===s;
  const start=(c:string)=>c==='_'||(unicode.start(c.codePointAt(0)!)&&!unicode.ignorable(c.codePointAt(0)!));
  const cont=(c:string)=>unicode.continue(c.codePointAt(0)!)&&!unicode.ignorable(c.codePointAt(0)!);
  const op=(c:string)=>operatorChars.includes(c)||(unicode.category(c.codePointAt(0)!)==='Sm'&&!start(c));
  for(let j=0;j<chars.length;j++) {
    if(controls.has(chars[j].codePointAt(0)!)) fail('Forbidden source control',j);
    if(chars[j]==='\ufeff'&&j!==0) fail('Byte order mark only permitted at start',j);
  }
  if(chars[0]==='\ufeff') i=1;
  while(i<chars.length){
    const a=i,c=chars[i];
    if(c===' '||c==='\t'||c==='\r'||c==='\n'){i++;continue;}
    if(c==='\ufeff') fail('Byte order mark only permitted at start');
    if(at(i,'//')){const doc=at(i,'///');i+=2;while(i<chars.length&&!['\r','\n'].includes(chars[i]))i++;
      if(comments){const spelling=chars.slice(a,i).join('');comments.push({kind:doc?'DOCUMENTATION':'COMMENT',spelling,value:spelling,span:source.span(a,i)});}
      continue;}
    if(at(i,'/*')){i+=2;let depth=1;while(i<chars.length&&depth){if(at(i,'/*')){depth++;i+=2;}else if(at(i,'*/')){depth--;i+=2;}else i++;}if(depth)fail('Unterminated block comment',a,chars.length);
      if(comments){const spelling=chars.slice(a,i).join('');comments.push({kind:'COMMENT',spelling,value:spelling,span:source.span(a,i)});}
      continue;}
    if(at(i,'*/'))fail('Stray block comment terminator',i,i+2);
    if(c==='`') {i++;const first=i;while(i<chars.length&&chars[i]!=='`')i++;if(i===chars.length)fail('Unterminated escaped identifier',a,i);const name=chars.slice(first,i).join('');if(!name||!start(chars[first])||chars.slice(first+1,i).some(x=>!cont(x)))fail('Invalid escaped identifier',a,i+1);i++;emit('IDENT',a,i,unicode.nfc(name));continue;}
    if(c==='r'&&(chars[i+1]==='"'||chars[i+1]==='#')){
      let p=i+1;while(chars[p]==='#')p++;if(chars[p]==='"'){
        const hashes=p-i-1,closing='"'+'#'.repeat(hashes);i=p+1;const begin=i;while(i<chars.length&&!at(i,closing))i++;if(i===chars.length)fail('Unterminated raw text',a,i);const value=chars.slice(begin,i).join('').replace(/\r\n?|\n/g,'\n');i+=1+hashes;emit('TEXT',a,i,value);continue;
      }
    }
    if(c==='"'||c==="'"){
      const quote=c; i++;let value='';
      while(i<chars.length&&chars[i]!==quote){
        if(chars[i]==='\n'||chars[i]==='\r')fail('Physical newline in literal',a,i+1);
        if(chars[i]!=='\\'){value+=chars[i++];continue;}
        const esc=i++;if(i===chars.length)fail('Incomplete escape',esc,i);
        const mapped:Record<string,string>={'\\':'\\','"':'"',"'":"'",n:'\n',r:'\r',t:'\t','0':'\0'};
        if(chars[i]==='u'&&chars[i+1]==='{'){
          i+=2;const begin=i;while(i<chars.length&&chars[i]!=='}')i++;
          const hex=chars.slice(begin,i).join('');if(i===chars.length||!/^[0-9a-fA-F]{1,6}$/.test(hex))fail('Invalid Unicode escape',esc,Math.min(i+1,chars.length));
          const cp=parseInt(hex,16);if(cp>0x10ffff||(cp>=0xd800&&cp<=0xdfff))fail('Invalid Unicode scalar',esc,i+1);
          value+=String.fromCodePoint(cp);i++;continue;
        }
        if(!(chars[i] in mapped))fail('Unknown escape',esc,i+1);
        value+=mapped[chars[i++]];
      }
      if(i===chars.length)fail('Unterminated literal',a,i);i++;
      if(quote==="'"&&[...value].length!==1)fail('Scalar literal requires exactly one scalar',a,i);
      emit(quote==='"'?'TEXT':'SCALAR',a,i,value);continue;
    }
    if(/[0-9]/.test(c)){
      const rest=chars.slice(i).join('');const match=/^(?:0[xX][0-9a-fA-F]+|0[bB][01]+|0[oO][0-7]+|[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?)/.exec(rest);
      const numeric=match?.[0]??fail('Malformed numeric literal');i+=[...numeric].length;
      const numericContinuation = (scalar: string | undefined) =>
        scalar !== undefined && (/^[0-9_]$/.test(scalar) || unicode.continue(scalar.codePointAt(0)!));
      if (numericContinuation(chars[i])) {
        const incompleteExponent = !/^0[xXbBoO]/.test(rest) &&
          /^[0-9]+(?:\.[0-9]+)?$/.test(numeric) && /^[eE]$/.test(chars[i]);
        if (incompleteExponent) {
          i++;
          if (chars[i] === '+' || chars[i] === '-') i++;
        }
        while (numericContinuation(chars[i])) i++;
        fail('Malformed numeric literal', a, i);
      }
      emit('NUMBER',a,i);continue;
    }
    if(start(c)) {i++;while(i<chars.length&&cont(chars[i]))i++;const normalized=unicode.nfc(chars.slice(a,i).join(''));emit(KEYWORDS.has(normalized)?'KEYWORD':'IDENT',a,i,normalized);continue;}
    if(at(i,'...')){i+=3;emit('ELLIPSIS',a,i);continue;}
    if(at(i,'..')){i+=2;emit('DOTDOT',a,i);continue;}
    if(at(i,'::')){i+=2;emit('DCOLON',a,i);continue;}
    if(c==='.') {i++;emit('DOT',a,i);continue;}
    if(c===':'){i++;emit('COLON',a,i);continue;}
    if(punctuation.includes(c)){i++;emit(c,a,i);continue;}
    if(op(c)){
      i++;while(i<chars.length&&(op(chars[i])||unicode.category(chars[i].codePointAt(0)!)==='Mn')&&!at(i,'//')&&!at(i,'/*')&&!at(i,'*/'))i++;
      if(chars.slice(a,i).some(x=>unicode.ignorable(x.codePointAt(0)!)))fail('Default-ignorable operator',a,i);
      const normalized=unicode.nfc(chars.slice(a,i).join(''));emit(normalized==='='?'EQ':normalized==='->'?'ARROW':'SYMBOL',a,i,normalized);continue;
    }
    fail('Invalid source character');
  }
  emit('EOF',chars.length,chars.length);
  return result;
}
