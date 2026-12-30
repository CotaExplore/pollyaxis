/** Appendix K.5.1: strict, finite propositional certificate profile.
 * The independent consumer supplies target, trust policy, and assumption schema.
 */
import {verifyProof,kernelRuleReference,type ProofContext,type ProofNode,type ProofRule,type ProofResult,type ProofData} from './proof-kernel.ts';
import {formulaEqual,formulaScopes,validateFormula,validateTerm,validateDomain,validateEquality,type Formula,type Term,type DomainReference,type EqualityReference} from './propositions.ts';
export const CERTIFICATE_SCHEMA='pollyaxis.finite-proof/1';
export type CertificateExpectation={profile:string;scope:string;target:string;conclusion:Formula;assumptions:Record<string,Formula>;allowedRoots:ReadonlySet<string>;trusted:Record<string,Formula>};
export type CertificateOutcome=ProofResult&{schema:string;profile:string;scope:string;derivation?:{nodes:ProofNode[];target:string}};
const keysEqual=(value:Record<string,unknown>,fields:string[])=>Object.keys(value).length===fields.length&&fields.every(key=>Object.hasOwn(value,key));
const record=(v:unknown):v is Record<string,unknown>=>!!v&&typeof v==='object'&&!Array.isArray(v);
class CertificateBudgetError extends Error {}
class UnsupportedCertificateRule extends Error {}

/** This parser rejects repeated JSON keys before JSON.parse can discard them.
 * It rejects isolated surrogate escapes and raw non-scalar text as well.
 */
export function parseStrictJson(bytes:Uint8Array|string):unknown {
 const src=typeof bytes==='string'?bytes:new TextDecoder('utf-8',{fatal:true}).decode(bytes);
 if(src.charCodeAt(0)===0xfeff)throw Error('Unexpected BOM in certificate JSON');
 let i=0;const skip=()=>{while(/[\t\n\r ]/.test(src[i]??'\0')&&i<src.length)i++;};
 const string=():string=>{const begin=i;if(src[i++]!=='"')throw Error('Expected JSON string');
  while(i<src.length){const c=src[i++];if(c==='"'){
    const v=JSON.parse(src.slice(begin,i));for(let j=0;j<v.length;j++){
      const code=v.charCodeAt(j);
      if(code>=0xd800&&code<=0xdbff){const next=v.charCodeAt(++j);if(!(next>=0xdc00&&next<=0xdfff))throw Error('Invalid isolated high surrogate');}
      else if(code>=0xdc00&&code<=0xdfff)throw Error('Invalid isolated low surrogate');
    }return v;
  }if(c==='\\'){
    const e=src[i++];if(e==='u'){if(!/^[\da-fA-F]{4}$/.test(src.slice(i,i+4)))throw Error('Bad Unicode escape');i+=4;}
    else if(!'"\\/bfnrt'.includes(e??'\0'))throw Error('Invalid JSON escape');
  }else if(c.charCodeAt(0)<32)throw Error('Control character in JSON string');
  }throw Error('Unterminated JSON string');};
 const value=(depth:number):unknown=>{
  if(depth>70)throw new CertificateBudgetError('Certificate JSON nesting budget exceeded');skip();const head=src[i];
  if(head==='"')return string();
  if(head==='['){i++;const xs:unknown[]=[];skip();if(src[i]===']'){i++;return xs;}
   while(true){xs.push(value(depth+1));skip();if(src[i]===']'){i++;return xs;}if(src[i++]!==',')throw Error('Expected comma in JSON array');}
  }
  if(head==='{'){i++;const obj:Record<string,unknown>=Object.create(null);skip();if(src[i]==='}'){i++;return obj;}
   while(true){skip();if(src[i]!=='"')throw Error('Expected JSON member string');const key=string();if(Object.hasOwn(obj,key))throw Error(`Duplicate JSON key ${key}`);skip();if(src[i++]!==':')throw Error('Expected colon');obj[key]=value(depth+1);skip();if(src[i]==='}'){i++;return obj;}if(src[i++]!==',')throw Error('Expected comma in JSON object');}
  }
  for(const [text,result] of [['true',true],['false',false],['null',null]] as const)if(src.slice(i,i+text.length)===text){i+=text.length;return result;}
  if(head==='-'||(head>='0'&&head<='9')){const part=src.slice(i).match(/^-?(?:0|[1-9]\d*)(?:\.\d+)?(?:[eE][+-]?\d+)?/);if(!part)throw Error('Invalid JSON number');i+=part[0].length;const n=Number(part[0]);if(!Number.isFinite(n))throw Error('Nonfinite JSON number');return n;}
  throw Error(`Invalid JSON token at offset ${i}`);
 };
 const r=value(0);skip();if(i!==src.length)throw Error('Trailing certificate JSON data');return r;
}
export function encodeFormula(f:Formula):unknown[] {
 switch(f.tag){case'true':return ['true'];case'atom':return ['atom',f.origin];case'not':return ['not',encodeFormula(f.arg)];case'and':case'or':case'implies':return [f.tag,encodeFormula(f.left),encodeFormula(f.right)];case'false':throw Error('False literal is not in the finite certificate envelope');default:throw Error('Typed formula is not in the finite certificate envelope');}
}
export function decodeFormula(v:unknown,depth=0):Formula {
 if(depth>60)throw new CertificateBudgetError('Finite formula nesting budget exceeded');
 if(!Array.isArray(v)||typeof v[0]!=='string')throw Error('Malformed formula');
 switch(v[0]){
 case'true':if(v.length===1)return {tag:'true'};break;
 case'atom':if(v.length===2&&typeof v[1]==='string'&&v[1].length>0)return {tag:'atom',origin:v[1]};break;
 case'not':if(v.length===2)return {tag:'not',arg:decodeFormula(v[1],depth+1)};break;
 case'and':case'or':case'implies':if(v.length===3)return {tag:v[0],left:decodeFormula(v[1],depth+1),right:decodeFormula(v[2],depth+1)};break;
 }throw Error('Invalid finite certificate formula constructor/arity');
}
const same=formulaEqual;
const supportedRules=new Set<ProofRule>(['assumption','trusted','truth','and-intro','and-left','and-right','implies-elim','finite-boolean']);
export function verifyCertificate(input:string|Uint8Array,expected:CertificateExpectation):CertificateOutcome {
 const failed=(reason:string):CertificateOutcome=>({status:'invalid',category:'invalidity',reason,usedAssumptions:[],usedTrust:[],schema:CERTIFICATE_SCHEMA,profile:expected.profile,scope:expected.scope});
 try {
  const data=parseStrictJson(input);if(!record(data)||!keysEqual(data,['schema','profile','scope','conclusion','assumptions','target','nodes']))throw Error('Certificate envelope fields differ from K.5.1');
  if(data.schema!==CERTIFICATE_SCHEMA||data.profile!==expected.profile||data.scope!==expected.scope||data.target!==expected.target)throw Error('Certificate schema, profile, scope or target mismatch');
  const conclusion=decodeFormula(data.conclusion);if(!same(conclusion,expected.conclusion))throw Error('Certificate conclusion mismatch');
  if(!record(data.assumptions)||!Array.isArray(data.nodes))throw Error('Certificate assumptions/nodes malformed');
  if(Object.keys(data.assumptions).length!==Object.keys(expected.assumptions).length)throw Error('Certificate assumption interface mismatch');
  for(const [name,statement] of Object.entries(data.assumptions))if(!Object.hasOwn(expected.assumptions,name)||!same(decodeFormula(statement),expected.assumptions[name]))throw Error('Certificate assumption mismatch');
  const nodes:ProofNode[]=data.nodes.map((item:unknown)=>{
   if(!record(item)||!keysEqual(item,['id','rule','conclusion','premises','root']))throw Error('Malformed proof node fields');
   if(typeof item.id!=='string'||!item.id||typeof item.rule!=='string'||!Array.isArray(item.premises)||!item.premises.every(x=>typeof x==='string')||(item.root!==null&&typeof item.root!=='string'))throw Error('Malformed proof node');
   if(!supportedRules.has(item.rule as ProofRule))throw new UnsupportedCertificateRule(`Unsupported finite proof rule ${item.rule}`);
   const rule=item.rule as ProofRule;
   return {id:item.id,rule,ruleReference:kernelRuleReference(rule),conclusion:decodeFormula(item.conclusion),premises:item.premises as string[],root:item.root as string|null};
  });
  const result=verifyProof(nodes,expected.target,expected.conclusion,{scope:expected.scope,assumptions:expected.assumptions,trusted:expected.trusted,allowedRoots:expected.allowedRoots});
  return {...result,schema:CERTIFICATE_SCHEMA,profile:expected.profile,scope:expected.scope,...(result.status==='established'?{derivation:{nodes:[...nodes].sort((a,b)=>a.id.localeCompare(b.id)),target:expected.target}}:{})};
 } catch(error) {const result=failed((error as Error).message);return error instanceof CertificateBudgetError?{...result,status:'unresolved',category:'incomplete'}:error instanceof UnsupportedCertificateRule?{...result,status:'unresolved',category:'unsupported'}:result;}
}

/** F.9 private typed certificate format. K.5.1's bounded envelope is unchanged.
 * Every node carries an exact rule reference, lexical scope, typed rule data and
 * source provenance. Consumer interfaces are never read from the certificate.
 */
export const TYPED_CERTIFICATE_SCHEMA='pollyaxis.scoped-proof/1';
export type TypedCertificateExpectation=CertificateExpectation&{
 context?:Omit<ProofContext,'scope'|'assumptions'|'trusted'|'allowedRoots'>;
 provenance:ReadonlySet<string>;
};
const tuple=(v:unknown,length:number):v is unknown[]=>Array.isArray(v)&&v.length===length;
const stringValue=(v:unknown):string=>{if(typeof v!=='string'||!v.length)throw Error('Expected a nonempty scoped identifier');return v;};
export function encodeTerm(t:Term):unknown[] {
 const invalid=validateTerm(t);if(invalid)throw Error(invalid);
 switch(t.tag){
  case 'variable':case 'constant':return [t.tag,t.origin,t.type,t.scope];
  case 'literal':return ['literal',t.value,t.type,t.scope];
  case 'rational':return ['rational',t.numerator,t.denominator,t.type,t.scope];
  case 'application':return ['application',t.origin,t.revision,t.type,t.scope,t.args.map(encodeTerm)];
 }
}
export function decodeTerm(value:unknown,depth=0):Term {
 if(depth>60)throw new CertificateBudgetError('Typed term nesting budget exceeded');if(!Array.isArray(value))throw Error('Malformed typed term');const [tag]=value;let term:Term;
 if((tag==='variable'||tag==='constant')&&tuple(value,4))term={tag,origin:stringValue(value[1]),type:stringValue(value[2]),scope:stringValue(value[3])};
 else if(tag==='literal'&&tuple(value,4)&&(typeof value[1]==='string'||typeof value[1]==='boolean'))term={tag,value:value[1],type:stringValue(value[2]),scope:stringValue(value[3])};
 else if(tag==='rational'&&tuple(value,5))term={tag,numerator:stringValue(value[1]),denominator:stringValue(value[2]),type:stringValue(value[3]),scope:stringValue(value[4])};
 else if(tag==='application'&&tuple(value,6)&&Array.isArray(value[5]))term={tag,origin:stringValue(value[1]),revision:stringValue(value[2]),type:stringValue(value[3]),scope:stringValue(value[4]),args:value[5].map(x=>decodeTerm(x,depth+1))};
 else throw Error('Invalid typed term constructor or arity');const invalid=validateTerm(term);if(invalid)throw Error(invalid);return term;
}
export const encodeDomain=(d:DomainReference):unknown[]=>[d.origin,d.revision,d.scope,d.elementType,d.term?encodeTerm(d.term):null];
export function decodeDomain(v:unknown):DomainReference {
 if(!tuple(v,5))throw Error('Malformed domain reference');
 const domain:DomainReference={origin:stringValue(v[0]),revision:stringValue(v[1]),scope:stringValue(v[2]),elementType:stringValue(v[3]),...(v[4]!==null?{term:decodeTerm(v[4])}:{})};
 const invalid=validateDomain(domain);if(invalid)throw Error(invalid);return domain;
}
const encodeEquality=(e:EqualityReference):unknown[]=>[e.origin,e.revision,e.scope,e.type,e.kind];
function decodeEquality(v:unknown):EqualityReference {
 if(!tuple(v,5)||(v[4]!=='value'&&v[4]!=='nominal'))throw Error('Malformed equality reference');
 const result:EqualityReference={origin:stringValue(v[0]),revision:stringValue(v[1]),scope:stringValue(v[2]),type:stringValue(v[3]),kind:v[4]};const invalid=validateEquality(result);if(invalid)throw Error(invalid);return result;
}
export function encodeTypedFormula(f:Formula):unknown[] {
 const invalid=validateFormula(f);if(invalid)throw Error(invalid);
 switch(f.tag){
  case 'true':case 'false':return [f.tag];
  case 'atom':return ['atom',f.origin];
  case 'not':return ['not',encodeTypedFormula(f.arg)];
  case 'and':case 'or':case 'implies':return [f.tag,encodeTypedFormula(f.left),encodeTypedFormula(f.right)];
  case 'predicate':return ['predicate',f.origin,f.revision,f.scope,f.args.map(encodeTerm)];
  case 'member':return ['member',encodeDomain(f.domain),encodeTerm(f.term)];
  case 'equal':return ['equal',encodeEquality(f.equality),encodeTerm(f.first),encodeTerm(f.second)];
  case 'compare':return ['compare',f.relation,encodeTerm(f.first),encodeTerm(f.second)];
  case 'forall':case 'exists':return [f.tag,encodeTerm(f.binder),encodeDomain(f.domain),encodeTypedFormula(f.body)];
 }
}
export function decodeTypedFormula(value:unknown,depth=0):Formula {
 if(depth>60)throw new CertificateBudgetError('Typed proposition nesting budget exceeded');if(!Array.isArray(value))throw Error('Malformed typed proposition');const [tag]=value;let f:Formula;
 if((tag==='true'||tag==='false')&&tuple(value,1))f={tag};
 else if(tag==='atom'&&tuple(value,2))f={tag,origin:stringValue(value[1])};
 else if(tag==='not'&&tuple(value,2))f={tag,arg:decodeTypedFormula(value[1],depth+1)};
 else if((tag==='and'||tag==='or'||tag==='implies')&&tuple(value,3))f={tag,left:decodeTypedFormula(value[1],depth+1),right:decodeTypedFormula(value[2],depth+1)};
 else if(tag==='predicate'&&tuple(value,5)&&Array.isArray(value[4]))f={tag,origin:stringValue(value[1]),revision:stringValue(value[2]),scope:stringValue(value[3]),args:value[4].map(v=>decodeTerm(v))};
 else if(tag==='member'&&tuple(value,3))f={tag,domain:decodeDomain(value[1]),term:decodeTerm(value[2])};
 else if(tag==='equal'&&tuple(value,4))f={tag,equality:decodeEquality(value[1]),first:decodeTerm(value[2]),second:decodeTerm(value[3])};
 else if(tag==='compare'&&tuple(value,4)&&typeof value[1]==='string'&&['lt','le','gt','ge'].includes(value[1]))f={tag,relation:value[1] as 'lt'|'le'|'gt'|'ge',first:decodeTerm(value[2]),second:decodeTerm(value[3])};
 else if((tag==='forall'||tag==='exists')&&tuple(value,4)){const binder=decodeTerm(value[1]);if(binder.tag!=='variable')throw Error('Quantifier binder is not a variable');f={tag,binder,domain:decodeDomain(value[2]),body:decodeTypedFormula(value[3],depth+1)};}
 else throw Error('Invalid typed formula constructor or arity');const invalid=validateFormula(f);if(invalid)throw Error(invalid);return f;
}
export function encodeProofData(data:ProofData={}):Record<string,unknown> {
 const result:Record<string,unknown>={};
 for(const [key,value] of Object.entries(data)){
  if(value===undefined)continue;
  if(['variable','witness','binder'].includes(key))result[key]=encodeTerm(value as Term);
  else if(key==='template')result[key]=encodeTypedFormula(value as Formula);
  else if(key==='equality')result[key]=encodeEquality(value as EqualityReference);
  else if(key==='witnesses')result[key]=(value as Term[]).map(encodeTerm);
  else if(key==='substitutions')result[key]=Object.fromEntries(Object.entries(value as Record<string,Term>).map(([origin,t])=>[origin,encodeTerm(t)]));
  else result[key]=value;
 }return result;
}
function decodeProofData(data:unknown):ProofData {
 if(!record(data))throw Error('Malformed typed proof data');const result:ProofData={};
 for(const [key,value] of Object.entries(data)){
  if(key==='variable'||key==='binder'){const t=decodeTerm(value);if(t.tag!=='variable')throw Error('Proof eigenvariable is not a variable');result[key]=t;}
  else if(key==='witness')result.witness=decodeTerm(value);
  else if(key==='template')result.template=decodeTypedFormula(value);
  else if(key==='equality')result.equality=decodeEquality(value);
  else if(key==='witnesses'){if(!Array.isArray(value))throw Error('Malformed witnesses');result.witnesses=value.map(v=>decodeTerm(v));}
  else if(key==='substitutions'){if(!record(value))throw Error('Malformed substitution map');result.substitutions=Object.fromEntries(Object.entries(value).map(([origin,t])=>[stringValue(origin),decodeTerm(t)]));}
  else if(key==='membershipAssumption'||key==='bodyAssumption'||key==='coverage'||key==='family'||key==='hypothesis'||key==='rule')result[key]=stringValue(value);
  else throw Error('Unknown typed rule data field');
 }return result;
}
export function encodeTypedProofNode(node:ProofNode,scope:string):Record<string,unknown> {
 const rule=node.ruleReference??kernelRuleReference(node.rule);
 return {id:node.id,rule:node.rule,ruleOrigin:rule.origin,ruleRevision:rule.revision,checker:rule.checker,scope:node.scope??scope,conclusion:encodeTypedFormula(node.conclusion),premises:node.premises,root:node.root,discharges:node.discharges??[],data:encodeProofData(node.data),provenance:node.provenance??[]};
}
export function verifyTypedCertificate(input:string|Uint8Array,expected:TypedCertificateExpectation):CertificateOutcome {
 const fail=(reason:string):CertificateOutcome=>({status:'invalid',category:'invalidity',reason,usedAssumptions:[],usedTrust:[],schema:TYPED_CERTIFICATE_SCHEMA,profile:expected.profile,scope:expected.scope});
 try {
  const data=parseStrictJson(input);
  if(!record(data)||!keysEqual(data,['schema','profile','scope','conclusion','assumptions','target','nodes']))throw Error('Typed certificate envelope mismatch');
  if(data.schema!==TYPED_CERTIFICATE_SCHEMA||data.profile!==expected.profile||data.scope!==expected.scope||data.target!==expected.target)throw Error('Typed certificate schema, profile, scope or target mismatch');
  // Alpha equivalence does not grant authority over the original binder scopes.
  const matches=(encoded:unknown,formula:Formula)=>{
   const supplied=decodeTypedFormula(encoded),allowed=expected.context?.allowedScopes;
   return (!allowed||[...formulaScopes(supplied),...formulaScopes(formula)].every(s=>allowed.has(s)))&&same(supplied,formula);
  };
  if(!matches(data.conclusion,expected.conclusion)||!record(data.assumptions)||!Array.isArray(data.nodes))throw Error('Typed certificate conclusion or assumption schema mismatch');
  if(Object.keys(data.assumptions).length!==Object.keys(expected.assumptions).length)throw Error('Typed certificate assumption interface mismatch');
  for(const [label,f] of Object.entries(data.assumptions))if(!Object.hasOwn(expected.assumptions,label)||!matches(f,expected.assumptions[label]))throw Error('Typed certificate assumption mismatch');
  const nodes:ProofNode[]=data.nodes.map(item=>{
   if(!record(item)||!keysEqual(item,['id','rule','ruleOrigin','ruleRevision','checker','scope','conclusion','premises','root','discharges','data','provenance']))throw Error('Typed certificate node fields mismatch');
   if(!Array.isArray(item.premises)||!item.premises.every(x=>typeof x==='string')||!Array.isArray(item.discharges)||!item.discharges.every(x=>typeof x==='string')||!Array.isArray(item.provenance)||!item.provenance.length||!item.provenance.every(x=>typeof x==='string'&&expected.provenance.has(x))||(item.root!==null&&typeof item.root!=='string'))throw Error('Typed certificate references or provenance are not admitted');
   return {id:stringValue(item.id),rule:stringValue(item.rule) as ProofRule,ruleReference:{origin:stringValue(item.ruleOrigin),revision:stringValue(item.ruleRevision),checker:stringValue(item.checker)},scope:stringValue(item.scope),conclusion:decodeTypedFormula(item.conclusion),premises:item.premises as string[],root:item.root as string|null,discharges:item.discharges as string[],data:decodeProofData(item.data),provenance:item.provenance as string[]};
  });
  const result=verifyProof(nodes,expected.target,expected.conclusion,{...expected.context,scope:expected.scope,assumptions:expected.assumptions,trusted:expected.trusted,allowedRoots:expected.allowedRoots});
  return {...result,schema:TYPED_CERTIFICATE_SCHEMA,profile:expected.profile,scope:expected.scope,...(result.status==='established'?{derivation:{nodes:[...nodes].sort((a,b)=>a.id.localeCompare(b.id)),target:expected.target}}:{})};
 }catch(error){const result=fail((error as Error).message);return error instanceof CertificateBudgetError?{...result,status:'unresolved',category:'incomplete'}:result;}
}
