/** Scoped mathematical syntax. Resolved identities, rather than printed names, bind terms. */
export type VariableTerm={tag:'variable';origin:string;type:string;scope:string};
export type Term=VariableTerm
 | {tag:'constant';origin:string;type:string;scope:string}
 | {tag:'literal';value:string|boolean;type:string;scope:string}
 | {tag:'rational';numerator:string;denominator:string;type:string;scope:string}
 | {tag:'application';origin:string;revision:string;args:Term[];type:string;scope:string};
export type DomainReference={origin:string;revision:string;scope:string;elementType:string;term?:Term};
export type EqualityReference={origin:string;revision:string;scope:string;type:string;kind:'value'|'nominal'};
export type Formula = {tag:'true'}|{tag:'false'}|{tag:'atom';origin:string}|{tag:'not';arg:Formula}|{tag:'and'|'or'|'implies';left:Formula;right:Formula}
 | {tag:'predicate';origin:string;revision:string;scope:string;args:Term[]}
 | {tag:'member';domain:DomainReference;term:Term}
 | {tag:'equal';equality:EqualityReference;first:Term;second:Term}
 | {tag:'compare';relation:'lt'|'le'|'gt'|'ge';first:Term;second:Term}
 | {tag:'forall'|'exists';binder:VariableTerm;domain:DomainReference;body:Formula};
export type Decision={status:'established'|'refuted'|'unresolved'|'contradictory';method:string;atoms:string[];countermodel?:Record<string,boolean>;reason?:string};
export const truth:Formula={tag:'true'}, falsity:Formula={tag:'false'};
export function isPropositional(f:Formula):boolean {
 return f.tag==='true'||f.tag==='false'||f.tag==='atom'||f.tag==='not'&&isPropositional(f.arg)||'left' in f&&isPropositional(f.left)&&isPropositional(f.right);
}
function termStructure(t:Term,bound:ReadonlyMap<string,string>=new Map()):unknown {
 if(t.tag==='variable')return ['variable',bound.get(t.origin)??t.origin,t.type,bound.has(t.origin)?null:t.scope];
 if(t.tag==='constant')return ['constant',t.origin,t.type,t.scope];
 if(t.tag==='literal')return ['literal',t.value,t.type,t.scope];
 if(t.tag==='rational')return ['rational',t.numerator,t.denominator,t.type,t.scope];
 return ['application',t.origin,t.revision,t.type,t.scope,t.args.map(a=>termStructure(a,bound))];
}
function domainStructure(d:DomainReference,bound:ReadonlyMap<string,string>=new Map()):unknown {
 return [d.origin,d.revision,d.scope,d.elementType,d.term?termStructure(d.term,bound):null];
}
function formulaStructure(f:Formula,bound:ReadonlyMap<string,string>=new Map()):unknown {
 switch(f.tag){
  case 'true':case 'false':return [f.tag];
  case 'atom':return ['atom',f.origin];
  case 'not':return ['not',formulaStructure(f.arg,bound)];
  case 'and':case 'or':case 'implies':return [f.tag,formulaStructure(f.left,bound),formulaStructure(f.right,bound)];
  case 'predicate':return ['predicate',f.origin,f.revision,f.scope,f.args.map(t=>termStructure(t,bound))];
  case 'member':return ['member',domainStructure(f.domain,bound),termStructure(f.term,bound)];
  case 'equal':return ['equal',f.equality.origin,f.equality.revision,f.equality.scope,f.equality.type,f.equality.kind,termStructure(f.first,bound),termStructure(f.second,bound)];
  case 'compare':return ['compare',f.relation,termStructure(f.first,bound),termStructure(f.second,bound)];
  case 'forall':case 'exists':{
   const next=new Map(bound).set(f.binder.origin,`bound:${bound.size}`);
   return [f.tag,f.binder.type,domainStructure(f.domain,bound),formulaStructure(f.body,next)];
  }
 }
}
/** Object member order is immaterial. Bound variables compare by their binding positions. */
export const formulaKey=(f:Formula):string=>JSON.stringify(formulaStructure(f));
export const formulaEqual=(a:Formula,b:Formula):boolean=>formulaKey(a)===formulaKey(b);
export const termFingerprint=(t:Term):string=>JSON.stringify(termStructure(t));
export const domainKey=(d:DomainReference):string=>JSON.stringify(domainStructure(d));
export const termEqual=(a:Term,b:Term):boolean=>termFingerprint(a)===termFingerprint(b);
export const domainEqual=(a:DomainReference,b:DomainReference):boolean=>domainKey(a)===domainKey(b);
export function termVariables(t:Term,out=new Set<string>()):Set<string>{
 if(t.tag==='variable')out.add(t.origin);else if(t.tag==='application')t.args.forEach(a=>termVariables(a,out));return out;
}
export function freeVariables(f:Formula,out=new Set<string>(),bound=new Set<string>()):Set<string>{
 const term=(t:Term)=>{for(const o of termVariables(t))if(!bound.has(o))out.add(o);};
 if(f.tag==='not')freeVariables(f.arg,out,bound);
 else if('left' in f){freeVariables(f.left,out,bound);freeVariables(f.right,out,bound);}
 else if(f.tag==='predicate')f.args.forEach(term);
 else if(f.tag==='member'){term(f.term);if(f.domain.term)term(f.domain.term);}
 else if(f.tag==='equal'||f.tag==='compare'){term(f.first);term(f.second);}
 else if(f.tag==='forall'||f.tag==='exists'){if(f.domain.term)term(f.domain.term);freeVariables(f.body,out,new Set(bound).add(f.binder.origin));}
 return out;
}
export function allVariables(f:Formula,out=new Set<string>()):Set<string>{
 for(const origin of freeVariables(f))out.add(origin);
 if(f.tag==='forall'||f.tag==='exists'){out.add(f.binder.origin);allVariables(f.body,out);}
 else if(f.tag==='not')allVariables(f.arg,out);else if('left' in f){allVariables(f.left,out);allVariables(f.right,out);}return out;
}
export function formulaScopes(f:Formula,out=new Set<string>()):Set<string>{
 const term=(t:Term)=>{out.add(t.scope);if(t.tag==='application')t.args.forEach(term);};
 const domain=(d:DomainReference)=>{out.add(d.scope);if(d.term)term(d.term);};
 if(f.tag==='not')formulaScopes(f.arg,out);else if('left' in f){formulaScopes(f.left,out);formulaScopes(f.right,out);}
 else if(f.tag==='predicate'){out.add(f.scope);f.args.forEach(term);}
 else if(f.tag==='member'){domain(f.domain);term(f.term);}
 else if(f.tag==='equal'||f.tag==='compare'){if(f.tag==='equal')out.add(f.equality.scope);term(f.first);term(f.second);}
 else if(f.tag==='forall'||f.tag==='exists'){term(f.binder);domain(f.domain);formulaScopes(f.body,out);}return out;
}
export class SubstitutionError extends Error {}
export function substituteTerm(t:Term,bindings:ReadonlyMap<string,Term>):Term {
 if(t.tag==='variable'){
  const replacement=bindings.get(t.origin);if(!replacement)return t;
  if(replacement.type!==t.type)throw new SubstitutionError(`Substitution changes the type of ${t.origin}`);
  // Preserve the original spelling of a term-derived domain identity under
  // identity substitution. Host object key order does not distinguish variables.
  return replacement.tag==='variable'&&replacement.origin===t.origin&&replacement.scope===t.scope?t:replacement;
 }
 return t.tag==='application'?{...t,args:t.args.map(a=>substituteTerm(a,bindings))}:t;
}
/** Renaming a binder prevents capture; all free nominal references stay unchanged. */
export function substituteFormula(f:Formula,bindings:ReadonlyMap<string,Term>):Formula {
 const domain=(d:DomainReference)=>d.term?{...d,term:substituteTerm(d.term,bindings)}:d;
 if(f.tag==='not')return {...f,arg:substituteFormula(f.arg,bindings)};
 if('left' in f)return {...f,left:substituteFormula(f.left,bindings),right:substituteFormula(f.right,bindings)};
 if(f.tag==='predicate')return {...f,args:f.args.map(t=>substituteTerm(t,bindings))};
 if(f.tag==='member')return {...f,domain:domain(f.domain),term:substituteTerm(f.term,bindings)};
 if(f.tag==='equal'||f.tag==='compare')return {...f,first:substituteTerm(f.first,bindings),second:substituteTerm(f.second,bindings)};
 if(f.tag==='forall'||f.tag==='exists'){
  const inner=new Map(bindings);inner.delete(f.binder.origin);
  const freeReplacement=new Set([...inner.values()].flatMap(t=>[...termVariables(t)]));
  let binder=f.binder,body=f.body;
  if(freeReplacement.has(binder.origin)){
   const occupied=new Set([...allVariables(f),...freeReplacement,...inner.keys()]);let suffix=0;
   let origin:string;do{origin=`${binder.origin}#substitution${suffix++}`;}while(occupied.has(origin));
   const renamed:VariableTerm={...binder,origin};body=substituteFormula(body,new Map([[binder.origin,renamed]]));binder=renamed;
  }
  return {...f,binder,domain:domain(f.domain),body:substituteFormula(body,inner)};
 }
 return f;
}
// An ordinary origin must never share a Boolean cell with an abstract typed proposition.
const atomKey=(f:Formula):string=>f.tag==='atom'?(/^(typed|atom):/.test(f.origin)?`atom:${f.origin}`:f.origin):`typed:${formulaKey(f)}`;
export function atomsOf(f:Formula,out=new Set<string>()):Set<string>{if(f.tag==='not')atomsOf(f.arg,out);else if('left'in f){atomsOf(f.left,out);atomsOf(f.right,out);}else if(f.tag!=='true'&&f.tag!=='false')out.add(atomKey(f));return out;}
export function evaluate(f:Formula,model:Readonly<Record<string,boolean>>):boolean {switch(f.tag){case'true':return true;case'false':return false;case'not':return !evaluate(f.arg,model);case'and':return evaluate(f.left,model)&&evaluate(f.right,model);case'or':return evaluate(f.left,model)||evaluate(f.right,model);case'implies':return !evaluate(f.left,model)||evaluate(f.right,model);default:{const key=atomKey(f);if(!Object.hasOwn(model,key))throw new Error('Unassigned atom '+key);return model[key];}}}
export function entail(premises:Formula[],conclusion:Formula,options:{maxAtoms?:number;completeTheory?:boolean}={}):Decision {
 const atoms=[...new Set([...premises.flatMap(x=>[...atomsOf(x)]),...atomsOf(conclusion)])].sort();
 const max=options.maxAtoms??16;
 if(!Number.isSafeInteger(max)||max<0||atoms.length>max||atoms.length>20)return {status:'unresolved',method:'finite-classical-Boolean',atoms,reason:`Finite decision budget exceeded (requested ${max} atoms)`};
 let consistent=false;
 for(let mask=0;mask<2**atoms.length;mask++){
  const model=Object.fromEntries(atoms.map((a,i)=>[a,Math.floor(mask/(2**i))%2===1]));
  if(!premises.every(p=>evaluate(p,model)))continue;
  consistent=true;
  if(!evaluate(conclusion,model)){const complete=options.completeTheory&&premises.every(isPropositional)&&isPropositional(conclusion);return {status:complete?'refuted':'unresolved',method:'finite-classical-Boolean',atoms,countermodel:model,reason:complete?undefined:'Countervaluation of abstract atoms; theory interpretation not established'};}
 }
 return consistent?{status:'established',method:'finite-classical-Boolean',atoms}:{status:'contradictory',method:'finite-classical-Boolean',atoms,reason:'No assignment satisfies all premises; no arbitrary conclusion admitted'};
}
export function guardedRequirement(guard:boolean|undefined,requirement:Formula):Formula {return guard===false?truth:guard===true?requirement:{tag:'implies',left:{tag:'atom',origin:'unresolved-guard'},right:requirement};}

const shape=(x:Record<string,unknown>,required:string[],optional:string[]=[]):boolean=>required.every(k=>Object.hasOwn(x,k))&&Object.keys(x).every(k=>required.includes(k)||optional.includes(k));
const object=(x:unknown):x is Record<string,unknown>=>x!==null&&typeof x==='object'&&!Array.isArray(x);
const scalar=(x:unknown):x is string=>typeof x==='string'&&x.length>0&&!/[\uD800-\uDBFF](?![\uDC00-\uDFFF])|(?<![\uD800-\uDBFF])[\uDC00-\uDFFF]/u.test(x);
/** Formation precedes proof checking, including for unused certificate nodes. */
export function validateTerm(value:unknown,depth=0):string|null {
 if(depth>100)return 'Term formation budget exceeded';
 if(!object(value)||!scalar(value.type)||!scalar(value.scope))return 'Term type or scope is absent';
 const t=value;
 if(t.tag==='variable'||t.tag==='constant')return shape(t,['tag','origin','type','scope'])&&scalar(t.origin)?null:'Malformed term reference';
 if(t.tag==='literal')return shape(t,['tag','value','type','scope'])&&(typeof t.value==='boolean'||typeof t.value==='string'&&(t.value===''||scalar(t.value)))?null:'Malformed literal term';
 if(t.tag==='rational')return shape(t,['tag','numerator','denominator','type','scope'])&&typeof t.numerator==='string'&&/^-?(?:0|[1-9]\d*)$/.test(t.numerator)&&typeof t.denominator==='string'&&/^[1-9]\d*$/.test(t.denominator)?null:'Malformed rational term';
 if(t.tag==='application'){
  if(!shape(t,['tag','origin','revision','args','type','scope'])||!scalar(t.origin)||!scalar(t.revision)||!Array.isArray(t.args))return 'Malformed applied term';
  for(const a of t.args){const err=validateTerm(a,depth+1);if(err)return err;}return null;
 }
 return 'Unknown term constructor';
}
export function validateDomain(value:unknown):string|null {
 if(!object(value)||!shape(value,['origin','revision','scope','elementType'],['term'])||!['origin','revision','scope','elementType'].every(k=>scalar(value[k])))return 'Malformed exact domain reference';
 return value.term===undefined?null:validateTerm(value.term);
}
export function validateEquality(value:unknown):string|null {
 return object(value)&&shape(value,['origin','revision','scope','type','kind'])&&['origin','revision','scope','type'].every(k=>scalar(value[k]))&&(value.kind==='value'||value.kind==='nominal')?null:'Malformed equality reference';
}
export function validateFormula(value:unknown,depth=0,bound:ReadonlyMap<string,VariableTerm>=new Map(),free:Map<string,VariableTerm>=new Map()):string|null {
 if(depth>100)return 'Formula formation budget exceeded';
 if(!object(value))return 'Malformed proposition';
 const f=value;
 const checkTerm=(v:unknown):string|null=>{
  const e=validateTerm(v);if(e)return e;const t=v as Term;
  if(t.tag==='variable'&&bound.has(t.origin)&&!termEqual(t,bound.get(t.origin)!))return 'Bound variable type or scope mismatch';
  if(t.tag==='variable'&&!bound.has(t.origin)){const prior=free.get(t.origin);if(prior&&!termEqual(prior,t))return 'Free variable origin has conflicting types or scopes';free.set(t.origin,t);}
  if(t.tag==='application')for(const a of t.args){const err=checkTerm(a);if(err)return err;}return null;
 };
 if(f.tag==='true'||f.tag==='false')return shape(f,['tag'])?null:'Unexpected proposition field';
 if(f.tag==='atom')return shape(f,['tag','origin'])&&scalar(f.origin)?null:'Malformed proposition atom';
 const checkDomain=(value:unknown):string|null=>{const invalid=validateDomain(value);if(invalid)return invalid;const d=value as DomainReference;return d.term?checkTerm(d.term):null;};
 if(f.tag==='not')return shape(f,['tag','arg'])?validateFormula(f.arg,depth+1,bound,free):'Malformed negation';
 if(f.tag==='and'||f.tag==='or'||f.tag==='implies')return shape(f,['tag','left','right'])?validateFormula(f.left,depth+1,bound,free)??validateFormula(f.right,depth+1,bound,free):'Malformed connective';
 if(f.tag==='predicate'){
  if(!shape(f,['tag','origin','revision','scope','args'])||!['origin','revision','scope'].every(k=>scalar(f[k]))||!Array.isArray(f.args))return 'Malformed scoped predicate';
  for(const t of f.args){const err=checkTerm(t);if(err)return err;}return null;
 }
 if(f.tag==='member'){
  if(!shape(f,['tag','domain','term']))return 'Malformed membership proposition';
  const err=checkDomain(f.domain)??checkTerm(f.term);if(err)return err;
  return (f.domain as DomainReference).elementType===(f.term as Term).type?null:'Domain witness type mismatch';
 }
 if(f.tag==='equal'||f.tag==='compare'){
  if(!shape(f,['tag',f.tag==='equal'?'equality':'relation','first','second']))return 'Malformed relation proposition';
  const err=checkTerm(f.first)??checkTerm(f.second)??(f.tag==='equal'?validateEquality(f.equality):typeof f.relation==='string'&&['lt','le','gt','ge'].includes(f.relation)?null:'Unknown order relation');if(err)return err;
  const first=f.first as Term,second=f.second as Term;
  return first.type===second.type&&(f.tag!=='equal'||first.type===(f.equality as EqualityReference).type)?null:'Relation operand types differ';
 }
 if(f.tag==='forall'||f.tag==='exists'){
  if(!shape(f,['tag','binder','domain','body']))return 'Malformed quantifier';
  const err=validateTerm(f.binder)??checkDomain(f.domain);if(err)return err;
  const binder=f.binder as VariableTerm,domain=f.domain as DomainReference;
  if(binder.tag!=='variable'||binder.type!==domain.elementType||bound.has(binder.origin)||domain.term&&termVariables(domain.term).has(binder.origin))return 'Invalid quantified binder, type or self-dependent domain';
  return validateFormula(f.body,depth+1,new Map(bound).set(binder.origin,binder),free);
 }
 return 'Unknown proposition constructor';
}

export type RationalTheory={type:string;scope:string;origin?:string;revision?:string;equality?:EqualityReference;operations:Record<string,{revision:string;operation:'add'|'subtract'|'multiply'|'divide'|'negate'}>};
// Only a documented limit of this procedure is an incomplete decision.
class RationalLimitation extends Error {}
type Rational={n:bigint;d:bigint};
const gcd=(a:bigint,b:bigint):bigint=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const c=a%b;a=b;b=c;}return a;};
const rational=(n:bigint,d=1n):Rational=>{if(!d)throw new RationalLimitation('Zero rational denominator');if(d<0n){n=-n;d=-d;}const k=gcd(n,d);return {n:n/k,d:d/k};};
const addQ=(a:Rational,b:Rational):Rational=>rational(a.n*b.d+b.n*a.d,a.d*b.d);
const mulQ=(a:Rational,b:Rational):Rational=>rational(a.n*b.n,a.d*b.d);
type Polynomial=Map<string,Rational>;
const polyConstant=(r:Rational):Polynomial=>r.n?new Map([['[]',r]]):new Map();
const addP=(a:Polynomial,b:Polynomial):Polynomial=>{const out=new Map(a);for(const [m,r] of b){const s=addQ(out.get(m)??rational(0n),r);if(s.n)out.set(m,s);else out.delete(m);}return out;};
const negateP=(a:Polynomial):Polynomial=>new Map([...a].map(([m,r])=>[m,{n:-r.n,d:r.d}]));
const multiplyP=(a:Polynomial,b:Polynomial):Polynomial=>{
 const out:Polynomial=new Map();
 for(const [m,r] of a)for(const [n,s] of b){const key=JSON.stringify([...(JSON.parse(m) as string[]),...(JSON.parse(n) as string[])].sort());const sum=addQ(out.get(key)??rational(0n),mulQ(r,s));if(sum.n)out.set(key,sum);else out.delete(key);if(out.size>4096)throw new RationalLimitation('Rational polynomial budget exceeded');}return out;
};
/** Exact polynomial identities and closed rational order; every division retains its premise. */
export function decideRational(statement:Formula,theory:RationalTheory,premises:Formula[]=[]):Decision {
 const unresolved=(reason:string):Decision=>({status:'unresolved',method:'exact-rational-normalisation',atoms:[],reason});
 if(statement.tag!=='equal'&&statement.tag!=='compare')return unresolved('Arithmetic rule requires an equality or order proposition');
 if(statement.first.type!==theory.type||statement.second.type!==theory.type||statement.tag==='equal'&&statement.equality.kind!=='value')return unresolved('No admitted rational interpretation for this relation');
 const numericEquality=theory.equality;
 if(statement.tag==='equal'&&(!numericEquality||numericEquality.kind!=='value'||numericEquality.type!==theory.type||
   numericEquality.origin!==statement.equality.origin||numericEquality.revision!==statement.equality.revision||numericEquality.scope!==statement.equality.scope))return unresolved('Arithmetic equality differs from the admitted rational interpretation');
 const one=polyConstant(rational(1n));
 const normalise=(t:Term,depth=0):{n:Polynomial;d:Polynomial}=>{
  if(depth>100)throw new RationalLimitation('Rational expression depth budget exceeded');
  if(t.type!==theory.type)throw new RationalLimitation('Arithmetic operand type mismatch');
  if(t.tag==='rational')return {n:polyConstant(rational(BigInt(t.numerator),BigInt(t.denominator))),d:one};
  if(t.tag==='variable'||t.tag==='constant')return {n:new Map([[JSON.stringify([JSON.stringify(termStructure(t))]),rational(1n)]]),d:one};
  if(t.tag!=='application')throw new RationalLimitation('Term has no admitted rational interpretation');
  const op=theory.operations[t.origin];if(!op||op.revision!==t.revision||t.scope!==theory.scope)throw new RationalLimitation('Arithmetic operation origin, revision or scope is not admitted');
  if(t.args.length!==(op.operation==='negate'?1:2))throw new RationalLimitation('Arithmetic operation arity mismatch');
  const a=normalise(t.args[0],depth+1);if(op.operation==='negate')return {...a,n:negateP(a.n)};
  const b=normalise(t.args[1],depth+1);
  if(op.operation==='add'||op.operation==='subtract')return {n:addP(multiplyP(a.n,b.d),op.operation==='add'?multiplyP(b.n,a.d):negateP(multiplyP(b.n,a.d))),d:multiplyP(a.d,b.d)};
  if(op.operation==='multiply')return {n:multiplyP(a.n,b.n),d:multiplyP(a.d,b.d)};
  if(op.operation!=='divide')throw new RationalLimitation('Arithmetic operation has no admitted meaning');
  if(b.n.size===0)throw new RationalLimitation('Division by zero');
  const constant=b.n.size===1&&b.n.has('[]');
  if(!constant&&!premises.some(p=>p.tag==='not'&&p.arg.tag==='equal'&&numericEquality?.kind==='value'&&numericEquality.type===theory.type&&p.arg.equality.origin===numericEquality.origin&&p.arg.equality.revision===numericEquality.revision&&p.arg.equality.scope===numericEquality.scope&&p.arg.equality.kind==='value'&&p.arg.equality.type===theory.type&&((termEqual(p.arg.first,t.args[1])&&p.arg.second.tag==='rational'&&BigInt(p.arg.second.numerator)===0n)||(termEqual(p.arg.second,t.args[1])&&p.arg.first.tag==='rational'&&BigInt(p.arg.first.numerator)===0n))))throw new RationalLimitation('Symbolic divisor lacks admitted nonzero evidence');
  return {n:multiplyP(a.n,b.d),d:multiplyP(a.d,b.n)};
 };
 try {
  const a=normalise(statement.first),b=normalise(statement.second),difference=addP(multiplyP(a.n,b.d),negateP(multiplyP(b.n,a.d)));
  if(statement.tag==='equal'){
   if(!difference.size)return {status:'established',method:'exact-rational-normalisation',atoms:[]};
   const closed=difference.size===1&&difference.has('[]');return {status:closed?'refuted':'unresolved',method:'exact-rational-normalisation',atoms:[],reason:closed?'Unequal exact rational values':'Nonzero polynomial is not an equality counterexample without a variable interpretation'};
  }
  const denominator=multiplyP(a.d,b.d);
  if(denominator.size!==1||!denominator.has('[]'))return unresolved('Symbolic rational order requires the denominator sign');
  const factor=denominator.get('[]')!.n<0n?-1n:1n;
  const closed=!difference.size||difference.size===1&&difference.has('[]');
  if(closed){const sign=(difference.get('[]')?.n??0n)*factor;const yes=statement.relation==='lt'?sign<0n:statement.relation==='le'?sign<=0n:statement.relation==='gt'?sign>0n:sign>=0n;return {status:yes?'established':'refuted',method:'exact-rational-normalisation',atoms:[]};}
  // A sum of monomials with even exponents and nonnegative coefficients is nonnegative.
  const positive=statement.relation==='ge'||statement.relation==='gt';
  const direction=positive?factor:-factor;
  const even=[...difference].every(([m,q])=>{const factors=JSON.parse(m) as string[];return q.n*direction>=0n&&factors.every(x=>factors.filter(y=>y===x).length%2===0);});
  if(even&&((statement.relation==='ge'||statement.relation==='le')||(difference.get('[]')?.n??0n)*direction>0n))return {status:'established',method:'exact-rational-normalisation',atoms:[]};
  return unresolved('No exact order argument supplied for the symbolic rational expression');
 }catch(error){if(error instanceof RationalLimitation)return unresolved(error.message);throw error;}
}
