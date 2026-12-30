import type {StructureEqualityEvidence} from './descriptor-equality.ts';
/** Pollyaxis G.1–G.11. These are private semantic terms, never host-language types. */
export type Kind = {tag:'base'; name:'Type'|'Axis'|'Structure'} | {tag:'arrow'; from:Kind; to:Kind} | {tag:'variable'; id:string};
export const TYPE:Kind={tag:'base',name:'Type'}, AXIS:Kind={tag:'base',name:'Axis'}, STRUCTURE:Kind={tag:'base',name:'Structure'};
export const arrow=(from:Kind,to:Kind):Kind=>({tag:'arrow',from,to});
export const kindFunction=(parameters:Kind[],result:Kind=TYPE):Kind=>parameters.reduceRight((r,p)=>arrow(p,r),result);
export function kindKey(k:Kind):string{return k.tag==='base'?k.name:k.tag==='variable'?`?${k.id}`:`(${kindKey(k.from)}->${kindKey(k.to)})`;}
export type EquationOutcome='solved'|'conflict'|'unresolved';
export type EquationTrace={left:string;right:string;result:EquationOutcome;reason?:string;sourceEquation?:{source:string;start:number;end:number;left:Kind;right:Kind};evidence?:StructureEqualityEvidence};
export class KindSolver {
  readonly substitutions=new Map<string,Kind>(); readonly trace:EquationTrace[]=[]; private frozen=new Set<string>();
  freeze(k:Kind):void {k=this.resolve(k);if(k.tag==='variable')this.frozen.add(k.id);else if(k.tag==='arrow'){this.freeze(k.from);this.freeze(k.to);}}
  resolve(k:Kind):Kind {
    if(k.tag==='variable'){const x=this.substitutions.get(k.id);return x?this.resolve(x):k;}
    return k.tag==='arrow'?arrow(this.resolve(k.from),this.resolve(k.to)):k;
  }
  occurs(id:string,k:Kind):boolean {k=this.resolve(k);return k.tag==='variable'?k.id===id:k.tag==='arrow'&&(this.occurs(id,k.from)||this.occurs(id,k.to));}
  unify(left:Kind,right:Kind):EquationOutcome {
    const l=this.resolve(left),r=this.resolve(right);let result:EquationOutcome='solved',reason:string|undefined;
    if(kindKey(l)===kindKey(r)){/* Identical kinds already satisfy the equation. */}
    else if(l.tag==='variable'&&!this.frozen.has(l.id)) {if(this.occurs(l.id,r)){result='conflict';reason='occurs-check';}else this.substitutions.set(l.id,r);}
    else if(r.tag==='variable'&&!this.frozen.has(r.id)) {if(this.occurs(r.id,l)){result='conflict';reason='occurs-check';}else this.substitutions.set(r.id,l);}
    else if(l.tag==='variable'||r.tag==='variable'){result='unresolved';reason='unformed dependency kind';}
    else if(l.tag==='arrow'&&r.tag==='arrow'){const a=this.unify(l.from,r.from),b=this.unify(l.to,r.to);result=a==='conflict'||b==='conflict'?'conflict':a==='unresolved'||b==='unresolved'?'unresolved':'solved';}
    else {result='conflict';reason='different kind constructors';}
    this.trace.push({left:kindKey(l),right:kindKey(r),result,...(reason?{reason}:{})});return result;
  }
  complete(k:Kind):boolean{k=this.resolve(k);return k.tag==='base'||k.tag==='arrow'&&this.complete(k.from)&&this.complete(k.to);}
}
export type GenericParameter={origin:string;name:string;kind:Kind};
/** Requirements retain origin and scope; type compatibility does not discharge them. */
export type ContractReference={origin:string;mode:'inferred'|'complete'|'partial'|'latent';role?:'applicability';source:string;start:number;end:number;bindings:string[]};
export type TypeTerm =
 | {tag:'atom';origin:string;kind:Kind;injective?:boolean;positive?:boolean[]}
 | {tag:'rigid';origin:string;kind:Kind}
 | {tag:'meta';id:string;kind:Kind;scope:string[]}
 | {tag:'apply';head:TypeTerm;arguments:TypeTerm[];kind:Kind}
 | {tag:'callable';category:'fn'|'operation'|'predicate';parameters:TypeTerm[];result:TypeTerm;generics:GenericParameter[];effects:string[];contracts:ContractReference[];kind:Kind}
 | {tag:'proposition';kind:Kind}
 | {tag:'unknown';reason:string;kind:Kind};
export const atom=(origin:string,kind:Kind=TYPE,positive?:boolean[]):Extract<TypeTerm,{tag:'atom'}>=>({tag:'atom',origin,kind,injective:true,...(positive?{positive}:{})});
export const rigid=(origin:string,kind:Kind=TYPE):TypeTerm=>({tag:'rigid',origin,kind});
export const unknown=(reason:string,kind:Kind=TYPE):TypeTerm=>({tag:'unknown',reason,kind});
export const PROPOSITION:TypeTerm={tag:'proposition',kind:TYPE};
export const callable=(parameters:TypeTerm[],result:TypeTerm,category:'fn'|'operation'|'predicate'='fn',generics:GenericParameter[]=[],effects:string[]=[],contracts:ContractReference[]=[]):TypeTerm=>({tag:'callable',parameters,result,category,generics,effects,contracts,kind:TYPE});
export function application(head:TypeTerm,args:TypeTerm[],kind:Kind):TypeTerm {
  return args.length?head.tag==='apply'?{tag:'apply',head:head.head,arguments:[...head.arguments,...args],kind}:{tag:'apply',head,arguments:args,kind}:head;
}
export function termKey(t:TypeTerm):string {
  switch(t.tag){
    case 'atom':return `@${t.origin}`;case 'rigid':return `$${t.origin}`;case 'meta':return `?${t.id}`;case 'unknown':return `unknown(${t.reason})`;case 'proposition':return 'Proposition';
    case 'apply':return `${termKey(t.head)}<${t.arguments.map(termKey).join(',')}>`;
    case 'callable':return `${t.category}[${t.generics.map(p=>p.origin+':'+kindKey(p.kind)).join(',')}](${t.parameters.map(termKey).join(',')})->${termKey(t.result)} effects(${t.effects.join(',')})`;
  }
}
export function substitute(t:TypeTerm,environment:ReadonlyMap<string,TypeTerm>):TypeTerm {
  if(t.tag==='rigid')return environment.get(t.origin)??t;
  if(t.tag==='apply')return application(substitute(t.head,environment),t.arguments.map(a=>substitute(a,environment)),t.kind);
  if(t.tag==='callable')return {...t,parameters:t.parameters.map(a=>substitute(a,environment)),result:substitute(t.result,environment),generics:t.generics.filter(g=>!environment.has(g.origin))};
  return t;
}
export function termOrigins(t:TypeTerm):string[] {
  if(t.tag==='atom'||t.tag==='rigid')return [t.origin];
  if(t.tag==='apply')return [...termOrigins(t.head),...t.arguments.flatMap(termOrigins)];
  if(t.tag==='callable')return [...t.parameters.flatMap(termOrigins),...termOrigins(t.result),...t.effects];
  return [];
}
export function freeMetas(t:TypeTerm):string[]{
  if(t.tag==='meta')return [t.id];if(t.tag==='apply')return [...freeMetas(t.head),...t.arguments.flatMap(freeMetas)];
  if(t.tag==='callable')return [...t.parameters.flatMap(freeMetas),...freeMetas(t.result)];return [];
}
export function hasUnknown(t:TypeTerm):boolean {
 return t.tag==='unknown'||(t.tag==='apply'&&(hasUnknown(t.head)||t.arguments.some(hasUnknown)))||
  (t.tag==='callable'&&(t.parameters.some(hasUnknown)||hasUnknown(t.result)));
}
// Display strings are not syntax trees and may collide. Contract fulfilment
// is assessed independently of this callable skeleton.
export function identicalTerm(a:TypeTerm,b:TypeTerm):boolean {
 if(a.tag!==b.tag||kindKey(a.kind)!==kindKey(b.kind))return false;
 switch(a.tag){
  case 'unknown': return false;
  case 'proposition': return true;
  case 'meta': return b.tag==='meta'&&a.id===b.id;
  case 'rigid': return b.tag==='rigid'&&a.origin===b.origin;
  case 'atom': return b.tag==='atom'&&a.origin===b.origin;
  case 'apply':return b.tag==='apply'&&identicalTerm(a.head,b.head)&&a.arguments.length===b.arguments.length&&a.arguments.every((t,i)=>identicalTerm(t,b.arguments[i]));
  case 'callable':return b.tag==='callable'&&a.category===b.category&&a.generics.length===b.generics.length&&
   a.generics.every((g,i)=>g.origin===b.generics[i].origin&&kindKey(g.kind)===kindKey(b.generics[i].kind))&&
   a.parameters.length===b.parameters.length&&a.parameters.every((t,i)=>identicalTerm(t,b.parameters[i]))&&
   identicalTerm(a.result,b.result)&&JSON.stringify([...a.effects].sort())===JSON.stringify([...b.effects].sort());
 }
}
function opaqueApplication(t:TypeTerm):boolean {
 return t.tag==='apply'&&(t.head.tag==='rigid'||t.head.tag==='unknown'||
   (t.head.tag==='atom'&&(t.head.injective!==true||kindKey(t.kind)==='Structure')));
}
function freeOccurrence(t:TypeTerm,id:string):boolean {
 if(t.tag==='meta')return t.id===id;
 if(t.tag==='apply')return t.head.tag==='atom'&&!opaqueApplication(t)&&t.arguments.some(x=>freeOccurrence(x,id));
 return t.tag==='callable'&&(t.parameters.some(x=>freeOccurrence(x,id))||freeOccurrence(t.result,id));
}
type Authority=(a:TypeTerm,b:TypeTerm)=>StructureEqualityEvidence|undefined;
export type TypeConstraint={left:TypeTerm;right:TypeTerm;reason:string};
export type ConstraintSolution={status:EquationOutcome;substitution:Map<string,TypeTerm>;residual:TypeConstraint[];trace:EquationTrace[]};
/** Finite syntactic equality. Unknown mathematical equality is retained, not treated as injectivity. */
export class TypeSolver {
  readonly assignments=new Map<string,TypeTerm>(); readonly equations:TypeConstraint[]=[]; readonly trace:EquationTrace[]=[]; readonly residual:TypeConstraint[]=[];
  readonly kindSolver:KindSolver; private failed=false;private metaScopes=new Map<string,string[]>();private expand:(term:TypeTerm)=>TypeTerm;
  private authority?:Authority;
  constructor(kindSolver=new KindSolver(),expand:(term:TypeTerm)=>TypeTerm=t=>t,authority?:Authority){this.kindSolver=kindSolver;this.expand=expand;this.authority=authority;}
  definitionallyEqualConstructors(a:TypeTerm,b:TypeTerm):boolean{
    const args:TypeTerm[]=[];let kind=a.kind;
    if(kindKey(kind)!==kindKey(b.kind))return false;
    const occupied=new Set([...termOrigins(a),...termOrigins(b)]);
    while(kind.tag==='arrow'){
      let name='\0extensional:'+args.length;while(occupied.has(name))name+='!';
      args.push(rigid(name,kind.from));kind=kind.to;
    }
    const left=this.expand(application(a,args,kind)),right=this.expand(application(b,args,kind));
    return identicalTerm(left,right);
  }
  resolve(t:TypeTerm):TypeTerm {
    t=this.expand(t);
    if(t.tag==='meta'){const scope=this.metaScopes.get(t.id)??t.scope;const a=this.assignments.get(t.id);return a?this.resolve(a):{...t,scope};}
    if(t.tag==='apply'){
      const head=this.resolve(t.head),term=application(head,t.arguments.map(a=>this.resolve(a)),this.kindSolver.resolve(t.kind));
      return t.head.tag==='meta'&&head.tag!=='meta'?this.resolve(term):term;
    }
    if(t.tag==='callable')return {...t,parameters:t.parameters.map(p=>this.resolve(p)),result:this.resolve(t.result)};
    return {...t,kind:this.kindSolver.resolve(t.kind)};
  }
  private bind(v:Extract<TypeTerm,{tag:'meta'}>,t:TypeTerm):EquationOutcome {
    if(freeMetas(t).includes(v.id))return freeOccurrence(t,v.id)?'conflict':'unresolved';
    if(hasUnknown(t))return 'unresolved';
    const freeRigids=(x:TypeTerm):string[]=>x.tag==='rigid'?[x.origin]:x.tag==='apply'?[...freeRigids(x.head),...x.arguments.flatMap(freeRigids)]:x.tag==='callable'?[...x.parameters.flatMap(freeRigids),...freeRigids(x.result)]:[];
    if(freeRigids(t).some(o=>!v.scope.includes(o)))return 'conflict';
    const kind=this.kindSolver.unify(v.kind,t.kind);if(kind!=='solved')return kind;

    // A variable nested in this solution may not later capture a name outside the receiving scope.
    const restrict=(x:TypeTerm)=>{x=this.resolve(x);if(x.tag==='meta')this.metaScopes.set(x.id,x.scope.filter(o=>v.scope.includes(o)));else if(x.tag==='apply'){restrict(x.head);x.arguments.forEach(restrict);}else if(x.tag==='callable'){x.parameters.forEach(restrict);restrict(x.result);}};
    restrict(t);this.assignments.set(v.id,t);return 'solved';
  }
  unify(left:TypeTerm,right:TypeTerm,reason='type equality'):EquationOutcome {
    this.equations.push({left,right,reason});
    const l=this.resolve(left),r=this.resolve(right);let result:EquationOutcome='solved';
    const join=(a:EquationOutcome,b:EquationOutcome):EquationOutcome=>a==='conflict'||b==='conflict'?'conflict':a==='unresolved'||b==='unresolved'?'unresolved':'solved';
    if(l.tag==='unknown'||r.tag==='unknown')result='unresolved';
    else if(this.kindSolver.unify(l.kind,r.kind)==='conflict')result='conflict';
    else if(!this.kindSolver.complete(l.kind)||!this.kindSolver.complete(r.kind))result='unresolved';
    else if(identicalTerm(l,r)){/* Identical descriptors already satisfy the equation. */}
    else if(l.tag==='meta')result=this.bind(l,r);
    else if(r.tag==='meta')result=this.bind(r,l);
    else if(l.kind.tag==='arrow'&&this.definitionallyEqualConstructors(l,r))result='solved';
    else if(l.tag==='callable'&&r.tag==='callable'){
      if(l.category!==r.category||l.parameters.length!==r.parameters.length||l.generics.length||r.generics.length)result='conflict';
      else {
        for(let i=0;i<l.parameters.length;i++)result=join(result,this.unify(l.parameters[i],r.parameters[i],reason));
        result=join(result,this.unify(l.result,r.result,reason));
        if(JSON.stringify([...l.effects].sort())!==JSON.stringify([...r.effects].sort()))result=join(result,'unresolved');
        // Latent requirements are deliberately not erased or considered proved by structural equality.
      }
    } else if(opaqueApplication(l)||opaqueApplication(r)){
      // G.5, G.8–G.9. Forward congruence is valid even without an inverse.
      // A failed premise establishes no inequality of the applications, and
      // the premise check cannot assign a hole in the caller's solver.
      result='unresolved';
      if(l.tag==='apply'&&r.tag==='apply'&&identicalTerm(l.head,r.head)&&
        l.arguments.length===r.arguments.length&&!freeMetas(l).length&&!freeMetas(r).length&&
        !hasUnknown(l)&&!hasUnknown(r)){
        const forward=new TypeSolver(new KindSolver(),this.expand,this.authority);
        if(l.arguments.every((x,i)=>forward.unify(x,r.arguments[i],'forward congruence')==='solved')){
          result='solved';this.trace.push(...forward.trace);
        }
      }
    } else if(l.tag==='apply'&&r.tag==='apply'&&l.arguments.length!==r.arguments.length){
      const short=l.arguments.length<r.arguments.length?l:r,long=short===l?r:l;
      const sh=this.resolve(short.head),lh=this.resolve(long.head),count=long.arguments.length-short.arguments.length;
      if(sh.tag==='meta'&&lh.tag==='atom'&&lh.injective===true){
        const prefix=application(lh,long.arguments.slice(0,count),sh.kind);
        result=this.unify(sh,prefix,reason);
        if(result==='solved')for(let i=0;i<short.arguments.length;i++)result=join(result,this.unify(short.arguments[i],long.arguments[i+count],reason));
      }else result=sh.tag==='rigid'||lh.tag==='rigid'||sh.tag==='meta'||lh.tag==='meta'?'unresolved':'conflict';
    } else if(l.tag==='apply'&&r.tag==='apply'&&l.arguments.length===r.arguments.length){
      const lh=this.resolve(l.head),rh=this.resolve(r.head);
      if(lh.tag==='meta'||rh.tag==='meta'){
        // Constructor metavariables range over known constructors, not arbitrary invented type functions.
        const other=lh.tag==='meta'?rh:lh;
        if(other.tag!=='atom'||other.injective!==true)result='unresolved';
        else result=this.unify(lh,rh,reason);
      } else if(lh.tag==='atom'&&rh.tag==='atom'&&lh.origin!==rh.origin)result=kindKey(l.kind)==='Structure'?'unresolved':'conflict';
      else if(!identicalTerm(lh,rh)||lh.tag!=='atom'||lh.injective!==true||rh.tag!=='atom'||rh.injective!==true)result='unresolved';
      if(result==='solved')for(let i=0;i<l.arguments.length;i++)result=join(result,this.unify(l.arguments[i],r.arguments[i],reason));
    } else if(l.tag==='atom'&&r.tag==='atom'&&(l.injective===false||r.injective===false)&&l.kind.tag==='arrow')result='unresolved';
    else if(kindKey(l.kind)==='Structure'&&kindKey(r.kind)==='Structure')result='unresolved';
    else result='conflict';
    const evidence=result==='unresolved'&&kindKey(l.kind)==='Structure'&&kindKey(r.kind)==='Structure'?this.authority?.(l,r):undefined;
    if(evidence?.proof?.status==='established'&&!evidence.proof.usedAssumptions.length)result='solved';
    this.trace.push({left:termKey(l),right:termKey(r),result,reason,...(evidence?{evidence}:{})});
    if(result==='conflict')this.failed=true;
    if(result==='unresolved')this.residual.push({left:l,right:r,reason});
    return result;
  }
  solve(constraints:TypeConstraint[],required:TypeTerm[]=[]):ConstraintSolution {
    for(const c of constraints)this.unify(c.left,c.right,c.reason);
    // An earlier unknown equality can become established by independent local constraints.
    // Revisit it without using noninjectivity as permission to solve its arguments.
    for(;;){
      const pending=this.residual.splice(0),before=this.assignments.size+this.kindSolver.substitutions.size;
      const unique=new Map(pending.map(c=>[JSON.stringify([this.resolve(c.left),this.resolve(c.right)]),c]));
      for(const c of unique.values())this.unify(c.left,c.right,c.reason);
      if(this.assignments.size+this.kindSolver.substitutions.size===before)break;
    }
    const missing=required.flatMap(x=>freeMetas(this.resolve(x)));
    const status=this.failed?'conflict':this.residual.length||missing.length||required.some(t=>hasUnknown(this.resolve(t))||!this.kindSolver.complete(t.kind))?'unresolved':'solved';
    return {status,substitution:status!=='solved'?new Map():new Map([...this.assignments].map(([id,x])=>[id,this.resolve(x)])),residual:this.residual,trace:this.trace};
  }
}

export function replaceMetas(t:TypeTerm,substitution:ReadonlyMap<string,TypeTerm>):TypeTerm {
 if(t.tag==='meta')return substitution.get(t.id)??t;
 if(t.tag==='apply')return application(replaceMetas(t.head,substitution),t.arguments.map(a=>replaceMetas(a,substitution)),t.kind);
 if(t.tag==='callable')return {...t,parameters:t.parameters.map(a=>replaceMetas(a,substitution)),result:replaceMetas(t.result,substitution)};
 return t;
}

/** Generic SCC utility used for alias/nominal dependencies, not a runtime topology. */
export function stronglyConnected<T>(nodes:Iterable<T>,edges:(node:T)=>Iterable<T>):T[][] {
  let index=0;const indices=new Map<T,number>(),low=new Map<T,number>(),stack:T[]=[],active=new Set<T>(),result:T[][]=[];
  const universe=new Set(nodes);
  function visit(v:T){indices.set(v,index);low.set(v,index++);stack.push(v);active.add(v);
    for(const w of edges(v)){if(!universe.has(w))continue;if(!indices.has(w)){visit(w);low.set(v,Math.min(low.get(v)!,low.get(w)!));}else if(active.has(w))low.set(v,Math.min(low.get(v)!,indices.get(w)!));}
    if(low.get(v)===indices.get(v)){const group:T[]=[];let w:T;do{w=stack.pop()!;active.delete(w);group.push(w);}while(w!==v);result.push(group);}
  }
  for(const v of universe)if(!indices.has(v))visit(v);return result;
}
