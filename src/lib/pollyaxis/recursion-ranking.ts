/** D.8.4. A lexicographic descent proof on a fixed finite product of
 * naturals, or a conditional statement about an independently proved order.
 * All recursive call sites come from the typed total-body derivation.
 */
import { standardOrigin, type NativeReference } from './interfaces.ts';
import { verifyFunctionalSystem, type FunctionalCall, type FunctionalExpression, type FunctionalSystem } from './recursion-functional.ts';
import type { RecursionLimits, RecursionResult } from './recursion.ts';

export type IntegerLinearForm = { constant: bigint; coefficients: Readonly<Record<number,bigint>> };
export type RecursionRanking =
  | {kind:'natural-lexicographic'; ranks:Readonly<Record<string,readonly IntegerLinearForm[]>>}
  | {kind:'proved-relation'; relation:NativeReference; measureDescriptors:Readonly<Record<string,readonly string[]>>};
type Site = {caller:string; callee:string; path:string; component:number | 'infeasible'};
type Conclusion =
  | {measure:'componentwise-max-zero-of-integer-affine-forms'; arity:number; descent:Site[]}
  | {measure:'independent-relation'; conditional:true; requiredPremise:'well-founded-relation-and-call-decrease'; relation:NativeReference; calls:FunctionalCall[]};

const integer = '@' + standardOrigin('Core','Integer');
const add = standardOrigin('Integer','add'), subtract = standardOrigin('Integer','subtract');
const multiply = standardOrigin('Integer','multiply'), compare = standardOrigin('Integer','compare');
class Fault extends Error {
  result: RecursionResult<never>;
  constructor(result: RecursionResult<never>) { super(result.reason); this.result = result; }
}
function invalid(reason:string):never { throw new Fault({status:'invalid',category:'invalidity',reason}); }
function unresolved(reason:string,witness:unknown):never {
  throw new Fault({status:'unresolved',category:'unsupported',reason,witness});
}
function exhausted():never {
  throw new Fault({status:'unresolved',category:'resource-exhaustion',reason:'Affine descent checking reached its resource limit'});
}

// A row represents c + sum a_i x_i >= 0. Retain exact integer coefficients
// even during rational elimination. Zero coefficients are removed canonically.
type Row = { c:bigint; a:Map<number,bigint> };
const constant = (c:bigint):Row => ({c,a:new Map()});
class LinearCheck {
  remaining:number;
  bits:number;
  constructor(limits:RecursionLimits) {
    this.remaining = limits.maxSteps ?? 1_000_000;
    this.bits = limits.maxIntegerBits ?? 1_000_000;
  }
  step() { if (--this.remaining < 0) exhausted(); }
  exact(n:bigint) {
    this.step();
    if (typeof n !== 'bigint') invalid('A rank coefficient is not an exact Integer');
    if ((n < 0n ? -n : n).toString(2).length > this.bits) exhausted();
    return n;
  }
  rank(form:IntegerLinearForm, types:readonly string[]):Row {
    if (!form || typeof form.coefficients !== 'object' || !form.coefficients || Array.isArray(form.coefficients))
      invalid('Expected an exact affine rank with indexed coefficients');
    const out = constant(this.exact(form.constant));
    for (const [key,w] of Object.entries(form.coefficients)) {
      const i = Number(key);
      if (!Number.isSafeInteger(i) || i < 0 || String(i) !== key || types[i] !== integer)
        invalid('An affine rank must refer to an exact Integer parameter of its own member');
      if (this.exact(w)) out.a.set(i,w);
    }
    return out;
  }
  combine(x:Row, u:bigint, y:Row, v:bigint, offset = 0n):Row {
    const out = constant(this.exact(this.exact(x.c*u) + this.exact(y.c*v) + offset));
    for (const [i,w] of x.a) if (u) out.a.set(i,this.exact(u*w));
    for (const [i,w] of y.a) {
      const c = this.exact((out.a.get(i) ?? 0n) + this.exact(v*w));
      if (c) out.a.set(i,c); else out.a.delete(i);
    }
    return out;
  }
  negate(x:Row):Row { return this.combine(x,-1n,constant(0n),0n); }
  affine(e:FunctionalExpression):Row | undefined {
    this.step();
    if (e.tag === 'literal' && e.value.tag === 'integer') return constant(this.exact(e.value.value));
    if (e.tag === 'argument') return {c:0n,a:new Map([[e.index,1n]])};
    if (e.tag !== 'primitive' || ![add,subtract,multiply].includes(e.origin)) return;
    const x = this.affine(e.arguments[0]), y = this.affine(e.arguments[1]);
    if (!x || !y) return;
    if (e.origin === add || e.origin === subtract) return this.combine(x,1n,y,e.origin === add ? 1n : -1n);
    if (!x.a.size) return this.combine(y,x.c,constant(0n),0n);
    if (!y.a.size) return this.combine(x,y.c,constant(0n),0n);
  }
  substitute(rank:Row, args:readonly FunctionalExpression[]):Row | undefined {
    let out = constant(rank.c);
    for (const [i,w] of rank.a) {
      const x = this.affine(args[i]);
      if (!x) return;
      out = this.combine(out,1n,x,w);
    }
    return out;
  }
  constraints(call:FunctionalCall):Row[] {
    const rows:Row[] = [];
    for (const guard of call.guards) {
      this.step();
      const e = guard.expression;
      if (e.tag === 'literal' && (e.value.tag === 'boolean' || e.value.tag === 'ordering') && e.value.value !== guard.value)
        return [constant(-1n)];
      // Ignoring a guard without a linear rule enlarges the domain of the
      // implication. It can lose proofs but cannot justify a false descent.
      if (guard.tag !== 'ordering' || e.tag !== 'primitive' || e.origin !== compare) continue;
      const x = this.affine(e.arguments[0]), y = this.affine(e.arguments[1]);
      if (!x || !y) continue;
      if (guard.value === 'Equal') rows.push(this.combine(x,1n,y,-1n),this.combine(y,1n,x,-1n));
      else if (guard.value === 'Greater') rows.push(this.combine(x,1n,y,-1n,-1n));
      else rows.push(this.combine(y,1n,x,-1n,-1n));
    }
    return rows;
  }
  /** Fourier–Motzkin projection. The coefficients of the eliminated variable
   * have opposite signs, so both multipliers are strictly positive. A negative
   * constant row proves rational infeasibility and thus integer infeasibility.
   * Failure to find a contradiction never counts as a counterexample. */
  impossible(input:Row[]):boolean {
    let rows = input;
    while (rows.length) {
      const positive:Row[] = [], negative:Row[] = [], remaining:Row[] = [];
      let index:number | undefined;
      for (const row of rows) {
        this.step();
        if (!row.a.size) { if (row.c < 0n) return true; continue; }
        index ??= row.a.keys().next().value!;
        const k = row.a.get(index) ?? 0n;
        (k > 0n ? positive : k < 0n ? negative : remaining).push(row);
      }
      if (index === undefined) return false;
      for (const p of positive) for (const n of negative)
        remaining.push(this.combine(p,-n.a.get(index)!,n,p.a.get(index)!));
      rows = remaining;
    }
    return false;
  }
  /** On integer arguments the negation of a >= b + gap is b - a + gap - 1 >= 0. */
  proves(rows:Row[], a:Row, b:Row, gap:bigint):boolean {
    return this.impossible([...rows,this.combine(b,1n,a,-1n,gap-1n)]);
  }
  site(call:FunctionalCall, ranks:Map<string,Row[]>):Site {
    const {caller,callee,path} = call, rows = this.constraints(call);
    if (this.impossible(rows)) return {caller,callee,path,component:'infeasible'};
    const from = ranks.get(caller)!, to = ranks.get(callee)!;
    for (let i = 0; i < from.length; i++) {
      const before = from[i], after = this.substitute(to[i],call.arguments);
      if (!after) break;
      // Equality of each previous raw pair implies equality after clamping.
      // A positive before and smaller after also decrease after clamping,
      // including jumps to a negative raw value. Later ranks may reset.
      if (this.proves(rows,before,constant(0n),1n) && this.proves(rows,before,after,1n))
        return {caller,callee,path,component:i};
      if (!this.proves(rows,before,after,0n) || !this.proves(rows,after,before,0n)) break;
    }
    unresolved('No checked natural lexicographic descent for the guarded call at ' + path,call);
  }
}

export function verifyRankedRecursion(model:FunctionalSystem, ranking:RecursionRanking, limits:RecursionLimits = {}):RecursionResult<Conclusion> {
  const total = verifyFunctionalSystem(model,'total-body',limits);
  if (total.status !== 'established' || !total.value) {
    const {value: _result, ...failure} = total;
    return failure;
  }
  const calls = total.value.calls;
  try {
    const check = new LinearCheck(limits);
    const covers = (table:object) => table && Object.keys(table).length === model.extent.length &&
      model.extent.every(id => Object.hasOwn(table,id));
    if (ranking?.kind === 'proved-relation') {
      // The caller must discharge this premise using the exact target (source,
      // relation, full tagged domains, body and all call sites) before admission.
      const {relation,measureDescriptors} = ranking;
      if (!relation || ![relation.origin,relation.scope,relation.revision].every(s => typeof s === 'string' && s.trim()) ||
          !covers(measureDescriptors)) invalid('An external descent theorem requires an exact relation and complete tagged domains');
      for (const id of model.extent) {
        const domain = measureDescriptors[id];
        if (!Array.isArray(domain) || !Array.from(domain).every(t => typeof t === 'string' && t.trim()))
          invalid('Malformed external descent measure descriptor');
      }
      return {status:'established',value:{measure:'independent-relation',conditional:true,relation,
        requiredPremise:'well-founded-relation-and-call-decrease',calls}};
    }
    if (ranking?.kind !== 'natural-lexicographic') unresolved('No checked descent rule for this relation',ranking);
    if (!covers(ranking.ranks)) invalid('Ranks must cover the complete tagged extent');
    const ranks = new Map<string,Row[]>();
    let arity = 0;
    for (const id of model.extent) {
      const tuple = ranking.ranks[id];
      if (!Array.isArray(tuple) || !tuple.length || (arity && tuple.length !== arity))
        invalid('Every member must use the same nonempty finite rank arity');
      arity = tuple.length;
      ranks.set(id,Array.from(tuple,form => check.rank(form,model.functions[id].parameterTypes)));
    }
    return {status:'established',value:{measure:'componentwise-max-zero-of-integer-affine-forms',
      arity,descent:calls.map(call => check.site(call,ranks))}};
  } catch (e) {
    if (e instanceof Fault) return e.result;
    return {status:'engine-failure',category:'engine-failure',reason:e instanceof Error ? e.message : String(e)};
  }
}
