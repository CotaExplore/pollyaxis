/** D.8.4, D.8.6 and D.8.9.3. This is a checker for the extracted equations.
 * Source identity, descriptor formation and external law proofs are checked
 * independently by the caller. A callback law here is a premise, never authority.
 */
import { evaluateNativeInterface, nativeInterfaceAuthority, nativeValueType, snapshotInterfaces,
  standardInterfaces, standardOrigin, validateNativeCarrier, type NativeReference, type NativeValue } from './interfaces.ts';
import { termKey } from './types.ts';
import { recursionContentKey } from './recursion-certificates.ts';
import type { RecursionLimits, RecursionResult, StructuralObservationArgument } from './recursion.ts';

type Signature = { parameterTypes: readonly string[]; resultType: string };
export type FunctionalCallbackContract = Signature & {
  reference: NativeReference; demand: 'complete'; law: 'total' | 'continuous';
};
export type FunctionalCallbackResolver = {
  admit: (contract: FunctionalCallbackContract) => RecursionResult<boolean>;
  invoke: (contract: FunctionalCallbackContract, args: readonly NativeValue[]) => RecursionResult<NativeValue>;
};
export type FunctionalExpression =
  | { tag: 'literal'; value: NativeValue }
  | { tag: 'argument'; index: number }
  | { tag: 'if'; condition: FunctionalExpression; yes: FunctionalExpression; no: FunctionalExpression }
  | { tag: 'ordering'; subject: FunctionalExpression; less: FunctionalExpression; equal: FunctionalExpression; greater: FunctionalExpression }
  | { tag: 'call' | 'primitive'; origin: string; arguments: readonly FunctionalExpression[] }
  | { tag: 'callback'; reference: NativeReference; arguments: readonly FunctionalExpression[] }
  | (Signature & { tag: 'callback-argument'; index: number; admittedOrigins: readonly string[]; arguments: readonly FunctionalExpression[] });
type Member = Signature & { body: FunctionalExpression; genericKinds?: readonly string[]; typeArguments?: readonly string[] };
export type FunctionalSystem = {
  extent: readonly string[]; functions: Readonly<Record<string, Member>>;
  callbacks?: Readonly<Record<string, FunctionalCallbackContract>>;
};
type Guard = { tag: 'ordering'; expression: FunctionalExpression; value: 'Less' | 'Equal' | 'Greater' }
  | { tag: 'if'; expression: FunctionalExpression; value: boolean };
export type FunctionalCall = {
  caller: string; callee: string; path: string; guards: readonly Guard[]; arguments: readonly FunctionalExpression[];
};
type Claim = 'continuous' | 'total-body';
type Conclusion = {
  rule: 'structural-scott-continuity' | 'structural-body-completion';
  conditional: boolean; recursiveResultsRequired: boolean;
  calls: FunctionalCall[]; callbackPremises: FunctionalCallbackContract[];
};

const core = (name: string) => '@' + standardOrigin('Core', name);
const named = (s: unknown): s is string => typeof s === 'string' && s.trim().length !== 0;
const vector = (a: unknown): a is readonly string[] => Array.isArray(a) && Array.from(a).every(named);
const same = (a: readonly string[], b: readonly string[]) => a.length === b.length && a.every((t, i) => t === b[i]);
const reference = (a: NativeReference, b: NativeReference) =>
  a?.origin === b.origin && a.revision === b.revision && a.scope === b.scope;
const validSignature = (s: Signature) => s && vector(s.parameterTypes) && named(s.resultType);
const callable = (s: Signature) => 'fn[](' + s.parameterTypes.join(',') + ')->' + s.resultType + ' effects()';
let canonical: ReturnType<typeof standardInterfaces> | undefined;
function environment() { return canonical ??= snapshotInterfaces(standardInterfaces()); }

class Halt extends Error {
  result: RecursionResult<never>;
  constructor(result: RecursionResult<never>) { super(result.reason); this.result = result; }
}
function invalid(reason: string): never { throw new Halt({status:'invalid', category:'invalidity', reason}); }
function unsupported(reason: string): never { throw new Halt({status:'unresolved', category:'unsupported', reason}); }
function exhausted(): never {
  throw new Halt({status:'unresolved', category:'resource-exhaustion', reason:'Functional recursion resource limit reached without a completion conclusion'});
}
function refuted(reason: string): never { throw new Halt({status:'refuted', category:'refutation', reason}); }
function valueOf<T>(result: RecursionResult<T>): T {
  if (result.status !== 'established') {
    const {status, category, reason, witness} = result;
    throw new Halt({status, ...(category && {category}), ...(reason && {reason}), ...(witness !== undefined && {witness})});
  }
  if (result.value === undefined) throw new Error('An established functional observation supplied no value');
  return result.value;
}
class Budget {
  steps: number;
  bits: number;
  depth: number;
  constructor(limits: RecursionLimits = {}) {
    this.steps = limits.maxSteps ?? 1_000_000;
    this.bits = limits.maxIntegerBits ?? 1_000_000;
    this.depth = limits.maxSyntaxDepth ?? 512;
    if (![this.steps,this.bits,this.depth].every(x => Number.isSafeInteger(x) && x > 0)) invalid('Expected positive safe functional checking limits');
  }
  spend(depth = 0) {
    if (--this.steps < 0 || depth > this.depth) exhausted();
  }
  datum(value: NativeValue, expected?: string, mechanism = false): NativeValue {
    const stack: [unknown,number][] = [[value,0]], seen = new Set<object>();
    while (stack.length) {
      const [x,d] = stack.pop()!;
      this.spend(d);
      if (typeof x === 'bigint' && (x < 0n ? -x : x).toString(2).length > this.bits) exhausted();
      if (typeof x !== 'object' || !x || seen.has(x)) continue;
      seen.add(x);
      for (const y of Object.values(x)) stack.push([y,d+1]);
    }
    const error = validateNativeCarrier(value) ||
      (expected !== undefined && nativeValueType(value) !== expected && 'Functional observation changed its exact descriptor');
    if (error) {
      if (mechanism) throw new Error(error);
      invalid(error);
    }
    return value;
  }
}
function checked<T>(limits: RecursionLimits | undefined, work: (budget: Budget) => T): RecursionResult<T> {
  try { return {status:'established', value:work(new Budget(limits))}; }
  catch (e) {
    if (e instanceof Halt) return e.result;
    if (e instanceof RangeError && /budget|call stack|length/i.test(e.message))
      return {status:'unresolved', category:'resource-exhaustion', reason:'Functional representation exceeds the checking resource limit'};
    return {status:'engine-failure', category:'engine-failure', reason:e instanceof Error ? e.message : String(e)};
  }
}

/** Constants and projections are continuous. Strict finite lifts and case
 * selection on flat tags preserve continuity. Application is continuous in both
 * arguments. For body completion, the same induction instead assumes the
 * completion of each recorded call and requires total callback laws. */
function derive(model: FunctionalSystem, claim: Claim, budget: Budget): Conclusion {
  const {extent, functions, callbacks = {}} = model;
  if (!vector(extent) || !extent.length || new Set(extent).size !== extent.length ||
      !functions || Object.keys(functions).length !== extent.length ||
      !extent.every(origin => Object.hasOwn(functions,origin) && validSignature(functions[origin])))
    invalid('The complete typed functional extent must contain every member exactly once');
  if (claim !== 'continuous' && claim !== 'total-body') unsupported('No functional theorem for this requested interpretation');
  for (const origin of extent) {
    const {genericKinds = [], typeArguments = []} = functions[origin];
    if (!vector(genericKinds) || !vector(typeArguments) || genericKinds.length !== typeArguments.length)
      invalid('Generic kind and substitution vectors must match exactly');
  }
  const calls: FunctionalCall[] = [], premises = new Map<string,FunctionalCallbackContract>();
  function law(origin: string) {
    if (!Object.hasOwn(callbacks,origin)) unsupported('No independently admitted callback law for this dependency');
    const c = callbacks[origin];
    if (!validSignature(c) || !c.reference || c.reference.origin !== origin ||
        !named(c.reference.scope) || !named(c.reference.revision)) invalid('Malformed callback law or origin');
    if (c.demand !== 'complete' || (c.law !== 'continuous' && c.law !== 'total'))
      unsupported('An exact strict observation law is required for this callback');
    if (claim === 'total-body' && c.law !== 'total') unsupported('Body completion requires callback totality');
    premises.set(origin,c);
    return c;
  }
  for (const caller of [...extent].sort()) {
    const member = functions[caller];
    function visit(e: FunctionalExpression, path: string, guards: Guard[], depth: number): string {
      budget.spend(depth);
      if (!e || typeof e !== 'object') invalid('Missing functional expression at ' + path);
      const argument = (index: number) => {
        if (!Number.isSafeInteger(index) || index < 0 || index >= member.parameterTypes.length)
          invalid('Parameter lost its binding at ' + path);
        return member.parameterTypes[index];
      };
      const child = (v: FunctionalExpression, field: string, guard?: Guard) =>
        visit(v,path + '.' + field,guard ? [...guards,guard] : guards,depth + 1);
      const apply = (s: Signature, args: readonly FunctionalExpression[]) => {
        if (!Array.isArray(args) || args.length !== s.parameterTypes.length) invalid('Incorrect arity at ' + path);
        for (let i = 0; i < args.length; i++)
          if (child(args[i],'arguments[' + i + ']') !== s.parameterTypes[i]) invalid('Incorrect argument descriptor at ' + path);
        return s.resultType;
      };
      switch (e.tag) {
        case 'literal': return nativeValueType(budget.datum(e.value));
        case 'argument': return argument(e.index);
        case 'if': {
          if (child(e.condition,'condition') !== core('Boolean')) invalid('Expected a Boolean guard at ' + path);
          const yes = child(e.yes,'yes',{tag:'if',expression:e.condition,value:true});
          if (child(e.no,'no',{tag:'if',expression:e.condition,value:false}) !== yes) invalid('Conditional result descriptors differ at ' + path);
          return yes;
        }
        case 'ordering': {
          if (child(e.subject,'subject') !== core('Ordering')) invalid('Expected an Ordering subject at ' + path);
          const less = child(e.less,'less',{tag:'ordering',expression:e.subject,value:'Less'});
          const equal = child(e.equal,'equal',{tag:'ordering',expression:e.subject,value:'Equal'});
          const greater = child(e.greater,'greater',{tag:'ordering',expression:e.subject,value:'Greater'});
          if (less !== equal || equal !== greater) invalid('Ordering result descriptors differ at ' + path);
          return less;
        }
        case 'call': {
          if (!Object.hasOwn(functions,e.origin)) invalid('A call leaves the joint extent at ' + path);
          const callee = functions[e.origin];
          if (!same(member.genericKinds ?? [],callee.genericKinds ?? []) ||
              !same(member.typeArguments ?? [],callee.typeArguments ?? []))
            unsupported('A changed generic recursive instance requires its own substitution theorem');
          calls.push({caller,callee:e.origin,path,guards,arguments:e.arguments});
          return apply(callee,e.arguments);
        }
        case 'primitive': {
          const p = nativeInterfaceAuthority(e.origin,environment());
          if (typeof p === 'string' || !['Integer','Rational','Text'].includes(p.module.name) ||
              p.binding.type?.tag !== 'callable' || p.binding.type.generics.length || p.binding.type.effects.length)
            unsupported('No checked strict primitive rule at ' + path);
          return apply({parameterTypes:p.binding.type.parameters.map(termKey),resultType:termKey(p.binding.type.result)},e.arguments);
        }
        case 'callback': {
          const c = law(e.reference.origin);
          if (!reference(e.reference,c.reference)) invalid('Changed callback revision or scope at ' + path);
          return apply(c,e.arguments);
        }
        case 'callback-argument': {
          if (!validSignature(e) || argument(e.index) !== callable(e)) invalid('Callback parameter signature mismatch at ' + path);
          if (!vector(e.admittedOrigins) || !e.admittedOrigins.length) unsupported('A callback parameter requires an exact independently admitted family');
          if (new Set(e.admittedOrigins).size !== e.admittedOrigins.length) invalid('Duplicate callback origin at ' + path);
          for (const origin of e.admittedOrigins) {
            const c = law(origin);
            if (!same(c.parameterTypes,e.parameterTypes) || c.resultType !== e.resultType)
              invalid('Incompatible callback domain at ' + path);
          }
          return apply(e,e.arguments);
        }
        default: unsupported('No compositional rule at ' + path);
      }
    }
    if (visit(member.body,'body',[],0) !== member.resultType) invalid('Body result does not match the declared result of ' + caller);
  }
  const recursiveResultsRequired = claim === 'total-body' && calls.length > 0;
  return {rule:claim === 'continuous' ? 'structural-scott-continuity' : 'structural-body-completion',
    conditional:recursiveResultsRequired || premises.size > 0,recursiveResultsRequired,calls,
    callbackPremises:[...premises.keys()].sort().map(id => premises.get(id)!)};
}

export function verifyFunctionalSystem(model: FunctionalSystem, claim: Claim, limits?: RecursionLimits): RecursionResult<Conclusion> {
  return checked(limits,budget => derive(model,claim,budget));
}

type Cell = {
  id: number; value?: NativeValue; run?: () => void;
  waiting: Set<Frame>;
};
type Frame = { member: string; cells: Cell[]; signature: string };
type FunctionalInput = StructuralObservationArgument | { tag:'value-observation'; type:string; read:()=>RecursionResult<NativeValue> };

/** Demand-directed observation of the least solution. A call argument is
 * suspended in its own lexical environment. Arguments forwarded unchanged
 * share the exact cell, including the result of any external read. The stack
 * contains only strict dependencies of the current observation. */
export function evaluateFunctional(model: FunctionalSystem, origin: string, inputs: readonly FunctionalInput[],
  limits?: RecursionLimits, resolver?: FunctionalCallbackResolver): RecursionResult<NativeValue> {
  return checked(limits, budget => {
    derive(model,'continuous',budget);
    if (!Object.hasOwn(model.functions,origin)) invalid('The requested member is outside the exact joint extent');
    const selected = model.functions[origin];
    if (!Array.isArray(inputs) || inputs.length !== selected.parameterTypes.length)
      invalid('The requested functional observation has the wrong input count');
    const stack: (()=>void)[] = [], active = new Map<string,Frame>(), supplied = new Map<FunctionalInput,Cell>();
    let sequence = 0, output: NativeValue | undefined;
    function cell(value?: NativeValue, run?: ()=>void): Cell {
      return {id:++sequence,value,run,waiting:new Set()};
    }
    function index(frame: Frame) {
      const fn = model.functions[frame.member];
      const signature = recursionContentKey([frame.member,fn.parameterTypes,fn.resultType,fn.genericKinds ?? [],fn.typeArguments ?? [],
        frame.cells.map(c => c.value ? ['value',c.value] : ['deferred',c.id])]);
      if (active.has(signature)) throw new Halt({
        status:'unresolved',category:'noncompletion',
        reason:'A strict demand re-entered an identical deterministic invocation of the partial functional',
        witness:{kind:'strict-demand-cycle',signature}
      });
      frame.signature = signature;
      active.set(signature,frame);
    }
    function complete(c: Cell) {
      if (!output) throw new Error('Missing deferred computation result');
      c.value = output;
      c.run = undefined;
      // An argument observation refines the key, never the identity of a
      // running frame. Remove its previous entry before installing the new one.
      for (const frame of c.waiting) {
        budget.spend();
        active.delete(frame.signature);
        index(frame);
      }
      c.waiting.clear();
    }
    function force(c: Cell) {
      if (c.value) { output = c.value; return; }
      if (!c.run) unsupported('No derivation for this deferred observation');
      stack.push(() => complete(c),c.run);
    }
    function delayed(e: FunctionalExpression, env: Cell[]): Cell {
      if (e.tag === 'argument') return env[e.index];
      if (e.tag === 'literal') return cell(e.value);
      return cell(undefined,() => evaluate(e,env));
    }
    function invoke(member: string, cells: Cell[]) {
      const fn = model.functions[member], frame: Frame = {member,cells,signature:''};
      index(frame);
      for (const c of cells) if (!c.value) c.waiting.add(frame);
      stack.push(() => {
        active.delete(frame.signature);
        for (const c of cells) c.waiting.delete(frame);
        if (!output || nativeValueType(output) !== fn.resultType) throw new Error('Functional result changed its checked descriptor');
      }, () => evaluate(fn.body,cells));
    }
    function apply(e: Extract<FunctionalExpression,{ arguments: readonly FunctionalExpression[] }>, env: Cell[], actual?: NativeValue) {
      let contract: FunctionalCallbackContract | undefined;
      if (e.tag === 'callback') contract = model.callbacks![e.reference.origin];
      if (e.tag === 'callback-argument') {
        if (actual?.tag !== 'callable' || !e.admittedOrigins.includes(actual.reference.origin))
          refuted('Callback value is outside the exact independently admitted domain');
        contract = model.callbacks![actual.reference.origin];
        if (!reference(actual.reference,contract.reference) || !same(actual.parameterTypes,contract.parameterTypes) ||
            actual.resultType !== contract.resultType) refuted('Callback identity is outside the exact independently admitted domain');
      }
      if (contract) {
        if (!resolver) unsupported('A callback needs its independently admitted implementation and law');
        if (valueOf(resolver.admit(structuredClone(contract))) !== true) unsupported('Callback has no independently admitted law');
      }
      const values: NativeValue[] = [];
      stack.push(() => {
        if (e.tag === 'primitive') {
          const r = evaluateNativeInterface(e.origin,values,{environment:environment(),scope:'pollyaxis.recursion'});
          if (r.status === 'engine-failure') throw new Error(r.reason ?? 'Native computation failed');
          if (r.status !== 'established' || !r.value) unsupported(r.reason ?? 'A primitive observation is unavailable');
          output = budget.datum(r.value,undefined,true);
        } else {
          if (!contract || !resolver) throw new Error('Lost independently admitted callback identity');
          const returned = valueOf(resolver.invoke(structuredClone(contract),structuredClone(values)));
          output = structuredClone(budget.datum(returned,contract.resultType,true));
        }
      });
      for (let i = e.arguments.length - 1; i >= 0; i--) {
        stack.push(() => { values[i] = output!; },() => evaluate(e.arguments[i],env));
      }
    }
    function evaluate(e: FunctionalExpression, env: Cell[]) {
      switch (e.tag) {
        case 'argument': force(env[e.index]); break;
        case 'literal': output = e.value; break;
        case 'call': invoke(e.origin,e.arguments.map(a => delayed(a,env))); break;
        case 'if':
          stack.push(() => {
            if (output?.tag !== 'boolean') throw new Error('Missing Boolean guard result');
            evaluate(output.value ? e.yes : e.no,env);
          },() => evaluate(e.condition,env));
          break;
        case 'ordering':
          stack.push(() => {
            if (output?.tag !== 'ordering') throw new Error('Missing Ordering guard result');
            evaluate(output.value === 'Less' ? e.less : output.value === 'Equal' ? e.equal : e.greater,env);
          },() => evaluate(e.subject,env));
          break;
        case 'callback-argument':
          stack.push(() => apply(e,env,output),() => force(env[e.index]));
          break;
        case 'primitive': case 'callback': apply(e,env); break;
      }
    }
    function input(a: FunctionalInput, i: number) {
      const expected = selected.parameterTypes[i];
      const type = a.tag === 'unavailable' || a.tag === 'value-observation' ? a.type :
        a.tag === 'list-observation' || a.tag === 'list-spine' ? '@' + standardOrigin('Collections','List') + '<' + a.elementType + '>' : nativeValueType(a);
      if (expected !== type) invalid('The functional argument has the wrong descriptor');
      const known = supplied.get(a);
      if (known) return known;
      let c: Cell;
      switch (a.tag) {
        case 'unavailable': c = cell(undefined,() => unsupported('A demanded argument observation is unavailable')); break;
        case 'value-observation': c = cell(undefined,() => {
          output = structuredClone(budget.datum(valueOf(a.read()),expected,true));
        }); break;
        case 'list-observation': case 'list-spine':
          if (!Number.isSafeInteger(a.length) || a.length < 0) invalid('Malformed finite list extent');
          c = cell(undefined,() => {
            const items: NativeValue[] = [];
            for (let j = 0; j < a.length; j++) {
              if (a.tag !== 'list-observation') unsupported('The list spine alone does not supply its demanded elements');
              items.push(structuredClone(budget.datum(valueOf(a.read(j)),a.elementType,true)));
            }
            output = {tag:'list',elementType:a.elementType,items};
          }); break;
        default: c = cell(structuredClone(budget.datum(a,expected)));
      }
      supplied.set(a,c);
      return c;
    }
    invoke(origin,Array.from(inputs,input));
    while (stack.length) { budget.spend(); stack.pop()!(); }
    if (!output) throw new Error('No functional observation was produced');
    return structuredClone(output);
  });
}
