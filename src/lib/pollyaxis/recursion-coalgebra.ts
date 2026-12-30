/** D.8.7 and D.8.9. A stream state is tagged by its declaration and its
 * parameter tuple. A finite, total step emits exactly once and closes over
 * this same state domain. Formation of the source carrier and identification
 * with the final stream are separate premises checked by source-recursion. */
import { nativeValueType, standardOrigin, type NativeValue } from './interfaces.ts';
import { evaluateFunctional, verifyFunctionalSystem, type FunctionalCallbackContract,
  type FunctionalCallbackResolver, type FunctionalExpression, type FunctionalSystem } from './recursion-functional.ts';
import type { ProductivePrefix, ProductiveRecursionConclusion, RecursionLimits,
  RecursionResult, StructuralObservationArgument } from './recursion.ts';

export type CoalgebraStep =
  | { tag: 'emit'; head: FunctionalExpression; tail: { origin: string; arguments: readonly FunctionalExpression[] } }
  | { tag: 'if'; condition: FunctionalExpression; yes: CoalgebraStep; no: CoalgebraStep }
  | { tag: 'ordering'; subject: FunctionalExpression; less: CoalgebraStep; equal: CoalgebraStep; greater: CoalgebraStep };
type State = {
  parameterTypes: readonly string[]; body: CoalgebraStep;
  genericKinds?: readonly string[]; typeArguments?: readonly string[];
};
export type CoalgebraSystem = {
  extent: readonly string[]; streamType: string; elementType: string;
  streams: Readonly<Record<string, State>>; callbacks?: Readonly<Record<string, FunctionalCallbackContract>>;
};
type Conclusion = ProductiveRecursionConclusion & {
  streamType: string; elementType: string; conditional: boolean;
  callbackPremises: readonly FunctionalCallbackContract[];
};
const bool = '@' + standardOrigin('Core', 'Boolean'), ordering = '@' + standardOrigin('Core', 'Ordering');
const text = (s: unknown): s is string => typeof s === 'string' && s.length > 0;
const vector = (xs: readonly string[]) => Array.isArray(xs) && [...xs].every(text);
const same = (xs: readonly string[] = [], ys: readonly string[] = []) =>
  xs.length === ys.length && xs.every((x, i) => x === ys[i]);

class Stop extends Error {
  result: RecursionResult<never>;
  constructor(result: RecursionResult<never>) { super(result.reason); this.result = result; }
}
function requireThat(condition: unknown, reason: string): asserts condition {
  if (!condition) throw new Stop({ status: 'invalid', category: 'invalidity', reason });
}
function unsupported(reason: string): never {
  throw new Stop({ status: 'unresolved', category: 'unsupported', reason });
}
function exhausted(): never {
  throw new Stop({ status: 'unresolved', category: 'resource-exhaustion', reason: 'Stream observation resource limit reached' });
}
function checked<T>(r: RecursionResult<T>): T {
  if (r.status !== 'established' || r.value === undefined) {
    if (r.status === 'established') throw new Error('Missing value in established stream computation');
    throw new Stop({ status: r.status, reason: r.reason, category: r.category, witness: r.witness });
  }
  return r.value;
}
function run<T>(limits: RecursionLimits, action: (charge: () => void) => T): RecursionResult<T> {
  try {
    let remaining = limits.maxSteps ?? 1000000;
    requireThat([remaining, limits.maxIntegerBits ?? 1000000, limits.maxSyntaxDepth ?? 512]
      .every(x => Number.isSafeInteger(x) && x > 0), 'Stream resource limits must be positive safe integers');
    return { status: 'established', value: action(() => { if (--remaining < 0) exhausted(); }) };
  } catch (error) {
    if (error instanceof Stop) return error.result;
    return { status: 'engine-failure', category: 'engine-failure', reason: error instanceof Error ? error.message : String(error) };
  }
}

/** Reuse the exact typed functional grammar for each finite computation.
 * A recursive result assumption would make this progress argument circular. */
function expression(system: CoalgebraSystem, origin: string, body: FunctionalExpression, resultType: string): FunctionalSystem {
  const { parameterTypes, genericKinds, typeArguments } = system.streams[origin];
  return { extent: [origin], functions: { [origin]: { parameterTypes, genericKinds, typeArguments, resultType, body } },
    callbacks: system.callbacks };
}

function check(system: CoalgebraSystem, limits: RecursionLimits, charge: () => void): Conclusion {
  requireThat(system && text(system.streamType) && text(system.elementType) && vector(system.extent) &&
    system.extent.length > 0 && new Set(system.extent).size === system.extent.length && system.streams &&
    Object.keys(system.streams).length === system.extent.length && system.extent.every(o => Object.hasOwn(system.streams, o)),
    'The complete typed stream extent must match the state equations exactly');
  const extent = [...system.extent].sort(), premises = new Map<string, FunctionalCallbackContract>();
  for (const origin of extent) {
    charge();
    const state = system.streams[origin];
    requireThat(state && vector(state.parameterTypes) && vector(state.genericKinds ?? []) && vector(state.typeArguments ?? []) &&
      (state.genericKinds?.length ?? 0) === (state.typeArguments?.length ?? 0), 'Malformed stream parameter or generic descriptor vector');
  }
  for (const origin of extent) {
    const state = system.streams[origin];
    const finite = (body: FunctionalExpression, type: string) => {
      const pending = [body];
      while (pending.length) {
        charge();
        const part = pending.pop();
        requireThat(part && typeof part === 'object', 'Malformed computed stream observation');
        if (part.tag === 'call') unsupported('Unguarded recursive dependency inside a finite stream step');
        if (part.tag === 'if') pending.push(part.condition, part.yes, part.no);
        else if (part.tag === 'ordering') pending.push(part.subject, part.less, part.equal, part.greater);
        else if ('arguments' in part) {
          requireThat(Array.isArray(part.arguments), 'A finite operation requires an argument vector');
          for (const argument of part.arguments) pending.push(argument);
        }
      }
      const conclusion = checked(verifyFunctionalSystem(expression(system, origin, body, type), 'total-body', limits));
      if (conclusion.calls.length) unsupported('A finite stream computation relies on an unchecked recursive result');
      for (const law of conclusion.callbackPremises) {
        if (law.law !== 'total') unsupported('A stream callback needs its exact totality law');
        premises.set(law.reference.origin, law);
      }
    };
    const visit = (step: CoalgebraStep, depth: number) => {
      charge();
      if (depth > (limits.maxSyntaxDepth ?? 512)) exhausted();
      requireThat(step && typeof step === 'object', 'Missing productive branch');
      if (step.tag === 'if') {
        finite(step.condition, bool); visit(step.yes, depth + 1); visit(step.no, depth + 1);
      } else if (step.tag === 'ordering') {
        finite(step.subject, ordering);
        visit(step.less, depth + 1); visit(step.equal, depth + 1); visit(step.greater, depth + 1);
      } else if (step.tag === 'emit') {
        finite(step.head, system.elementType);
        const tail = step.tail;
        requireThat(tail && text(tail.origin) && Array.isArray(tail.arguments), 'Malformed delayed successor');
        if (!Object.hasOwn(system.streams, tail.origin)) unsupported('The delayed successor exits the admitted stream extent');
        const next = system.streams[tail.origin];
        if (!same(state.genericKinds, next.genericKinds) || !same(state.typeArguments, next.typeArguments))
          unsupported('A changed generic stream instance needs an independent transport theorem');
        requireThat(tail.arguments.length === next.parameterTypes.length, 'The delayed successor changes its parameter arity');
        for (let i = 0; i < tail.arguments.length; ++i) finite(tail.arguments[i], next.parameterTypes[i]);
      } else unsupported('No progress theorem for this stream construction');
    };
    visit(state.body, 0);
  }
  return { kind: 'productive', extent, elementType: system.elementType, streamType: system.streamType,
    induction: 'requested-finite-prefix-length', restrictions: 'prefix-truncation', wholeObjectCompletion: false,
    conditional: premises.size > 0, callbackPremises: [...premises.values()] };
}

export function verifyCoalgebra(system: CoalgebraSystem, limits: RecursionLimits = {}): RecursionResult<Conclusion> {
  return run(limits, charge => check(system, limits, charge));
}

function argumentType(arg: StructuralObservationArgument) {
  if (arg.tag === 'unavailable' || arg.tag === 'value-observation') return arg.type;
  if (arg.tag === 'list-spine' || arg.tag === 'list-observation') return '@' + standardOrigin('Collections', 'List') + '<' + arg.elementType + '>';
  return nativeValueType(arg);
}
function delayed(type: string, read: () => RecursionResult<NativeValue>): StructuralObservationArgument {
  let cached: RecursionResult<NativeValue> | undefined;
  // Cross the functional evaluator boundary with a judgement, including
  // exhaustion of the shared prefix budget while reading a successor.
  let pending: typeof read | undefined = read;
  return { tag: 'value-observation', type, read: () => {
    if (pending) {
      try { cached = pending(); }
      catch (error) {
        if (!(error instanceof Stop)) throw error;
        cached = error.result;
      }
      pending = undefined;
    }
    return cached!;
  } };
}

/** Each iteration shortens the observation by exactly one. The deterministic
 * step does not inspect the remaining length, so truncation commutes with it.
 * Successor arguments capture the old state simultaneously and are shared on
 * demand. A prefix of length zero reads no input value. */
export function observeCoalgebra(system: CoalgebraSystem, origin: string,
  arguments_: readonly StructuralObservationArgument[], length: number, limits: RecursionLimits = {},
  callbacks?: FunctionalCallbackResolver): RecursionResult<ProductivePrefix> {
  return run(limits, charge => {
    const { elementType } = check(system, limits, charge);
    requireThat(Number.isSafeInteger(length) && length >= 0, 'A stream prefix length must be a natural safe integer');
    requireThat(Object.hasOwn(system.streams, origin), 'Unknown initial stream declaration');
    const expected = system.streams[origin].parameterTypes;
    requireThat(Array.isArray(arguments_) && expected.length === arguments_.length &&
      expected.every((type, i) => arguments_[i] && argumentType(arguments_[i]) === type), 'Stream state parameter descriptors differ');
    const shared = new WeakMap<object, StructuralObservationArgument>(), values: NativeValue[] = [];
    let current = origin, args = arguments_.map((arg: StructuralObservationArgument) => {
      if (arg.tag === 'list-observation') {
        if (!shared.has(arg)) {
          const entries = new Map<number, RecursionResult<NativeValue>>();
          shared.set(arg, { ...arg, read: i => {
            if (!entries.has(i)) entries.set(i, arg.read(i));
            return entries.get(i)!;
          } });
        }
        return shared.get(arg)!;
      }
      if (arg.tag !== 'value-observation') return arg;
      if (!shared.has(arg)) shared.set(arg, delayed(arg.type, () => arg.read()));
      return shared.get(arg)!;
    });
    for (let i = 0; i < length; ++i) {
      charge();
      const member = current, previous = args;
      const evaluate = (expr: FunctionalExpression, type: string) => {
        charge();
        return evaluateFunctional(expression(system, member, expr, type), member, previous, limits, callbacks);
      };
      let step = system.streams[current].body;
      while (step.tag !== 'emit') {
        charge();
        if (step.tag === 'if') {
          const flag = checked(evaluate(step.condition, bool));
          requireThat(flag.tag === 'boolean', 'Expected a Boolean stream condition');
          step = flag.value ? step.yes : step.no;
        } else {
          const order = checked(evaluate(step.subject, ordering));
          requireThat(order.tag === 'ordering', 'Expected an Ordering stream subject');
          step = order.value === 'Less' ? step.less : order.value === 'Equal' ? step.equal : step.greater;
        }
      }
      values.push(checked(evaluate(step.head, elementType)));
      if (i + 1 === length) break;
      const next = system.streams[step.tail.origin];
      args = step.tail.arguments.map((arg, index) => {
        if (arg.tag === 'argument') return previous[arg.index];
        const type = next.parameterTypes[index];
        return delayed(type, () => evaluate(arg, type));
      });
      current = step.tail.origin;
    }
    return { kind: 'finite-prefix', origin, length, elementType, values };
  });
}
