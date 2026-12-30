/** D.8: exact checking procedures for explicitly matched recursion profiles.
 *
 * These procedures check mathematical models. They do not make a supplied model
 * authoritative for source: the source/certificate layer must establish complete
 * extent, descriptors, equation correspondence and independent premise authority.
 * In particular, an enumerated carrier denotes exactly this finite mathematical
 * object; a list of samples is not proof that an unrelated source domain is finite.
 */
import { nativeValueType, standardOrigin, type NativeValue } from './interfaces.ts';
import { validateDimensionalDatum } from './dimensions.ts';

export type Rational = Extract<NativeValue, { tag: 'rational' }>;
export type RecursionStatus = 'established' | 'refuted' | 'ambiguous' | 'unresolved' | 'invalid' | 'engine-failure';
export type RecursionResult<T> = {
  status: RecursionStatus;
  value?: T;
  reason?: string;
  category?: 'invalidity' | 'refutation' | 'unsupported' | 'resource-exhaustion' | 'noncompletion' | 'engine-failure';
  witness?: unknown;
};
export type RecursionLimits = { maxSteps?: number; maxIntegerBits?: number; maxSyntaxDepth?: number };

export type AffineForm = { constant: Rational; coefficients: Readonly<Record<string, Rational>> };
export type AffineSystem = { extent: readonly string[]; equations: Readonly<Record<string, AffineForm>> };
export type AffineSolution = {
  kind: 'affine'; extent: readonly string[]; solution: Readonly<Record<string, Rational>>;
  rank: number; reducedSystem: readonly (readonly Rational[])[];
};
export type AffineApproximationRequest = { initial: Readonly<Record<string, Rational>>; steps: number };
export type AffineApproximation = {
  kind: 'affine-approximation'; extent: readonly string[];
  metric: 'maximum-absolute-coordinate-distance'; arithmetic: 'exact-rational';
  steps: number; contraction: Rational; iterate: Readonly<Record<string, Rational>>;
  residual: Rational; errorBound: Rational; prioriErrorBound: Rational; roundingError: Rational;
  exactTarget: Readonly<Record<string, Rational>>;
};

export type FiniteInterpretation = { key: string; values: Readonly<Record<string, NativeValue>> };
export type FiniteRecursionModel = {
  extent: readonly string[]; carrier: readonly FiniteInterpretation[];
  table: readonly (readonly [string, string])[];
  order?: readonly (readonly [string, string])[];
};
export type FiniteRecursionSolution = {
  kind: 'finite'; family: 'unique' | 'least' | 'greatest'; selected: string;
  values: Readonly<Record<string, NativeValue>>; fixedPoints: readonly string[];
  iterations: number; carrierSize: number;
};

/** Only explicit finite constructors and recursive subterms belong to this rule.
 * Other operations need a separately checked total-body functional, not a name
 * claiming that they terminate. Source aliases may elaborate to these expressions.
 */
export type ListRecursionExpression =
  | { tag: 'literal'; value: NativeValue }
  | { tag: 'argument'; index: number }
  | { tag: 'empty' }
  | { tag: 'item'; head: ListRecursionExpression; tail: ListRecursionExpression }
  | { tag: 'head' }
  | { tag: 'tail' }
  | { tag: 'call'; origin: string; arguments: readonly ListRecursionExpression[] };
export type ListRecursionFunction = {
  parameterTypes: readonly string[]; listParameter: number; elementType: string; resultType: string;
  empty: ListRecursionExpression; nonempty: ListRecursionExpression;
};
export type ListRecursionSystem = { extent: readonly string[]; functions: Readonly<Record<string, ListRecursionFunction>> };
export type StructuralRecursionConclusion = {
  kind: 'well-founded-list'; extent: readonly string[]; relation: 'strict-finite-list-tail';
  taggedCalls: readonly { caller: string; callee: string; branch: 'nonempty' }[];
  completion: 'each-admitted-finite-argument';
};
/** An independently established finite spine does not claim its elements exist as
 * available complete observations. Unknown arguments retain their exact descriptor.
 */
export type StructuralObservationArgument = NativeValue
  | { tag: 'value-observation'; type: string; read: () => RecursionResult<NativeValue> }
  | { tag: 'list-spine'; length: number; elementType: string }
  | { tag: 'list-observation'; length: number; elementType: string; read: (index: number) => RecursionResult<NativeValue> }
  | { tag: 'unavailable'; type: string };

export type FlatPartialEquation =
  | { tag: 'bottom' }
  | { tag: 'value'; value: NativeValue }
  | { tag: 'projection'; origin: string };
export type FlatPartialSystem = {
  extent: readonly string[]; resultTypes: Readonly<Record<string, string>>;
  equations: Readonly<Record<string, FlatPartialEquation>>;
};
export type FlatPartialDenotation = { tag: 'bottom'; type: string } | { tag: 'returned'; value: NativeValue };
export type FlatPartialConclusion = {
  kind: 'partial'; extent: readonly string[]; denotations: Readonly<Record<string, FlatPartialDenotation>>;
  rule: 'continuous-flat-constants-and-projections'; iterations: number;
};

export type StreamArgument = { tag: 'literal'; value: NativeValue } | { tag: 'argument'; index: number };
export type StreamRecursionEquation = {
  parameterTypes: readonly string[]; elementType: string; head: StreamArgument;
  tail: { origin: string; arguments: readonly StreamArgument[] };
};
export type StreamRecursionSystem = { extent: readonly string[]; streams: Readonly<Record<string, StreamRecursionEquation>> };
export type ProductiveRecursionConclusion = {
  kind: 'productive'; extent: readonly string[]; induction: 'requested-finite-prefix-length';
  restrictions: 'prefix-truncation'; wholeObjectCompletion: false;
};
export type ProductivePrefix = {
  kind: 'finite-prefix'; origin: string; length: number; elementType: string;
  values: readonly NativeValue[];
};

const ordered = (xs: readonly string[]): string[] => [...xs].sort((a, b) => a < b ? -1 : a > b ? 1 : 0);
const record = (v: unknown): v is Record<string, unknown> => !!v && typeof v === 'object' && !Array.isArray(v);
const nonempty = (v: unknown): v is string => typeof v === 'string' && v.length > 0;
/** Exact typed representation equality does not invent a quotient or nominal key.
 * Unordered native container storage is canonicalised; list order is preserved.
 * A custom equality beyond this representation needs the source theorem boundary.
 */
function datumKey(value: NativeValue): string {
  const canonical = (input: unknown): unknown => {
    if (typeof input === 'bigint') return ['bigint', String(input)];
    if (Array.isArray(input)) return input.map(canonical);
    if (record(input)) return Object.fromEntries(ordered(Object.keys(input)).map(key => [key, canonical(input[key])]));
    return input;
  };
  if (value.tag === 'finite-set') return JSON.stringify(['finite-set', value.elementType, canonical(value.equality), ordered([...new Set(value.items.map(datumKey))])]);
  if (value.tag === 'finite-map') return JSON.stringify(['finite-map', value.keyType, value.valueType, canonical(value.equality), ordered(value.entries.map(e => JSON.stringify([datumKey(e.key), datumKey(e.value)])))]);
  return JSON.stringify(canonical(value));
}
const gcd = (a: bigint, b: bigint): bigint => {
  a = a < 0n ? -a : a; b = b < 0n ? -b : b;
  while (b) [a, b] = [b, a % b];
  return a;
};
/** Arithmetic convenience only: this constructor provides no source authority. */
export function recursionRational(numerator: bigint | number, denominator: bigint | number = 1n): Rational {
  if (typeof numerator === 'number' && !Number.isSafeInteger(numerator) || typeof denominator === 'number' && !Number.isSafeInteger(denominator)) throw new RangeError('Exact rational input must be a bigint or a safe integer');
  let n = BigInt(numerator), d = BigInt(denominator);
  if (d === 0n) throw new RangeError('A rational denominator cannot be zero');
  if (d < 0n) { n = -n; d = -d; }
  const g = gcd(n, d);
  return { tag: 'rational', numerator: n / g, denominator: d / g };
}
const ZERO = recursionRational(0n), ONE = recursionRational(1n);

class RecursionFault extends Error {
  readonly result: RecursionResult<never>;
  constructor(result: RecursionResult<never>) { super(result.reason ?? result.status); this.result = result; }
}
class Check {
  remaining: number; readonly integerBits: number; readonly syntaxDepth: number;
  constructor(limits: RecursionLimits = {}) {
    this.remaining = limits.maxSteps ?? 1000000;
    this.integerBits = limits.maxIntegerBits ?? 1000000;
    this.syntaxDepth = limits.maxSyntaxDepth ?? 512;
    if (![this.remaining, this.integerBits, this.syntaxDepth].every(n => Number.isSafeInteger(n) && n > 0)) this.fail('invalid', 'Recursion checking limits must be positive safe integers', 'invalidity');
  }
  step(n = 1): void {
    this.remaining -= n;
    if (this.remaining < 0) this.fail('unresolved', 'Recursion checking resource limit reached; no divergence conclusion follows', 'resource-exhaustion');
  }
  fail(status: Exclude<RecursionStatus, 'established'>, reason: string, category?: RecursionResult<never>['category'], witness?: unknown): never {
    throw new RecursionFault({ status, reason, ...(category ? { category } : {}), ...(witness === undefined ? {} : { witness }) });
  }
  require(condition: unknown, reason: string): asserts condition {
    if (!condition) this.fail('invalid', reason, 'invalidity');
  }
  bits(n: bigint): void {
    this.step();
    if ((n < 0n ? -n : n).toString(2).length > this.integerBits) this.fail('unresolved', 'Exact rational integer size exceeds the checking resource limit', 'resource-exhaustion');
  }
  rational(value: Rational): Rational {
    this.require(record(value) && value.tag === 'rational' && typeof value.numerator === 'bigint' && typeof value.denominator === 'bigint', 'Expected a canonical exact rational value');
    this.bits(value.numerator); this.bits(value.denominator);
    this.require(value.denominator > 0n && gcd(value.numerator, value.denominator) === 1n, 'Rational values require a positive denominator and reduced canonical contents');
    return value;
  }
  fraction(n: bigint, d: bigint): Rational { this.bits(n); this.bits(d); return recursionRational(n, d); }
  add(a: Rational, b: Rational): Rational { return this.fraction(a.numerator * b.denominator + b.numerator * a.denominator, a.denominator * b.denominator); }
  subtract(a: Rational, b: Rational): Rational { return this.fraction(a.numerator * b.denominator - b.numerator * a.denominator, a.denominator * b.denominator); }
  multiply(a: Rational, b: Rational): Rational { return this.fraction(a.numerator * b.numerator, a.denominator * b.denominator); }
  divide(a: Rational, b: Rational): Rational {
    this.require(b.numerator !== 0n, 'Exact checking attempted a division by zero');
    return this.fraction(a.numerator * b.denominator, a.denominator * b.numerator);
  }
  compare(a: Rational, b: Rational): number {
    this.step(); const first = a.numerator * b.denominator, second = b.numerator * a.denominator;
    this.bits(first); this.bits(second); return first < second ? -1 : first > second ? 1 : 0;
  }
  absolute(a: Rational): Rational { this.step(); return a.numerator < 0n ? { ...a, numerator: -a.numerator } : a; }
  maximum(values: readonly Rational[]): Rational { return values.reduce((a, b) => this.compare(a, b) >= 0 ? a : b, ZERO); }
  power(base: Rational, exponent: number): Rational {
    let out = ONE, current = base, n = exponent;
    while (n) { this.step(); if (n % 2) out = this.multiply(out, current); n = Math.floor(n / 2); if (n) current = this.multiply(current, current); }
    return out;
  }
  extent(extent: readonly string[], contents: unknown): string[] {
    this.require(Array.isArray(extent) && extent.every(nonempty) && new Set(extent).size === extent.length, 'A recursive extent must contain distinct nonempty declaration origins');
    this.require(record(contents) && Object.keys(contents).length === extent.length && extent.every(o => Object.hasOwn(contents, o)), 'The complete equation mapping must match every origin in the declared extent exactly once');
    this.step(extent.length); return ordered(extent);
  }
  datum(value: NativeValue, expected?: string): void {
    this.step();
    // Count the finite representation before the shared native validator runs.
    const pending: { value: unknown; depth: number }[] = [{ value, depth: 0 }], visited = new Set<object>();
    while (pending.length) {
      this.step(); const item = pending.pop()!;
      if (item.depth > this.syntaxDepth) this.fail('unresolved', 'Finite value depth exceeds the checking resource limit', 'resource-exhaustion');
      if (typeof item.value === 'bigint') { this.bits(item.value); continue; }
      if (!item.value || typeof item.value !== 'object') continue;
      // Shared children are legal; cycles are diagnosed by the native validator.
      if (visited.has(item.value)) continue;
      visited.add(item.value);
      for (const child of Object.values(item.value)) pending.push({ value: child, depth: item.depth + 1 });
    }
    const error = validateDimensionalDatum(value, expected);
    this.require(!error, error ?? 'Malformed typed finite value');
  }
  depth(depth: number): void {
    this.step();
    if (depth > this.syntaxDepth) this.fail('unresolved', 'Recursion profile syntax exceeds the checking resource limit', 'resource-exhaustion');
  }
}

function checking<T>(limits: RecursionLimits | undefined, body: (check: Check) => T): RecursionResult<T> {
  try { return { status: 'established', value: body(new Check(limits)) }; }
  catch (error) {
    if (error instanceof RecursionFault) return error.result;
    return { status: 'engine-failure', category: 'engine-failure', reason: error instanceof Error ? error.message : String(error) };
  }
}

/** A private tail view retains one original reader and an integer offset. Neither
 * source recursion nor a chain of host closures is invoked to retrieve an item.
 */
type ListObservationView = {
  tag: 'recursion-list-view'; length: number; offset: number; elementType: string;
  read?: (index: number) => RecursionResult<NativeValue>;
};
type ObservedValue = NativeValue | ListObservationView | Extract<StructuralObservationArgument, { tag: 'unavailable' }>;
function observedArgument(value: StructuralObservationArgument, expected: string, check: Check): ObservedValue {
  check.require(record(value), 'Malformed typed argument observation');
  if (value.tag === 'value-observation') {
    check.require(value.type === expected && typeof value.read === 'function', 'A deferred observation must retain its exact descriptor');
    const got = value.read();
    if (got.status !== 'established') check.fail(got.status, got.reason ?? 'Deferred value is unavailable', got.category, got.witness);
    if (!got.value) check.fail('engine-failure', 'Deferred observer did not supply its established result', 'engine-failure');
    check.datum(got.value, expected);
    return observedArgument(got.value, expected, check);
  }
  if (value.tag === 'list-spine' || value.tag === 'list-observation') {
    check.require(Number.isSafeInteger(value.length) && value.length >= 0 && nonempty(value.elementType), 'A finite-list observation requires its exact nonnegative length and element descriptor');
    check.require(`@${standardOrigin('Collections', 'List')}<${value.elementType}>` === expected, 'The supplied finite-list observation has a different argument descriptor');
    if (value.tag === 'list-observation') check.require(typeof value.read === 'function', 'The finite-list observation has no element observation procedure');
    return { tag: 'recursion-list-view', length: value.length, offset: 0, elementType: value.elementType, ...(value.tag === 'list-observation' ? { read: value.read } : {}) };
  }
  if (value.tag === 'unavailable') { check.require(nonempty(value.type) && value.type === expected, 'An unavailable argument has a different exact descriptor'); return value; }
  check.datum(value, expected);
  if (value.tag !== 'list') return value;
  // Copy the complete sequence storage, preserving its individual value identities.
  const items = [...value.items];
  return { tag: 'recursion-list-view', length: items.length, offset: 0, elementType: value.elementType, read: index => ({ status: 'established', value: items[index] }) };
}
function readObservedElement(list: ListObservationView, index: number, check: Check): NativeValue {
  check.step(); check.require(Number.isSafeInteger(index) && index >= 0 && index < list.length, 'A protected finite-list observation uses an invalid index');
  if (!list.read) check.fail('unresolved', 'The requested head value is unavailable although the finite-list spine is known', 'noncompletion');
  const result = list.read(list.offset + index);
  if (!record(result) || !['established', 'refuted', 'ambiguous', 'unresolved', 'invalid', 'engine-failure'].includes(result.status)) check.fail('engine-failure', 'A finite-list observer returned a malformed judgement', 'engine-failure');
  if (result.status !== 'established') check.fail(result.status, result.reason ?? 'The required finite-list element observation is unavailable', result.category, result.witness);
  if (!result.value) check.fail('engine-failure', 'A finite-list observer claimed a result without supplying its element', 'engine-failure');
  const error = validateDimensionalDatum(result.value, list.elementType);
  if (error) check.fail('engine-failure', `A finite-list observer changed its admitted element descriptor: ${error}`, 'engine-failure');
  check.datum(result.value, list.elementType); return result.value;
}
function completeObservedValue(value: ObservedValue, check: Check): NativeValue {
  if (value.tag === 'unavailable') check.fail('unresolved', 'The selected result requires an unavailable argument observation', 'noncompletion');
  if (value.tag !== 'recursion-list-view') return value;
  const items: NativeValue[] = [];
  for (let i = 0; i < value.length; i++) items.push(readObservedElement(value, i, check));
  return { tag: 'list', elementType: value.elementType, items };
}

function affineRows(system: AffineSystem, check: Check): { extent: string[]; forms: AffineForm[]; coefficients: Rational[][] } {
  check.require(record(system), 'An affine interpretation requires its complete equation system');
  const extent = check.extent(system.extent, system.equations), allowed = new Set(extent);
  const forms = extent.map(origin => {
    const form = system.equations[origin];
    check.require(record(form) && record(form.coefficients), 'Malformed affine source equation');
    check.rational(form.constant);
    for (const [target, value] of Object.entries(form.coefficients)) {
      check.require(allowed.has(target), 'An affine coefficient refers outside the matched recursive extent'); check.rational(value);
    }
    return form;
  });
  return { extent, forms, coefficients: forms.map(form => extent.map(origin => Object.hasOwn(form.coefficients, origin) ? form.coefficients[origin] : ZERO)) };
}

function solveRows(extent: string[], forms: AffineForm[], coefficients: Rational[][], check: Check): AffineSolution {
  const matrix = coefficients.map((row, i) => [...row.map((a, j) => check.subtract(i === j ? ONE : ZERO, a)), forms[i].constant]);
  const pivots: number[] = []; let row = 0;
  for (let column = 0; column < extent.length && row < matrix.length; column++) {
    check.step(); let pivot = row;
    while (pivot < matrix.length && matrix[pivot][column].numerator === 0n) { check.step(); pivot++; }
    if (pivot === matrix.length) continue;
    [matrix[row], matrix[pivot]] = [matrix[pivot], matrix[row]];
    const scale = matrix[row][column]; matrix[row] = matrix[row].map(v => check.divide(v, scale));
    for (let other = 0; other < matrix.length; other++) {
      check.step(); if (other === row || matrix[other][column].numerator === 0n) continue;
      const factor = matrix[other][column];
      matrix[other] = matrix[other].map((v, j) => check.subtract(v, check.multiply(factor, matrix[row][j])));
    }
    pivots.push(column); row++;
  }
  const inconsistent = matrix.find(r => r.slice(0, extent.length).every(v => v.numerator === 0n) && r[extent.length].numerator !== 0n);
  if (inconsistent) check.fail('refuted', 'The exact simultaneous affine equations have no solution', 'refutation', { kind: 'inconsistent-equations', reducedSystem: matrix, row: inconsistent });
  if (pivots.length < extent.length) check.fail('ambiguous', 'The exact simultaneous affine equations have several distinct solutions', 'refutation', { kind: 'multiple-affine-solutions', rank: pivots.length, freeOrigins: extent.filter((_, i) => !pivots.includes(i)), reducedSystem: matrix });
  const values = Array.from({ length: extent.length }, () => ZERO);
  pivots.forEach((column, i) => { values[column] = matrix[i][extent.length]; });
  // A separate substitution checks the claimed solution against every original equation.
  for (let i = 0; i < extent.length; i++) {
    const actual = coefficients[i].reduce((sum, a, j) => check.add(sum, check.multiply(a, values[j])), forms[i].constant);
    if (check.compare(actual, values[i]) !== 0) check.fail('engine-failure', 'Exact row reduction returned a value which does not satisfy the original source equations', 'engine-failure');
  }
  return { kind: 'affine', extent, solution: Object.fromEntries(extent.map((origin, i) => [origin, values[i]])), rank: pivots.length, reducedSystem: matrix };
}

/** Exact row reduction establishes existence/uniqueness, never convergence. */
export function solveAffineRecursion(system: AffineSystem, limits?: RecursionLimits): RecursionResult<AffineSolution> {
  return checking(limits, (check: Check) => { const rows = affineRows(system, check); return solveRows(rows.extent, rows.forms, rows.coefficients, check); });
}

/** Exact error bounds relative to an independently solved affine fixed point.
 * The residual inequality uses the maximum row-sum norm. No claim that Q is a
 * complete metric space is made: the exact existence witness is already checked.
 */
export function certifyAffineApproximation(system: AffineSystem, request: AffineApproximationRequest, limits?: RecursionLimits): RecursionResult<AffineApproximation> {
  return checking(limits, (check: Check) => {
    check.require(record(request) && Number.isSafeInteger(request.steps) && request.steps >= 0, 'An approximation requires a nonnegative safe integer step count');
    const { extent, forms, coefficients } = affineRows(system, check);
    check.extent(extent, request.initial); extent.forEach(o => check.rational(request.initial[o]));
    const contraction = check.maximum(coefficients.map(row => row.reduce((sum, a) => check.add(sum, check.absolute(a)), ZERO)));
    if (check.compare(contraction, ONE) >= 0) check.fail('unresolved', 'This exact maximum-norm contraction rule does not establish convergence; unique solvability alone is insufficient', 'unsupported', { kind: 'contraction-not-established', rowSumBound: contraction });
    const solved = solveRows(extent, forms, coefficients, check);
    const action = (vector: readonly Rational[]) => coefficients.map((row, i) => row.reduce((sum, a, j) => check.add(sum, check.multiply(a, vector[j])), forms[i].constant));
    const initial = extent.map(o => request.initial[o]), first = action(initial);
    let vector = initial;
    for (let step = 0; step < request.steps; step++) { check.step(); vector = action(vector); }
    const residual = check.maximum(action(vector).map((x, i) => check.absolute(check.subtract(x, vector[i]))));
    const gap = check.subtract(ONE, contraction), errorBound = check.divide(residual, gap);
    const initialDistance = check.maximum(first.map((x, i) => check.absolute(check.subtract(x, initial[i]))));
    const prioriErrorBound = check.multiply(check.divide(check.power(contraction, request.steps), gap), initialDistance);
    const actualError = check.maximum(vector.map((x, i) => check.absolute(check.subtract(x, solved.solution[extent[i]]))));
    if (check.compare(actualError, errorBound) > 0 || check.compare(actualError, prioriErrorBound) > 0) check.fail('engine-failure', 'A computed affine error bound contradicts the exact target solution', 'engine-failure');
    return { kind: 'affine-approximation', extent, metric: 'maximum-absolute-coordinate-distance', arithmetic: 'exact-rational', steps: request.steps, contraction,
      iterate: Object.fromEntries(extent.map((o, i) => [o, vector[i]])), residual, errorBound, prioriErrorBound, roundingError: ZERO, exactTarget: solved.solution };
  });
}

function finiteModel(model: FiniteRecursionModel, check: Check): { extent: string[]; points: Map<string, FiniteInterpretation>; table: Map<string, string> } {
  check.require(record(model) && Array.isArray(model.carrier) && Array.isArray(model.table), 'A finite recursion model requires a carrier and complete table');
  check.require(Array.isArray(model.extent) && model.extent.every(nonempty) && new Set(model.extent).size === model.extent.length, 'The finite interpretation extent contains malformed or duplicate declaration origins');
  const extent = ordered(model.extent), points = new Map<string, FiniteInterpretation>(), table = new Map<string, string>(), types = new Map<string, string>(), contents = new Set<string>();
  for (const point of model.carrier as readonly FiniteInterpretation[]) {
    check.step(); check.require(record(point) && nonempty(point.key) && !points.has(point.key), 'Finite carrier keys must be distinct complete interpretation identities');
    check.extent(extent, point.values);
    for (const origin of extent) {
      check.datum(point.values[origin], types.get(origin)); types.set(origin, nativeValueType(point.values[origin]));
    }
    const content = JSON.stringify(extent.map(origin => [origin, datumKey(point.values[origin])]));
    check.require(!contents.has(content), 'Distinct storage keys repeat the same complete typed interpretation; keys cannot invent nominal distinctions');
    contents.add(content);
    points.set(point.key, point);
  }
  for (const pair of model.table) {
    check.step(); check.require(Array.isArray(pair) && pair.length === 2 && pair.every(nonempty), 'Malformed finite endomap entry');
    const [from, to] = pair;
    check.require(points.has(from) && points.has(to), 'The finite endomap has an argument or result outside the complete carrier');
    check.require(!table.has(from), 'The finite endomap repeats an argument; a relation is not silently made single-valued'); table.set(from, to);
  }
  check.require(table.size === points.size, 'The finite endomap table omits a carrier element');
  return { extent, points, table };
}

/** Full finite checking, including the finite completeness theorem from pair joins/meets. */
export function verifyFiniteRecursion(model: FiniteRecursionModel, family: 'unique' | 'least' | 'greatest', limits?: RecursionLimits): RecursionResult<FiniteRecursionSolution> {
  return checking(limits, (check: Check) => {
    check.require(['unique', 'least', 'greatest'].includes(family), 'Unknown finite recursion selector');
    const { points, table } = finiteModel(model, check), keys = ordered([...points.keys()]);
    if (!keys.length) check.fail('refuted', family === 'unique' ? 'The complete finite domain contains no satisfying interpretation' : 'An empty carrier is not a complete lattice', 'refutation', { kind: 'empty-carrier' });
    const fixedPoints = keys.filter(k => { check.step(); return table.get(k) === k; });
    if (family === 'unique') {
      if (!fixedPoints.length) check.fail('refuted', 'Complete finite enumeration refutes fixed-point existence', 'refutation', { kind: 'no-fixed-point', table: model.table });
      if (fixedPoints.length !== 1) check.fail('ambiguous', 'Complete finite enumeration establishes several distinct fixed points', 'refutation', { kind: 'several-fixed-points', fixedPoints });
      return { kind: 'finite', family, selected: fixedPoints[0], values: points.get(fixedPoints[0])!.values, fixedPoints, iterations: 0, carrierSize: keys.length };
    }
    if (!model.order) check.fail('unresolved', 'The selected extremal interpretation lacks its complete lattice order', 'unsupported');
    check.require(Array.isArray(model.order), 'Malformed finite order representation');
    const relation = new Set<string>(), pairKey = (a: string, b: string) => JSON.stringify([a, b]);
    for (const pair of model.order) {
      check.step(); check.require(Array.isArray(pair) && pair.length === 2 && pair.every(k => nonempty(k) && points.has(k)), 'The supplied order has an endpoint outside the matched carrier');
      relation.add(pairKey(pair[0], pair[1]));
    }
    const leq = (a: string, b: string) => { check.step(); return relation.has(pairKey(a, b)); };
    for (const a of keys) {
      if (!leq(a, a)) check.fail('refuted', 'The declared lattice order is not reflexive', 'refutation', { a });
      for (const b of keys) {
        if (a !== b && leq(a, b) && leq(b, a)) check.fail('refuted', 'The declared lattice order is not antisymmetric', 'refutation', { a, b });
        for (const c of keys) if (leq(a, b) && leq(b, c) && !leq(a, c)) check.fail('refuted', 'The declared lattice order is not transitive', 'refutation', { a, b, c });
      }
    }
    const lowerBounds = (a: string, b: string) => keys.filter(x => leq(x, a) && leq(x, b));
    const upperBounds = (a: string, b: string) => keys.filter(x => leq(a, x) && leq(b, x));
    for (const a of keys) for (const b of keys) {
      const lower = lowerBounds(a, b), upper = upperBounds(a, b);
      const meets = lower.filter(x => lower.every(y => leq(y, x))), joins = upper.filter(x => upper.every(y => leq(x, y)));
      if (meets.length !== 1 || joins.length !== 1) check.fail('refuted', 'The declared finite ordered carrier is not a lattice', 'refutation', { a, b, meets, joins });
    }
    const bottoms = keys.filter(x => keys.every(y => leq(x, y))), tops = keys.filter(x => keys.every(y => leq(y, x)));
    if (bottoms.length !== 1 || tops.length !== 1) check.fail('refuted', 'The finite carrier has no unique empty-join or empty-meet bound', 'refutation', { bottoms, tops });
    for (const a of keys) for (const b of keys) if (leq(a, b) && !leq(table.get(a)!, table.get(b)!)) check.fail('refuted', 'The complete source endomap is not monotone under the declared order', 'refutation', { a, b, firstImage: table.get(a), secondImage: table.get(b) });
    const extremal = fixedPoints.filter(x => fixedPoints.every(y => family === 'least' ? leq(x, y) : leq(y, x)));
    if (extremal.length !== 1) check.fail('engine-failure', 'Verified finite complete-lattice premises did not yield the required extremal fixed point', 'engine-failure');
    let current = family === 'least' ? bottoms[0] : tops[0], iterations = 0;
    while (table.get(current) !== current) {
      check.step(); const next = table.get(current)!;
      if (!(family === 'least' ? leq(current, next) : leq(next, current)) || ++iterations > keys.length - 1) check.fail('engine-failure', 'Finite extremal iteration violated its checked monotone bound', 'engine-failure');
      current = next;
    }
    if (current !== extremal[0]) check.fail('engine-failure', 'Independent finite fixed-point enumeration and extremal iteration disagree', 'engine-failure');
    return { kind: 'finite', family, selected: current, values: points.get(current)!.values, fixedPoints, iterations, carrierSize: keys.length };
  });
}

function listFunctions(system: ListRecursionSystem, check: Check): { extent: string[]; calls: { caller: string; callee: string; branch: 'nonempty' }[] } {
  check.require(record(system), 'A structural recursion interpretation requires its full function system');
  const extent = check.extent(system.extent, system.functions), calls: { caller: string; callee: string; branch: 'nonempty' }[] = [];
  for (const origin of extent) {
    const fn = system.functions[origin];
    check.require(record(fn) && Array.isArray(fn.parameterTypes) && fn.parameterTypes.every(nonempty) && Number.isSafeInteger(fn.listParameter) && fn.listParameter >= 0 && fn.listParameter < fn.parameterTypes.length && nonempty(fn.elementType) && nonempty(fn.resultType), 'Malformed typed structural function descriptor');
    const expected = `@${standardOrigin('Collections', 'List')}<${fn.elementType}>`;
    if (fn.parameterTypes[fn.listParameter] !== expected) check.fail('unresolved', 'The structural list rule requires a matched native finite-list observation interface for this argument descriptor', 'unsupported');
  }
  const typeOf = (expr: ListRecursionExpression, origin: string, branch: 'empty' | 'nonempty', depth = 0, active = new Set<object>()): string => {
    check.depth(depth); check.require(record(expr) && !active.has(expr), 'Malformed or cyclic structural expression representation');
    const fn = system.functions[origin], next = new Set(active).add(expr);
    switch (expr.tag) {
      case 'literal': check.datum(expr.value); return nativeValueType(expr.value);
      case 'argument': check.require(Number.isSafeInteger(expr.index) && expr.index >= 0 && expr.index < fn.parameterTypes.length, 'Structural argument index escapes its binder extent'); return fn.parameterTypes[expr.index];
      case 'empty': return fn.parameterTypes[fn.listParameter];
      case 'item':
        check.require(typeOf(expr.head, origin, branch, depth + 1, next) === fn.elementType &&
          typeOf(expr.tail, origin, branch, depth + 1, next) === fn.parameterTypes[fn.listParameter], 'Item requires the exact element and list descriptors');
        return fn.parameterTypes[fn.listParameter];
      case 'head': case 'tail':
        if (branch !== 'nonempty') check.fail('refuted', 'The empty constructor branch cannot supply a head or strict tail', 'refutation');
        return expr.tag === 'head' ? fn.elementType : fn.parameterTypes[fn.listParameter];
      case 'call': {
        check.require(nonempty(expr.origin) && Array.isArray(expr.arguments), 'Malformed recursive dependency');
        const callee = Object.hasOwn(system.functions, expr.origin) ? system.functions[expr.origin] : undefined;
        if (!callee) check.fail('unresolved', 'A demanded callback or callee lies outside the complete checked structural extent; its completion needs another rule', 'unsupported');
        check.require(expr.arguments.length === callee.parameterTypes.length, 'Recursive call argument count differs from its declared signature');
        for (let i = 0; i < expr.arguments.length; i++) check.require(typeOf(expr.arguments[i], origin, branch, depth + 1, next) === callee.parameterTypes[i], 'A recursive argument does not preserve the exact callee descriptor');
        if (branch !== 'nonempty' || expr.arguments[callee.listParameter]?.tag !== 'tail') check.fail('refuted', 'A demanded recursive dependency is not a strict subterm of the current tagged list argument', 'refutation', { caller: origin, callee: expr.origin });
        calls.push({ caller: origin, callee: expr.origin, branch: 'nonempty' }); return callee.resultType;
      }
      default: check.fail('unresolved', 'The structural body contains an operation outside the checked finite-list total functional', 'unsupported');
    }
  };
  for (const origin of extent) {
    const fn = system.functions[origin];
    check.require(typeOf(fn.empty, origin, 'empty') === fn.resultType, 'The empty constructor branch changes the declared result descriptor');
    check.require(typeOf(fn.nonempty, origin, 'nonempty') === fn.resultType, 'The nonempty constructor branch changes the declared result descriptor');
  }
  return { extent, calls };
}

export function verifyStructuralRecursion(system: ListRecursionSystem, limits?: RecursionLimits): RecursionResult<StructuralRecursionConclusion> {
  return checking(limits, (check: Check) => {
    const { extent, calls } = listFunctions(system, check);
    return { kind: 'well-founded-list', extent, relation: 'strict-finite-list-tail', taggedCalls: calls, completion: 'each-admitted-finite-argument' };
  });
}

/** A stack machine realises a finite observation without imposing source order.
 * Its private work stack is an implementation strategy, not programme chronology.
 */
export function observeStructuralRecursion(system: ListRecursionSystem, origin: string, arguments_: readonly NativeValue[], limits?: RecursionLimits): RecursionResult<NativeValue> {
  return observeStructuralObservations(system, origin, arguments_, limits);
}

/** The same theorem can realise a result using only the observations it demands.
 * A known spine supplies structural descent and empty/nonempty discrimination;
 * it never fabricates the missing list elements or an unrelated argument value.
 */
export function observeStructuralObservations(system: ListRecursionSystem, origin: string, arguments_: readonly StructuralObservationArgument[], limits?: RecursionLimits): RecursionResult<NativeValue> {
  return observeStructuralResult(system,origin,arguments_,false,limits) as RecursionResult<NativeValue>;
}

type ListReader = Extract<StructuralObservationArgument, {tag:'list-observation'}>;
/** Only a strict tail can carry the next descent. Carry all other expressions
 * in their lexical frame. Following aliases and descending do not consume the
 * host stack. A nominal result exposes its spine and preserves each lazy head. */
export function observeStructuralResult(system:ListRecursionSystem, origin:string, arguments_:readonly StructuralObservationArgument[], nominal:boolean, limits?:RecursionLimits):RecursionResult<NativeValue | ListReader> {
  return checking(limits, (check:Check) => {
    listFunctions(system, check);
    const selected = Object.hasOwn(system.functions,origin) ? system.functions[origin] : undefined;
    check.require(!!selected && Array.isArray(arguments_), 'The requested structural function or arguments are absent');
    check.require(arguments_.length === selected.parameterTypes.length, 'The requested structural invocation has the wrong arity');
    type Frame = {args:Cell[]; list:ListObservationView};
    type Cell = {value?:ObservedValue; read?:()=>ObservedValue; expr?:ListRecursionExpression; frame?:Frame};
    const args:Cell[]=arguments_.map((arg:StructuralObservationArgument,i:number)=>{
      const type=selected.parameterTypes[i];
      if(arg.tag==='value-observation'){
        check.require(type===arg.type && typeof arg.read==='function','Deferred argument differs from its source descriptor');
        return {read:()=>observedArgument(arg,type,check)};
      }
      return {value:observedArgument(arg,type,check)};
    });
    const invoke=(name:string, supplied:Cell[]):Cell=>{
      check.step();
      const fn=system.functions[name], cell=supplied[fn.listParameter];
      const list=cell.value??cell.read?.();
      if(list?.tag==='unavailable')check.fail('unresolved','The structural invocation needs the finite-list spine observation','noncompletion');
      check.require(list?.tag==='recursion-list-view','The admitted finite-list representation was not supplied at observation');
      cell.value=list;
      return {expr:list.length?fn.nonempty:fn.empty,frame:{args:supplied,list}};
    };
    const evaluate=(start:Cell):ObservedValue=>{
      let cell=start,element='',base:ObservedValue|undefined;
      const heads:Cell[]=[];
      while(!base){
        check.step();
        if(cell.value||cell.read){base=cell.value??cell.read!();cell.value=base;break;}
        const expr=cell.expr!, frame=cell.frame!,list=frame.list;
        const bind=(x:ListRecursionExpression):Cell=>x.tag==='argument'?frame.args[x.index]:{expr:x,frame};
        switch(expr.tag){
          case 'literal': base=observedArgument(expr.value,nativeValueType(expr.value),check);break;
          case 'argument': cell=frame.args[expr.index];break;
          case 'head': base=observedArgument(readObservedElement(list,0,check),list.elementType,check);break;
          case 'tail': base={...list,length:list.length-1,offset:list.offset+1};break;
          case 'empty': base={tag:'recursion-list-view',length:0,offset:0,elementType:list.elementType};break;
          case 'item': heads.push(bind(expr.head)); element=list.elementType;cell=bind(expr.tail);break;
          case 'call': {
            const fn=system.functions[expr.origin],next=expr.arguments.map(bind);
            next[fn.listParameter]={value:{...list,length:list.length-1,offset:list.offset+1}};
            cell=invoke(expr.origin,next);break;
          }
        }
      }
      if(heads.length){
        if(base.tag==='unavailable')check.fail('unresolved','The selected list tail is not available','noncompletion');
        check.require(base.tag==='recursion-list-view' && base.elementType===element,'Item tail lost its exact element descriptor');
        const tail=base;
        base={tag:'recursion-list-view',length:heads.length+tail.length,offset:0,elementType:element,read:index=>({
          status:'established',value:index<heads.length?completeObservedValue(evaluate(heads[index]),check):readObservedElement(tail,index-heads.length,check)})};
      }
      start.value=base;return base;
    };
    const result=evaluate(invoke(origin,args));
    if(nominal && result.tag==='recursion-list-view'){
      const view=result;
      return {tag:'list-observation' as const,length:view.length,elementType:view.elementType,
        read:(i:number)=>checking(limits,()=>readObservedElement(view,i,check))};
    }
    const value=completeObservedValue(result,check);check.datum(value,selected.resultType);return value;
  });
}

/** On the product of flat pointed domains, constants, bottom and projections are
 * continuous. Parallel propagation from bottom computes this fragment's least
 * denotation without assuming that any other component has already completed.
 */
export function verifyPartialRecursion(system: FlatPartialSystem, limits?: RecursionLimits): RecursionResult<FlatPartialConclusion> {
  return checking(limits, (check: Check) => {
    check.require(record(system), 'A partial interpretation requires its complete equation system');
    const extent = check.extent(system.extent, system.equations); check.extent(extent, system.resultTypes);
    for (const origin of extent) {
      check.require(nonempty(system.resultTypes[origin]), 'A flat partial component has no declared result descriptor');
      const equation = system.equations[origin]; check.require(record(equation), 'Malformed flat partial equation');
      switch (equation.tag) {
        case 'bottom': break;
        case 'value': check.datum(equation.value, system.resultTypes[origin]); break;
        case 'projection':
          check.require(nonempty(equation.origin) && Object.hasOwn(system.equations, equation.origin), 'A flat projection leaves its exact joint extent');
          check.require(system.resultTypes[equation.origin] === system.resultTypes[origin], 'A flat projection changes its exact result carrier'); break;
        default: check.fail('unresolved', 'The partial source functional requires a continuity rule outside constants and same-instance projections', 'unsupported');
      }
    }
    let current: Record<string, string | null> = Object.fromEntries(extent.map(o => [o, null]));
    for (let iteration = 0; iteration <= extent.length; iteration++) {
      check.step(); const next: Record<string, string | null> = Object.create(null);
      for (const origin of extent) {
        check.step(); const eq = system.equations[origin]; next[origin] = eq.tag === 'value' ? origin : eq.tag === 'bottom' ? null : current[eq.origin];
      }
      if (extent.every(o => next[o] === current[o])) {
        const denotations = Object.fromEntries(extent.map(origin => {
          const result = next[origin], eq = result === null ? undefined : system.equations[result];
          const denotation: FlatPartialDenotation = !eq ? { tag: 'bottom', type: system.resultTypes[origin] } : eq.tag === 'value' ? { tag: 'returned', value: eq.value } : check.fail('engine-failure', 'A flat projection points to a nonconstant result', 'engine-failure');
          return [origin, denotation];
        }));
        return { kind: 'partial', extent, denotations, rule: 'continuous-flat-constants-and-projections', iterations: iteration };
      }
      current = next;
    }
    return check.fail('engine-failure', 'Finite flat projection propagation exceeded its proven stabilisation bound', 'engine-failure');
  });
}

/** Bottom is a proved partial denotation, not a result of the native value type. */
export function observePartialRecursion(system: FlatPartialSystem, origin: string, limits?: RecursionLimits): RecursionResult<NativeValue> {
  const result = verifyPartialRecursion(system, limits);
  if (result.status !== 'established' || !result.value) return { status: result.status, reason: result.reason, category: result.category, witness: result.witness };
  if (!Object.hasOwn(result.value.denotations, origin)) return { status: 'invalid', category: 'invalidity', reason: 'Requested partial component lies outside the matched extent' };
  const denotation = result.value.denotations[origin];
  return denotation.tag === 'returned' ? { status: 'established', value: denotation.value } : { status: 'unresolved', category: 'noncompletion', reason: 'The selected least partial denotation is bottom; it supplies no returned value', witness: denotation };
}

function streamSystem(system: StreamRecursionSystem, check: Check): string[] {
  check.require(record(system), 'A productive interpretation requires its complete stream system');
  const extent = check.extent(system.extent, system.streams);
  for (const origin of extent) {
    const stream = system.streams[origin];
    check.require(record(stream) && Array.isArray(stream.parameterTypes) && stream.parameterTypes.every(nonempty) && nonempty(stream.elementType), 'Malformed productive argument or element descriptor');
  }
  const typeOf = (arg: StreamArgument, origin: string): string => {
    check.step(); check.require(record(arg), 'Malformed finite stream observation expression');
    if (arg.tag === 'literal') { check.datum(arg.value); return nativeValueType(arg.value); }
    if (arg.tag === 'argument') {
      check.require(Number.isSafeInteger(arg.index) && arg.index >= 0 && arg.index < system.streams[origin].parameterTypes.length, 'Stream observation parameter escapes its binder extent');
      return system.streams[origin].parameterTypes[arg.index];
    }
    check.fail('unresolved', 'A required head or tail argument has no progress and totality proof in the guarded prefix rule', 'unsupported');
  };
  for (const origin of extent) {
    const stream = system.streams[origin];
    check.require(typeOf(stream.head, origin) === stream.elementType, 'The productive head changes the promised observation descriptor');
    check.require(record(stream.tail) && nonempty(stream.tail.origin) && Array.isArray(stream.tail.arguments), 'Malformed guarded tail equation');
    const tail = Object.hasOwn(system.streams, stream.tail.origin) ? system.streams[stream.tail.origin] : undefined;
    if (!tail) check.fail('unresolved', 'The guarded tail exits the complete matched stream extent', 'unsupported');
    check.require(tail.elementType === stream.elementType && tail.parameterTypes.length === stream.tail.arguments.length, 'The guarded tail changes its stream element type or argument arity');
    for (let i = 0; i < stream.tail.arguments.length; i++) check.require(typeOf(stream.tail.arguments[i], origin) === tail.parameterTypes[i], 'A guarded tail argument changes its exact parameter descriptor');
  }
  return extent;
}

export function verifyProductiveRecursion(system: StreamRecursionSystem, limits?: RecursionLimits): RecursionResult<ProductiveRecursionConclusion> {
  return checking(limits, (check: Check) => ({ kind: 'productive', extent: streamSystem(system, check), induction: 'requested-finite-prefix-length', restrictions: 'prefix-truncation', wholeObjectCompletion: false }));
}

/** Produces only the requested finite prefix of supplied head denotations.
 * Further observations of an opaque head keep their independent source contract.
 */
export function observeProductivePrefix(system: StreamRecursionSystem, origin: string, arguments_: readonly NativeValue[], length: number, limits?: RecursionLimits): RecursionResult<ProductivePrefix> {
  return observeProductiveObservations(system, origin, arguments_, length, limits);
}

/** Prefix demand is exact: zero needs no head, and a parameter is observed only
 * when it becomes a head in the requested prefix. An unavailable future head
 * does not invalidate an earlier, completely established finite observation.
 */
export function observeProductiveObservations(system: StreamRecursionSystem, origin: string, arguments_: readonly StructuralObservationArgument[], length: number, limits?: RecursionLimits): RecursionResult<ProductivePrefix> {
  return checking(limits, (check: Check) => {
    streamSystem(system, check);
    check.require(nonempty(origin) && Object.hasOwn(system.streams, origin), 'Requested stream lies outside the exact matched extent');
    check.require(Number.isSafeInteger(length) && length >= 0, 'A finite prefix request must have nonnegative safe integer length');
    const selected = system.streams[origin];
    check.require(Array.isArray(arguments_) && arguments_.length === selected.parameterTypes.length, 'The productive invocation has the wrong argument extent');
    type Cell = () => ObservedValue;
    const supplied = arguments_.map((value:StructuralObservationArgument,i:number):Cell=>{
      const expected=selected.parameterTypes[i];
      if(value.tag==='value-observation'){
        check.require(value.type===expected && typeof value.read==='function','A deferred stream argument must have the exact descriptor');
        let memo:ObservedValue|undefined;
        return ()=>memo??=observedArgument(value,expected,check);
      }
      const complete=observedArgument(value,expected,check);
      return ()=>complete;
    });
    let current = origin, args: readonly Cell[] = supplied; const values: NativeValue[] = [];
    const read = (arg: StreamArgument): Cell => arg.tag === 'literal' ? ()=>observedArgument(arg.value, nativeValueType(arg.value), check) : args[arg.index];
    for (let i = 0; i < length; i++) {
      check.step(); const stream = system.streams[current], head = read(stream.head)();
      if (head.tag === 'unavailable') check.fail('unresolved', `Requested finite prefix needs unavailable head observation ${i}`, 'noncompletion', { origin: current, index: i, type: head.type });
      values.push(completeObservedValue(head, check));
      const nextArguments = stream.tail.arguments.map(read); current = stream.tail.origin; args = nextArguments;
    }
    return { kind: 'finite-prefix', origin, length, elementType: selected.elementType, values };
  });
}

export { Check, checking, datumKey, affineRows, solveRows };
