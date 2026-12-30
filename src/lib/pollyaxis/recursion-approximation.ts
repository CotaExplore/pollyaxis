/** D.8.8. The fixed point is verified exactly. A requested observation may instead
 * report a rational candidate with a separately checked arithmetic error bound. */
import { type AffineSystem, type Rational, type RecursionLimits, type RecursionResult,
  type Check, checking, affineRows, solveRows, recursionRational } from './recursion.ts';

export type RecursionArithmetic = {kind: 'exact-rational'} | {
  kind: 'fixed-binary-grid'; fractionBits: number;
  rounding: 'nearest-even' | 'toward-zero' | 'down' | 'up';
  stage: 'after-complete-coordinate'; exceptionalValues: 'none';
};
type Vector = Readonly<Record<string, Rational>>;
export type CertifiedApproximationRequest = {
  kind: 'approximation'; metric: 'maximum-absolute-coordinate-distance';
  initial: Vector; tolerance: Rational; maxIterations: number; arithmetic: RecursionArithmetic;
};
export type CertifiedApproximation = CertifiedApproximationRequest & {
  target: Vector; candidate: Vector; iterations: number; contraction: Rational;
  computedResidual: Rational; evaluationError: Rational; outputEncodingError: Rational;
  errorBound: Rational;
};
const zero = recursionRational(0), one = recursionRational(1);
const exact = (v: unknown, keys: string[]) => v !== null && typeof v === 'object' &&
  !Array.isArray(v) && Object.keys(v).length === keys.length && keys.every(k => Object.hasOwn(v, k));

function roundingMap(a: RecursionArithmetic, check: Check): (x: Rational) => Rational {
  check.require(a && typeof a === 'object', 'Approximation requires explicit arithmetic');
  if (a.kind === 'exact-rational') {
    check.require(exact(a, ['kind']), 'Exact rational arithmetic does not accept rounding fields');
    return x => x;
  }
  check.require(a.kind === 'fixed-binary-grid' &&
    exact(a, ['kind','fractionBits','rounding','stage','exceptionalValues']) &&
    a.stage === 'after-complete-coordinate' && a.exceptionalValues === 'none' &&
    ['nearest-even','toward-zero','down','up'].includes(a.rounding) &&
    Number.isSafeInteger(a.fractionBits) && a.fractionBits >= 0, 'Invalid fixed binary grid contract');
  if (a.fractionBits >= check.integerBits || a.fractionBits > 10000000)
    check.fail('unresolved', 'Fixed grid exceeds the available exact integer budget', 'resource-exhaustion');
  const scale = 1n << BigInt(a.fractionBits);
  return x => {
    const n = x.numerator * scale, d = x.denominator;
    check.bits(n);
    let k = n / d;
    const remainder = n % d, twice = 2n * (remainder < 0n ? -remainder : remainder);
    if (a.rounding === 'down' && remainder < 0n) k--;
    if (a.rounding === 'up' && remainder > 0n) k++;
    if (a.rounding === 'nearest-even' && (twice > d || (twice === d && k % 2n !== 0n)))
      k += n < 0n ? -1n : 1n;
    return check.fraction(k, scale);
  };
}

export function observeAffineApproximation(system: AffineSystem, request: CertifiedApproximationRequest,
  limits?: RecursionLimits): RecursionResult<CertifiedApproximation> {
  return checking(limits, (check: Check) => {
    check.require(exact(request, ['kind','metric','initial','tolerance','maxIterations','arithmetic']) &&
      request.kind === 'approximation' && request.metric === 'maximum-absolute-coordinate-distance' &&
      Number.isSafeInteger(request.maxIterations) && request.maxIterations >= 0, 'Malformed affine approximation request');
    check.require(check.rational(request.tolerance).numerator >= 0n, 'A tolerance cannot be negative');
    const round = roundingMap(request.arithmetic, check);
    const { extent, forms, coefficients } = affineRows(system, check);
    check.extent(extent, request.initial);
    let current = extent.map(o => check.rational(request.initial[o]));
    const target = solveRows(extent, forms, coefficients, check).solution;
    const contraction = check.maximum(coefficients.map(row =>
      row.reduce((sum, c) => check.add(sum, check.absolute(c)), zero)));
    if (check.compare(contraction, one) >= 0)
      check.fail('unresolved', 'The maximum-coordinate contraction premise is unproved', 'unsupported', {contraction});
    const gap = check.subtract(one, contraction);
    const distance = (x: Rational[], y: Rational[]) =>
      check.maximum(x.map((q,i) => check.absolute(check.subtract(q, y[i]))));
    for (let iterations = 0; ; iterations++) {
      check.step();
      const actual = coefficients.map((row,i) =>
        row.reduce((sum,c,j) => check.add(sum, check.multiply(c, current[j])), forms[i].constant));
      // Each coordinate uses the same input tuple. Only the full result is rounded.
      const computed = actual.map(round);
      const computedResidual = distance(computed, current);
      const evaluationError = distance(computed, actual);
      const errorBound = check.divide(check.add(computedResidual, evaluationError), gap);
      if (check.compare(distance(current, extent.map(o => target[o])), errorBound) > 0)
        check.fail('engine-failure', 'Certified bound contradicts the exact solution', 'engine-failure');
      if (check.compare(errorBound, request.tolerance) <= 0 || iterations === request.maxIterations) {
        const candidate = Object.fromEntries(extent.map((o,i) => [o,current[i]]));
        const certificate = structuredClone({...request, target, candidate, iterations, contraction,
          computedResidual, evaluationError, outputEncodingError: zero, errorBound});
        if (check.compare(errorBound, request.tolerance) <= 0) return certificate;
        check.fail('unresolved', 'Requested tolerance was not met within the iteration bound',
          'resource-exhaustion', certificate);
      }
      current = computed;
    }
  });
}
