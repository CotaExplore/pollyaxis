/** Exact dimensional descriptions and checked observations: §§5.6–5.8 and J.5.
 * Opaque handles retain their exact space. Independent consumer interfaces admit
 * callbacks and symbolic evidence; a value cannot certify its own conditions.
 */
import { createHash } from 'node:crypto';
import { isDeepStrictEqual } from 'node:util';
import {
  nativeInterfaceAuthority, nativeValueTerm, nativeValueType, standardOrigin,
  type NativeCallback, type NativeConsumer, type NativeEvaluation,
  type NativeObligation, type NativeReference, type NativeValue,
} from './interfaces.ts';
import { termFingerprint } from './propositions.ts';
import { STRUCTURE, atom, application, kindFunction, termKey, type TypeTerm } from './types.ts';
import {
  alignDimensions, alignedPresence, fillAlignedSide, type DimensionalAlignment,
  type DimensionalAlignedSide, type DimensionalCorrespondence,
} from './correspondence.ts';

export type DimensionalStatus = 'established' | 'refuted' | 'unresolved' | 'invalid' | 'ambiguous' | 'contradictory' | 'engine-failure';
export type DimensionalObligation = {
  claim: string; status: DimensionalStatus; reason?: string;
  reference?: NativeReference; arguments?: readonly NativeValue[];
};
export type DimensionalResult<T> = {
  status: DimensionalStatus; value?: T; reason?: string; obligations: DimensionalObligation[];
};
export type CoordinateComponent = { key: string; value: NativeValue };
export type CoordinateData =
  | { tag: 'bindings'; entries: readonly { role: string; component: CoordinateComponent }[] }
  | { tag: 'symbolic'; witness: NativeValue }
  | { tag: 'product'; left: CoordinateData; right: CoordinateData };
export type DimensionalMember = { coordinate: CoordinateData; status: DimensionalStatus; reason?: string; obligations: readonly DimensionalObligation[] };
export type DimensionalEnumeration = { complete: boolean; members: readonly DimensionalMember[]; coverage?: DimensionalResult<void> };
export type DimensionalProofAuthority = {
  reference: NativeReference; consumerScopes: readonly string[]; claim: string;
  verify: () => DimensionalResult<void>;
};
export type DomainObserver = {
  reference: NativeReference; consumerScopes: readonly string[]; elementType: string;
  contains: (component: CoordinateComponent) => DimensionalResult<void>;
};
export type JointDomainObserver = {
  reference: NativeReference; consumerScopes: readonly string[];
  contains: (coordinate: CoordinateData) => DimensionalResult<void>;
};
export type DimensionalBinding = {
  reference: NativeReference; type: string; consumerScopes: readonly string[]; value: DimensionalObject;
};
export type DimensionalTransformObserver = {
  reference: NativeReference; consumerScopes: readonly string[]; transformation: string; outputType: string;
  requires: (coordinate: DimensionalCoordinate) => DimensionalResult<void>;
  read: (coordinate: DimensionalCoordinate) => DimensionalResult<NativeValue>;
};
export type DimensionalEnvironment = {
  values: Record<string, DimensionalBinding>; native: NativeConsumer;
  proofs?: readonly DimensionalProofAuthority[];
  domainObservers?: Readonly<Record<string, DomainObserver>>;
  jointObservers?: Readonly<Record<string, JointDomainObserver>>;
  transformObservers?: Readonly<Record<string, DimensionalTransformObserver>>;
  maxSteps?: number;
};

export type DimensionBase = { tag: string; key: string; type: string };
export type DimensionalDomain = DimensionBase & {
  tag: 'dimension-domain'; reference: NativeReference; interpretation: NativeReference;
  elementType: string; elements?: readonly CoordinateComponent[]; order?: readonly string[];
  contains: (component: CoordinateComponent, context: DimensionalEnvironment) => DimensionalResult<void>;
};
export type DimensionalAxisDescription = DimensionBase & { tag: 'axis-description'; domain: DimensionalDomain };
export type DimensionalAxisReference = DimensionBase & {
  tag: 'axis-reference'; reference: NativeReference; provenance: 'source-declaration' | 'committed-creation';
};
export type DimensionSlot = {
  role: string; domain: DimensionalDomain; axis?: DimensionalAxisReference; positional: boolean;
};
export type DimensionalJointDomain = DimensionBase & {
  tag: 'joint-domain'; structure: TypeTerm; roles?: readonly string[];
  candidates?: readonly CoordinateData[];
  contains: (coordinate: CoordinateData, context: DimensionalEnvironment) => DimensionalResult<void>;
  candidateCoverage: (context: DimensionalEnvironment) => DimensionalResult<void>;
};
export type DimensionalSpace = DimensionBase & {
  tag: 'space'; structure: TypeTerm; occurrences?: readonly DimensionSlot[];
  symbolicOccurrences?: NativeReference; presentation?: readonly string[]; joint: DimensionalJointDomain;
  validateComponents: (coordinate: CoordinateData, context: DimensionalEnvironment) => DimensionalResult<void>;
};
export type DimensionalCoordinate = DimensionBase & { tag: 'coordinate'; space: DimensionalSpace; data: CoordinateData };
export type DimensionalBindings = DimensionBase & { tag: 'coordinate-bindings'; structure: TypeTerm; data: CoordinateData };
export type DimensionalSlot = DimensionBase & { tag: 'slot'; space: DimensionalSpace; occurrence: DimensionSlot };
export type DimensionalSlots = DimensionBase & {
  tag: 'slot-description'; space: DimensionalSpace; occurrences?: readonly DimensionalSlot[]; symbolic?: NativeReference;
};
export type DimensionalComponent = DimensionBase & { tag: 'coordinate-component'; component: CoordinateComponent; elementType: string };
export type DimensionalDomainDescription = DimensionBase & { tag: 'domain-description'; domain: DimensionalDomain; elementType: string };
export type DimensionalValues = DimensionBase & {
  tag: 'values'; space: DimensionalSpace; elementType: string;
  read: (coordinate: DimensionalCoordinate, context: DimensionalEnvironment) => DimensionalResult<NativeValue>;
};
export type CoordinatePair = { from: CoordinateData; to: CoordinateData };
export type DimensionalMap = DimensionBase & {
  tag: 'coordinate-map'; category: 'BackMap' | 'Embedding' | 'Projection' | 'Bijection';
  from: DimensionalSpace; to: DimensionalSpace; table?: readonly CoordinatePair[];
  callback?: Extract<NativeValue, { tag: 'callable' }>;
};
export type DimensionalPermutation = DimensionBase & { tag: 'permutation'; space: DimensionalSpace; order: readonly string[] };
export type DimensionalReducer = DimensionBase & {
  tag: 'reducer'; source: DimensionalSpace; target: DimensionalSpace; inputType: string; outputType: string;
  reference: NativeReference; ordering: 'explicit' | 'unordered'; grouping: string; completion: string;
  empty: 'reject' | 'defined'; consumerScopes: readonly string[];
  order?: (fibre: readonly DimensionalCoordinate[]) => readonly DimensionalCoordinate[];
  requires: (target: DimensionalCoordinate, fibre: readonly DimensionalCoordinate[], values: readonly NativeValue[]) => DimensionalResult<void>;
  combine: (target: DimensionalCoordinate, fibre: readonly DimensionalCoordinate[], values: readonly NativeValue[]) => DimensionalResult<NativeValue>;
};
export type DimensionalInterpolation = DimensionBase & {
  tag: 'interpolation'; source: DimensionalSpace; target: DimensionalSpace; inputType: string; outputType: string;
  reference: NativeReference; consumerScopes: readonly string[];
  sampling: string; geometry: string; boundary: string; synthesis: string;
  requires: (coordinate: DimensionalCoordinate) => DimensionalResult<void>;
  evaluate: (coordinate: DimensionalCoordinate, read: (coordinate: DimensionalCoordinate) => DimensionalResult<NativeValue>) => DimensionalResult<NativeValue>;
};
export type DimensionalPolicy = DimensionBase & { tag: 'domain-policy'; name: 'Exact' | 'Inner' | 'Outer' | 'Left' | 'Right' };
export type DimensionalObject = DimensionalDomain | DimensionalAxisDescription | DimensionalAxisReference
  | DimensionalSpace | DimensionalJointDomain | DimensionalCoordinate | DimensionalBindings | DimensionalSlot
  | DimensionalSlots | DimensionalComponent | DimensionalDomainDescription | DimensionalValues | DimensionalMap
  | DimensionalPermutation | DimensionalReducer | DimensionalInterpolation | DimensionalPolicy
  | DimensionalCorrespondence | DimensionalAlignment | DimensionalAlignedSide;

const admittedObjects = new WeakSet<object>();
export const dimensionalType = (name: string, ...arguments_: string[]) => `@${standardOrigin('Dimensions', name)}${arguments_.length ? `<${arguments_.join(',')}>` : ''}`;
export const dynamicStructure = () => atom(standardOrigin('Dimensions', 'Dynamic'), STRUCTURE);
export const scalarStructure = () => atom(standardOrigin('Dimensions', 'ScalarStructure'), STRUCTURE);
const productStructure = (a: TypeTerm, b: TypeTerm) => application(atom(standardOrigin('Dimensions', 'ProductStructure'), kindFunction([STRUCTURE, STRUCTURE], STRUCTURE)), [a, b], STRUCTURE);
export const dimensionalEstablished = <T>(value?: T): DimensionalResult<T> => ({ status: 'established', ...(value === undefined ? {} : { value }), obligations: [] });
export const dimensionalFailure = <T>(status: Exclude<DimensionalStatus, 'established'>, reason: string, obligations: DimensionalObligation[] = []): DimensionalResult<T> => ({ status, reason, obligations });
export const referenceKey = (r: NativeReference) => JSON.stringify([r.origin, r.revision, r.scope]);
const validReference = (r: NativeReference) => !!r && [r.origin, r.revision, r.scope].every(x => typeof x === 'string' && x.length > 0);
const sameReference = (a: NativeReference, b: NativeReference) => referenceKey(a) === referenceKey(b);
export const nativeDatumKey = (v: NativeValue) => termFingerprint(nativeValueTerm(v));
export const componentKey = (c: CoordinateComponent) => JSON.stringify([c.key, nativeDatumKey(c.value)]);
export function coordinateDataKey(c: CoordinateData): string {
  if (c.tag === 'bindings') return JSON.stringify(['bindings', [...c.entries].sort((a, b) => a.role.localeCompare(b.role)).map(x => [x.role, componentKey(x.component)])]);
  if (c.tag === 'product') {
    // Keep nested product nodes structured. Re-escaping each child's entire key
    // at every level otherwise grows exponentially even for singleton factors.
    const node = (part: CoordinateData): string | unknown[] => part.tag === 'product'
      ? ['product', node(part.left), node(part.right)] : coordinateDataKey(part);
    return JSON.stringify(node(c));
  }
  return JSON.stringify(['symbolic', nativeDatumKey(c.witness)]);
}
export function dimensionalDigest(value: unknown): string {
  return createHash('sha256').update(JSON.stringify(value, (_, v) => typeof v === 'bigint' ? { bigint: String(v) } : v)).digest('hex');
}
export function dimensionalFreeze<T>(value: T): T {
  if (Array.isArray(value)) return Object.freeze(value.map(dimensionalFreeze)) as T;
  if (value && typeof value === 'object') {
    if (admittedObjects.has(value)) return value;
    return Object.freeze(Object.fromEntries(Object.entries(value).map(([k, v]) => [k, dimensionalFreeze(v)]))) as T;
  }
  return value;
}
/** Private object admission is shared with the correspondence kernel. */
export function admitDimensionalObject<const T extends DimensionBase>(value: T): T {
  const result = dimensionalFreeze(value); admittedObjects.add(result); return result;
}
export function isDimensionalObject(value: unknown): value is DimensionalObject {
  return !!value && typeof value === 'object' && admittedObjects.has(value);
}
export function sameDimensionalSpace(a: DimensionalSpace, b: DimensionalSpace): boolean {
  return isDimensionalObject(a) && isDimensionalObject(b) && a.key === b.key;
}

// Public descriptor hashes describe mathematical values. They do not identify
// a reader implementation. Only a successful checked construction can add a
// private witness. Nothing here bypasses membership, proof or invocation checks.
type Construction = {
  operation: string; inputs: readonly DimensionalObject[]; details: unknown;
};
const constructions = new WeakMap<DimensionalObject, Construction>();
const materialised = new WeakMap<DimensionalValues, ReadonlyMap<string, NativeValue>>();
const observers = new WeakMap<DimensionalValues, DimensionalTransformObserver>();

function rememberConstruction<T extends DimensionalObject>(value: T, operation: string, inputs: readonly DimensionalObject[], details?: unknown): T {
  constructions.set(value, { operation, inputs, details });
  return value;
}
function sameRecipe(a: DimensionalObject, b: DimensionalObject): boolean {
  const left = constructions.get(a), right = constructions.get(b);
  return !!left && !!right && left.operation === right.operation && left.inputs.length === right.inputs.length
    && left.inputs.every((input, i) => input === right.inputs[i]) && isDeepStrictEqual(left.details, right.details);
}
export function sameDimensionalValueConstruction(a: DimensionalValues, b: DimensionalValues): boolean {
  if (!isDimensionalObject(a) || !isDimensionalObject(b) || a.key !== b.key || a.type !== b.type) return false;
  if (a === b) return true;
  const left = materialised.get(a), right = materialised.get(b);
  // The term fingerprint alone can omit revisions on callable and equality
  // payloads. Compare the exact captured values, including nested descriptors.
  if (!isDeepStrictEqual(left, right) || !isDeepStrictEqual(observers.get(a), observers.get(b))) return false;
  if (sameRecipe(a, b)) return true;
  // A finite reshape and a reindex with the very same backward table can
  // yield one handle. Require both completed tables, identical source and
  // target objects and identical rows. This never equates symbolic readers.
  const x = constructions.get(a), y = constructions.get(b);
  if (!left || !right || a.space !== b.space || !x || !y ||
      !(x.operation === 'reindex' && y.operation === 'reshape' || x.operation === 'reshape' && y.operation === 'reindex')) return false;
  const [source, target, map] = x.inputs, [otherSource, otherTarget, otherMap] = y.inputs;
  return source === otherSource && target === otherTarget && map.tag === 'coordinate-map' && otherMap.tag === 'coordinate-map'
    && map.from === otherMap.from && map.to === otherMap.to && !!map.table && isDeepStrictEqual(map.table, otherMap.table);
}
export function sameDimensionalConstruction(a: DimensionalObject, b: DimensionalObject): boolean {
  if (!isDimensionalObject(a) || !isDimensionalObject(b) || a.tag !== b.tag || a.key !== b.key || a.type !== b.type) return false;
  if (a === b) return true;
  if (a.tag === 'values' && b.tag === 'values') return sameDimensionalValueConstruction(a, b);
  return sameRecipe(a, b);
}

class DimensionalFault extends Error {
  result: DimensionalResult<never>;
  constructor(result: DimensionalResult<never>) { super(result.reason ?? result.status); this.result = result; }
}
/** Finite search is bounded explicitly; exhaustion remains unresolved. */
export class DimensionalCheck {
  readonly context: DimensionalEnvironment; readonly obligations: DimensionalObligation[] = []; private remaining: number;
  constructor(context: DimensionalEnvironment) {
    this.context = context; this.remaining = context.maxSteps ?? context.native.maxSteps ?? 100000;
    if (!Number.isSafeInteger(this.remaining) || this.remaining < 1) this.fail('invalid', 'Dimensional resource limit must be a positive safe integer');
  }
  step(amount = 1): void { this.remaining -= amount; if (this.remaining < 0) this.fail('unresolved', 'Dimensional analysis resource limit reached'); }
  fail(status: Exclude<DimensionalStatus, 'established'>, reason: string): never { throw new DimensionalFault(dimensionalFailure(status, reason)); }
  require(condition: unknown, reason: string, status: Exclude<DimensionalStatus, 'established'> = 'invalid'): asserts condition { if (!condition) this.fail(status, reason); }
  take<T>(result: DimensionalResult<T>): T {
    this.step(); this.obligations.push(...result.obligations);
    if (result.status !== 'established') this.fail(result.status, result.reason ?? 'Required dimensional condition is not established');
    this.require(!result.obligations.some(x => x.status !== 'established'), 'A dimensional result claims success with an undischarged condition', 'engine-failure');
    return result.value as T;
  }
  prove(claim: string): void { this.take(checkDimensionalClaim(claim, this.context)); }
}
export function dimensionalOperation<T>(context: DimensionalEnvironment, body: (check: DimensionalCheck) => T): DimensionalResult<T> {
  let check: DimensionalCheck | undefined;
  try { check = new DimensionalCheck(context); return { status: 'established', value: body(check), obligations: check.obligations }; }
  catch (error) {
    if (error instanceof DimensionalFault) return { ...error.result, obligations: [...(check?.obligations ?? []), ...error.result.obligations] };
    return dimensionalFailure('engine-failure', error instanceof Error ? error.message : String(error), check?.obligations ?? []);
  }
}
export function checkDimensionalClaim(claim: string, context: DimensionalEnvironment): DimensionalResult<void> {
  const selected = context.proofs?.filter(p => p.claim === claim && validReference(p.reference) && p.consumerScopes.includes(context.native.scope)) ?? [];
  if (!selected.length) return dimensionalFailure('unresolved', `No independently admitted scoped proof of ${claim}`, [{ claim, status: 'unresolved' }]);
  const results: DimensionalResult<void>[] = [];
  for (const proof of selected) {
    try { results.push(proof.verify()); } catch (error) { return dimensionalFailure('engine-failure', error instanceof Error ? error.message : String(error)); }
  }
  const established = results.some(r => r.status === 'established' && !r.obligations.some(o => o.status !== 'established'));
  const refuted = results.some(r => r.status === 'refuted');
  const contradictory = results.some(r => r.status === 'contradictory');
  const status: DimensionalStatus = contradictory || established && refuted ? 'contradictory' : refuted ? 'refuted' : established ? 'established' : results.find(r => ['invalid', 'engine-failure'].includes(r.status))?.status ?? 'unresolved';
  // An unresolved alternative cannot be reported as the source of an established
  // proof, and one positive proof cannot erase a known applicable contradiction.
  const supporting = results.findIndex(r => r.status === status && (status !== 'established' || !r.obligations.some(o => o.status !== 'established')));
  return { status, reason: status === 'established' ? undefined : `Scoped evidence for ${claim} is ${status}`, obligations: [{ claim, status, reference: selected[supporting < 0 ? 0 : supporting].reference }] };
}

/** Validate finite native representations without deriving a new value equality. */
export function validateDimensionalDatum(value: NativeValue, expected?: string): string | undefined {
  const active = new Set<object>();
  const visit = (v: NativeValue): string | undefined => {
    if (!v || typeof v !== 'object' || active.has(v)) return 'Malformed or cyclic dimensional datum';
    active.add(v);
    const children = (xs: readonly NativeValue[], type?: string) => {
      for (const x of xs) { const e = visit(x); if (e) return e; if (type && nativeValueType(x) !== type) return 'A datum has a different element descriptor'; }
      return undefined;
    };
    let error: string | undefined;
    switch (v.tag) {
      case 'boolean': error = typeof v.value === 'boolean' ? undefined : 'Malformed Boolean'; break;
      case 'unit': break;
      case 'text': case 'scalar': error = typeof v.value === 'string' && !/[\uD800-\uDBFF](?![\uDC00-\uDFFF])|(?<![\uD800-\uDBFF])[\uDC00-\uDFFF]/u.test(v.value) && (v.tag === 'text' || [...v.value].length === 1) ? undefined : 'Malformed text or scalar'; break;
      case 'byte': error = Number.isInteger(v.value) && v.value >= 0 && v.value <= 255 ? undefined : 'Malformed Byte'; break;
      case 'bytes': error = Array.isArray(v.value) && v.value.every(x => Number.isInteger(x) && x >= 0 && x <= 255) ? undefined : 'Malformed Bytes'; break;
      case 'integer': case 'natural': error = typeof v.value === 'bigint' && (v.tag === 'integer' || v.value >= 0n) ? undefined : 'Malformed integer'; break;
      case 'rational': {
        if (typeof v.numerator !== 'bigint' || typeof v.denominator !== 'bigint' || v.denominator <= 0n) error = 'Malformed rational';
        else { let a = v.numerator < 0n ? -v.numerator : v.numerator, b = v.denominator; while (b) [a, b] = [b, a % b]; if (a !== 1n) error = 'Rational is not in canonical form'; }
        break;
      }
      case 'ordering': error = ['Less', 'Equal', 'Greater'].includes(v.value) ? undefined : 'Malformed Ordering'; break;
      case 'division': error = typeof v.quotient === 'bigint' && typeof v.remainder === 'bigint' && v.remainder >= 0n ? undefined : 'Malformed Division'; break;
      case 'error': error = typeof v.type === 'string' && v.type ? undefined : 'Error has no descriptor'; break;
      case 'opaque': error = typeof v.type === 'string' && v.type && typeof v.origin === 'string' && v.origin && typeof v.scope === 'string' && v.scope ? undefined : 'Opaque datum has no exact descriptor or provenance'; break;
      case 'callable': error = validReference(v.reference) && Array.isArray(v.parameterTypes) && v.parameterTypes.every(x => typeof x === 'string' && x) && v.resultType ? undefined : 'Malformed callable interface'; break;
      case 'equality': error = validReference(v.reference) && v.reference.type && ['value', 'nominal'].includes(v.reference.kind) ? undefined : 'Malformed equality interface'; break;
      case 'option': error = !v.elementType ? 'Option has no descriptor' : v.value === null ? undefined : children([v.value], v.elementType); break;
      case 'result': error = !v.valueType || !v.errorType || !['Ok', 'Error'].includes(v.variant) ? 'Malformed Result' : children([v.value], v.variant === 'Ok' ? v.valueType : v.errorType); break;
      case 'list': case 'finite-set': error = !v.elementType || !Array.isArray(v.items) ? 'Malformed collection' : children(v.items, v.elementType); break;
      case 'finite-map': error = !v.keyType || !v.valueType || !Array.isArray(v.entries) ? 'Malformed finite map' : children(v.entries.map(e => e.key), v.keyType) ?? children(v.entries.map(e => e.value), v.valueType); break;
      default: error = 'Unknown native datum category';
    }
    active.delete(v); return error;
  };
  try { return visit(value) ?? (expected && nativeValueType(value) !== expected ? 'Dimensional datum differs from its exact element descriptor' : undefined); }
  catch { return 'Malformed dimensional datum'; }
}

export function makeFiniteDomain(reference: NativeReference, elementType: string, components: readonly CoordinateComponent[], order?: readonly string[], interpretation: NativeReference = reference): DimensionalResult<DimensionalDomain> {
  if (!validReference(reference) || !validReference(interpretation) || !elementType) return dimensionalFailure('invalid', 'Coordinate domain has no exact typed reference');
  const seen = new Set<string>();
  for (const component of components) {
    if (!component || typeof component.key !== 'string' || !component.key || seen.has(component.key)) return dimensionalFailure('invalid', 'Coordinate occurrence keys must be unique and nonempty');
    const error = validateDimensionalDatum(component.value, elementType); if (error) return dimensionalFailure('invalid', error); seen.add(component.key);
  }
  if (order !== undefined && !coversNamesOnce(order, seen)) return dimensionalFailure('invalid', 'Positional enumeration is not a bijection onto the component domain');
  const elements = dimensionalFreeze(components), key = dimensionalDigest(['domain', referenceKey(reference), referenceKey(interpretation), elementType, elements.map(componentKey), order]);
  const domain: DimensionalDomain = {
    tag: 'dimension-domain', key, type: dimensionalType(order ? 'OrderedDomain' : 'Domain', elementType), reference: dimensionalFreeze(reference), interpretation: dimensionalFreeze(interpretation), elementType, elements,
    ...(order ? { order: dimensionalFreeze(order) } : {}),
    contains: (component) => {
      const error = validateDimensionalDatum(component.value, elementType); if (error) return dimensionalFailure('invalid', error);
      const found = elements.find(x => x.key === component.key);
      return found && componentKey(found) === componentKey(component) ? dimensionalEstablished() : dimensionalFailure('refuted', 'Component is outside the exact coordinate domain');
    },
  };
  return dimensionalEstablished(admitDimensionalObject(domain));
}
export function makeSymbolicDomain(reference: NativeReference, elementType: string, observer: NativeReference, interpretation: NativeReference = reference): DimensionalResult<DimensionalDomain> {
  if (![reference, observer, interpretation].every(validReference) || !elementType) return dimensionalFailure('invalid', 'Symbolic domain lacks typed identity or observer provenance');
  observer = dimensionalFreeze(observer);
  const key = dimensionalDigest(['symbolic-domain', referenceKey(reference), elementType, referenceKey(observer), referenceKey(interpretation)]);
  return dimensionalEstablished(admitDimensionalObject({
    tag: 'dimension-domain', key, type: dimensionalType('Domain', elementType), reference: dimensionalFreeze(reference), interpretation: dimensionalFreeze(interpretation), elementType,
    contains: (component: CoordinateComponent, context: DimensionalEnvironment): DimensionalResult<void> => {
      const error = validateDimensionalDatum(component.value, elementType); if (error) return dimensionalFailure('invalid', error);
      const selected = context.domainObservers?.[observer.origin];
      if (!selected || !sameReference(selected.reference, observer) || selected.elementType !== elementType || !selected.consumerScopes.includes(context.native.scope)) return dimensionalFailure('unresolved', 'Symbolic coordinate membership lacks an admitted exact observer');
      try { return selected.contains(dimensionalFreeze(component)); } catch (e) { return dimensionalFailure('engine-failure', String(e)); }
    },
  } as DimensionalDomain));
}
export function axisDescription(domain: DimensionalDomain): DimensionalResult<DimensionalAxisDescription> {
  if (!isDimensionalObject(domain) || domain.tag !== 'dimension-domain') return dimensionalFailure('invalid', 'Axis description requires an admitted coordinate domain');
  return dimensionalEstablished(admitDimensionalObject({ tag: 'axis-description', key: dimensionalDigest(['axis-description', domain.key]), type: dimensionalType('AxisDescription', domain.elementType), domain }));
}
/** Called by source binding or a completed identity commitment, never by a pure transformation. */
export function admittedAxisReference(reference: NativeReference, provenance: DimensionalAxisReference['provenance']): DimensionalResult<DimensionalAxisReference> {
  if (!validReference(reference) || !['source-declaration', 'committed-creation'].includes(provenance)) return dimensionalFailure('invalid', 'Axis reference lacks declaration or complete commitment provenance');
  return dimensionalEstablished(admitDimensionalObject({ tag: 'axis-reference', key: dimensionalDigest(['axis', referenceKey(reference)]), type: dimensionalType('AxisReference'), reference: dimensionalFreeze(reference), provenance }));
}

const rawBindings = (entries: readonly { role: string; component: CoordinateComponent }[]): CoordinateData => dimensionalFreeze({ tag: 'bindings', entries });
export const emptyCoordinate = (): CoordinateData => rawBindings([]);
export function componentBindings(entries: Readonly<Record<string, CoordinateComponent>>): CoordinateData { return rawBindings(Object.entries(entries).map(([role, component]) => ({ role, component }))); }
export function coordinateComponents(raw: CoordinateData): ReadonlyMap<string, CoordinateComponent> | undefined { return raw.tag === 'bindings' ? new Map(raw.entries.map(e => [e.role, e.component])) : undefined; }
function validateSlots(slots: readonly DimensionSlot[], raw: CoordinateData, context: DimensionalEnvironment): DimensionalResult<void> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(raw.tag === 'bindings', 'Finite occurrences require explicit component bindings');
    const byRole = new Map<string, CoordinateComponent>();
    check.require(Array.isArray(raw.entries) && raw.entries.length === slots.length, 'Coordinate must assign each occurrence exactly once');
    for (let i = 0; i < raw.entries.length; i++) {
      const entry = raw.entries[i];
      check.require(Object.hasOwn(raw.entries, i) && entry?.component && !byRole.has(entry.role), 'Coordinate must assign each occurrence exactly once');
      byRole.set(entry.role, entry.component);
    }
    check.require(slots.every(s => byRole.has(s.role)), 'Coordinate must assign each occurrence exactly once');
    for (const slot of slots) check.take(slot.domain.contains(byRole.get(slot.role)!, context));
  });
}
export function makeJointDomain(structure: TypeTerm, roles: readonly string[] | undefined, candidates: readonly CoordinateData[] | undefined, identity: unknown, contains: DimensionalJointDomain['contains'], candidateCoverage?: DimensionalJointDomain['candidateCoverage']): DimensionalJointDomain {
  return admitDimensionalObject({ tag: 'joint-domain', key: dimensionalDigest(['joint', termKey(structure), roles, identity, candidates?.map(coordinateDataKey)]), type: dimensionalType('JointDomain', termKey(structure)), structure: dimensionalFreeze(structure), ...(roles ? { roles: dimensionalFreeze(roles) } : {}), ...(candidates ? { candidates: dimensionalFreeze(candidates) } : {}), contains, candidateCoverage: candidateCoverage ?? (() => candidates ? dimensionalEstablished() : dimensionalFailure('unresolved', 'No exhaustive coordinate carrier is admitted')) });
}
// A sparse array can pass .some() checks because holes are skipped. Consume
// each required name once, independently of the supplied presentation order.
function coversNamesOnce(names: readonly string[], expected: ReadonlySet<string>): boolean {
  if (!Array.isArray(names) || names.length !== expected.size) return false;
  const remaining = new Set(expected);
  for (let i = 0; i < names.length; i++) {
    if (!Object.hasOwn(names, i) || !remaining.delete(names[i])) return false;
  }
  return remaining.size === 0;
}
function validSlotBindings(domain: DimensionalDomain, axis: DimensionalAxisReference | undefined, positional: boolean): boolean {
  return isDimensionalObject(domain) && domain.tag === 'dimension-domain'
    && (axis === undefined || (isDimensionalObject(axis) && axis.tag === 'axis-reference'))
    && (!positional || !!domain.order);
}
/** The complete joint relation, rather than its component envelope, defines membership. */
export function makeDimensionalSpace(structure: TypeTerm, occurrences: readonly DimensionSlot[] | undefined, presentation: readonly string[] | undefined, joint: DimensionalJointDomain, identity: unknown, validateComponents?: DimensionalSpace['validateComponents'], symbolicOccurrences?: NativeReference): DimensionalResult<DimensionalSpace> {
  if (!isDimensionalObject(joint) || joint.tag !== 'joint-domain' || termKey(joint.structure) !== termKey(structure)) return dimensionalFailure('invalid', 'Space and complete joint domain have different structure witnesses');
  if (occurrences) {
    const roles = new Set<string>();
    if (!Array.isArray(occurrences)) return dimensionalFailure('invalid', 'Malformed finite occurrence list');
    for (let i = 0; i < occurrences.length; i++) {
      const s: DimensionSlot = occurrences[i];
      if (!Object.hasOwn(occurrences, i) || typeof s?.role !== 'string' || !s.role || roles.has(s.role)
          || !validSlotBindings(s.domain, s.axis, s.positional)) {
        return dimensionalFailure('invalid', 'Malformed occurrence or positional enumeration');
      }
      roles.add(s.role);
    }
    if (joint.roles !== undefined && !coversNamesOnce(joint.roles, roles)) return dimensionalFailure('invalid', 'Joint domain assigns different occurrence roles');
    if (presentation !== undefined && !coversNamesOnce(presentation, roles)) return dimensionalFailure('invalid', 'Descriptor presentation is not a permutation of its occurrences');
  } else if (presentation || !symbolicOccurrences || !validReference(symbolicOccurrences)) return dimensionalFailure('invalid', 'Symbolic occurrences retain their exact description and have no invented presentation');
  const kept = occurrences ? dimensionalFreeze(occurrences) : undefined;
  return dimensionalEstablished(admitDimensionalObject({
    tag: 'space', key: dimensionalDigest(['space', termKey(structure), occurrences?.map(s => [s.role, s.domain.key, s.axis?.key, s.positional]), presentation, joint.key, identity, symbolicOccurrences]), type: dimensionalType('Space', termKey(structure)), structure: dimensionalFreeze(structure), occurrences: kept, presentation: presentation ? dimensionalFreeze(presentation) : undefined, joint, symbolicOccurrences: symbolicOccurrences ? dimensionalFreeze(symbolicOccurrences) : undefined,
    validateComponents: validateComponents ?? ((raw, context) => kept ? validateSlots(kept, raw, context) : dimensionalFailure('unresolved', 'Symbolic occurrence assignment requires its own observation interface')),
  } as DimensionalSpace));
}
export function scalarSpace(): DimensionalSpace {
  const structure = scalarStructure(), empty = emptyCoordinate();
  const joint = makeJointDomain(structure, [], [empty], ['scalar'], raw => coordinateDataKey(raw) === coordinateDataKey(empty) ? dimensionalEstablished() : dimensionalFailure('refuted', 'Scalar space has only its empty coordinate'));
  return makeDimensionalSpace(structure, [], [], joint, 'scalar').value!;
}
function singleSpace(domain: DimensionalDomain, axis: DimensionalAxisReference | undefined, positional: boolean): DimensionalResult<DimensionalSpace> {
  if ((!positional && axis === undefined) || !validSlotBindings(domain, axis, positional)) return dimensionalFailure('invalid', 'One occurrence requires admitted identity/domain information and its positional enumeration');
  const structure = dynamicStructure(), role = 'occurrence', slots: DimensionSlot[] = [{ role, domain, axis, positional }];
  const candidates = domain.elements?.map(component => rawBindings([{ role, component }]));
  const joint = makeJointDomain(structure, [role], candidates, ['single', domain.key, axis?.key, positional], (raw, context) => validateSlots(slots, raw, context));
  return makeDimensionalSpace(structure, slots, [role], joint, ['single', domain.key, axis?.key, positional]);
}
export const identified = (axis: DimensionalAxisReference, domain: DimensionalDomain) => singleSpace(domain, axis, false);
export const positional = (domain: DimensionalDomain) => singleSpace(domain, undefined, true);
export function makeSymbolicSpace(structure: TypeTerm, occurrences: NativeReference, domainReference: NativeReference, observer: NativeReference, candidates?: readonly CoordinateData[]): DimensionalResult<DimensionalSpace> {
  if (![occurrences, domainReference, observer].every(validReference)) return dimensionalFailure('invalid', 'Symbolic space requires exact occurrence, joint-domain and observer references');
  observer = dimensionalFreeze(observer);
  const contains = (raw: CoordinateData, context: DimensionalEnvironment): DimensionalResult<void> => {
    const selected = context.jointObservers?.[observer.origin];
    if (!selected || !sameReference(selected.reference, observer) || !selected.consumerScopes.includes(context.native.scope)) return dimensionalFailure('unresolved', 'Exact symbolic space membership remains unresolved');
    try { return selected.contains(dimensionalFreeze(raw)); } catch (error) { return dimensionalFailure('engine-failure', String(error)); }
  };
  const joint = makeJointDomain(structure, undefined, candidates, [domainReference, observer], contains, context => checkDimensionalClaim(`candidate-coverage:${joint.key}`, context));
  return makeDimensionalSpace(structure, undefined, undefined, joint, ['symbolic-space', occurrences, domainReference, observer], () => dimensionalEstablished(), occurrences);
}
function mergeProductCoordinate(left: CoordinateData, right: CoordinateData, finite: boolean): CoordinateData {
  if (!finite) return dimensionalFreeze({ tag: 'product', left, right });
  if (left.tag !== 'bindings' || right.tag !== 'bindings') throw new Error('Finite product coordinate lacks component assignments');
  return rawBindings([...left.entries.map(e => ({ role: `left/${e.role}`, component: e.component })), ...right.entries.map(e => ({ role: `right/${e.role}`, component: e.component }))]);
}
export function splitProductCoordinate(raw: CoordinateData, left: DimensionalSpace, right: DimensionalSpace): { left: CoordinateData; right: CoordinateData } | undefined {
  if (!left.occurrences || !right.occurrences) return raw.tag === 'product' ? { left: raw.left, right: raw.right } : undefined;
  if (raw.tag !== 'bindings' || raw.entries.some(e => !e.role.startsWith('left/') && !e.role.startsWith('right/'))) return;
  return { left: rawBindings(raw.entries.filter(e => e.role.startsWith('left/')).map(e => ({ role: e.role.slice(5), component: e.component }))), right: rawBindings(raw.entries.filter(e => e.role.startsWith('right/')).map(e => ({ role: e.role.slice(6), component: e.component }))) };
}
export function product(left: DimensionalSpace, right: DimensionalSpace, context: DimensionalEnvironment): DimensionalResult<DimensionalSpace> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(left) && isDimensionalObject(right), 'Product requires admitted spaces');
    const structure = productStructure(left.structure, right.structure), finite = !!left.occurrences && !!right.occurrences;
    const slots = finite ? [...left.occurrences!.map(s => ({ ...s, role: `left/${s.role}` })), ...right.occurrences!.map(s => ({ ...s, role: `right/${s.role}` }))] : undefined;
    const presentation = finite && left.presentation && right.presentation ? [...left.presentation.map(r => `left/${r}`), ...right.presentation.map(r => `right/${r}`)] : undefined;
    // A Cartesian carrier is a set of candidates, not a proof of membership.
    // With only one carrier, emptiness is the only way to justify an empty list.
    const lc = left.joint.candidates, rc = right.joint.candidates;
    const candidates: CoordinateData[] | undefined = lc || rc ? [] : undefined;
    if (lc && rc) for (const l of lc) for (const r of rc) {
      check.step(); candidates!.push(mergeProductCoordinate(l, r, finite));
    }
    // Coverage and point membership have separate consumers. Inspect each available
    // coverage root once, and use only covered factors to justify an empty product.
    const factors = [left, right].filter(space => space.joint.candidates !== undefined);
    const carrierCheck = (ctx: DimensionalEnvironment, inner: DimensionalCheck, point: boolean): boolean => {
      const roots = factors.map(space => ({ space, proof: space.joint.candidateCoverage(ctx) }));
      for (const { proof } of roots) {
        if (!['established', 'refuted', 'unresolved'].includes(proof.status) ||
            proof.status === 'established' && proof.obligations.some(o => o.status !== 'established')) inner.take(proof);
      }
      if (candidates?.length && roots.every(({ proof }) => proof.status === 'established')) {
        for (const { proof } of roots) inner.take(proof);
        return false;
      }
      const pending: DimensionalObligation[] = [];
      for (const { space, proof } of roots) {
        if (proof.status !== 'established') { pending.push(...proof.obligations); continue; }
        let empty = true;
        for (const raw of space.joint.candidates!) {
          inner.step();
          const member = checkCoordinateMembership(space, raw, ctx);
          if (member.status === 'refuted') continue;
          if (member.status === 'unresolved') pending.push(...member.obligations);
          else if (member.status !== 'established') inner.take(member);
          empty = false; break;
        }
        if (empty) { inner.take(proof); return true; }
      }
      if (point) return false;
      inner.obligations.push(...pending);
      inner.fail('unresolved', 'Cartesian coverage or a current empty factor is required');
    };
    const contains = (raw: CoordinateData, ctx: DimensionalEnvironment) => dimensionalOperation(ctx, (c: DimensionalCheck) => {
      // When a short cut is unavailable, a supplied pair still has its own point check.
      if (candidates?.length === 0 && carrierCheck(ctx, c, true)) c.fail('refuted', 'A product with an empty factor has no coordinates');
      const pair = splitProductCoordinate(raw, left, right); c.require(pair, 'Product coordinate has no exact left and right assignments');
      const l = checkCoordinateMembership(left, pair.left, ctx), r = checkCoordinateMembership(right, pair.right, ctx);
      for (const result of [l, r]) if (!['refuted', 'unresolved', 'established'].includes(result.status)) c.take(result);
      if (r.status === 'refuted') c.take(r);
      c.take(l); c.take(r);
    });
    const coverage = (ctx: DimensionalEnvironment) => dimensionalOperation(ctx, (inner: DimensionalCheck) => {
      carrierCheck(ctx, inner, false);
    });
    const joint = makeJointDomain(structure, slots?.map(s => s.role), candidates, ['product', left.key, right.key], contains, coverage);
    const symbolic = finite ? undefined : { origin: `product-occurrences:${left.key}:${right.key}`, revision: '1', scope: context.native.scope };
    return check.take(makeDimensionalSpace(structure, slots, presentation, joint, ['product', left.key, right.key], finite ? undefined : () => dimensionalEstablished(), symbolic));
  });
}
export function checkCoordinateMembership(space: DimensionalSpace, data: CoordinateData, context: DimensionalEnvironment): DimensionalResult<void> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(space) && space.tag === 'space', 'Coordinate requires an exact admitted space');
    check.take(space.validateComponents(data, context)); check.take(space.joint.contains(data, context));
  });
}
export function coordinate(space: DimensionalSpace, data: CoordinateData, context: DimensionalEnvironment): DimensionalResult<DimensionalCoordinate> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.take(checkCoordinateMembership(space, data, context));
    const point = admitDimensionalObject({ tag: 'coordinate', key: dimensionalDigest(['coordinate', space.key, coordinateDataKey(data)]), type: dimensionalType('Coordinate', termKey(space.structure)), space, data: dimensionalFreeze(data) });
    return rememberConstruction(point, 'coordinate', [space], point.data);
  });
}
export function coordinateBindings(structure: TypeTerm, data: CoordinateData): DimensionalBindings {
  return admitDimensionalObject({ tag: 'coordinate-bindings', key: dimensionalDigest(['coordinate-bindings', termKey(structure), coordinateDataKey(data)]), type: dimensionalType('CoordinateBindings', termKey(structure)), structure, data: dimensionalFreeze(data) });
}
export function coordinateFromList(space: DimensionalSpace, components: readonly (NativeValue | CoordinateComponent)[], context: DimensionalEnvironment): DimensionalResult<DimensionalCoordinate> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(space.presentation && space.occurrences, 'Indexing requires the descriptor\'s established finite presentation; use coordinate bindings for a symbolic or unordered family');
    check.require(components.length === space.presentation.length, 'Indexing requires exactly one component per occurrence');
    for (let i = 0; i < components.length; i++) check.require(Object.hasOwn(components, i) && components[i], 'Indexing requires exactly one component per occurrence');
    const entries = components.map((supplied, i) => {
      const role = space.presentation![i], slot = space.occurrences!.find(s => s.role === role)!;
      if ('key' in supplied) return { role, component: supplied as CoordinateComponent };
      const error = validateDimensionalDatum(supplied, slot.domain.elementType); check.require(!error, error ?? 'Invalid coordinate component');
      if (slot.domain.elements) {
        const matches = slot.domain.elements.filter(c => nativeDatumKey(c.value) === nativeDatumKey(supplied));
        check.require(matches.length !== 0, 'Index component is outside its exact coordinate domain', 'refuted');
        check.require(matches.length === 1, 'Repeated display values require an explicit coordinate occurrence', 'ambiguous');
        return { role, component: matches[0] };
      }
      return { role, component: { key: nativeDatumKey(supplied), value: supplied } };
    });
    return check.take(coordinate(space, rawBindings(entries), context));
  });
}
export function observeDimensionalMembers(space: DimensionalSpace, context: DimensionalEnvironment): DimensionalResult<DimensionalEnumeration> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(space), 'Domain observation requires an admitted space');
    if (!space.joint.candidates) return { complete: false, members: [] };
    const members: DimensionalMember[] = [], seen = new Set<string>();
    for (const raw of space.joint.candidates) {
      check.step(); const key = coordinateDataKey(raw); if (seen.has(key)) continue; seen.add(key);
      const membership = checkCoordinateMembership(space, raw, context);
      if (membership.status !== 'refuted' && membership.status !== 'unresolved') check.take(membership);
      members.push({ coordinate: raw, status: membership.status, reason: membership.reason, obligations: membership.obligations });
    }
    const coverage = space.joint.candidateCoverage(context);
    if (coverage.status !== 'unresolved' && coverage.status !== 'refuted') check.take(coverage);
    // Complete coverage can support a deferred finite check even with pending members.
    return { complete: coverage.status === 'established', members, coverage };
  });
}
export function enumerateDimensionalSpace(space: DimensionalSpace, context: DimensionalEnvironment): DimensionalResult<readonly DimensionalCoordinate[]> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    const observation = check.take(observeDimensionalMembers(space, context));
    if (!observation.complete || observation.members.some(m => m.status === 'unresolved')) {
      if (observation.coverage && observation.coverage.status !== 'established') check.obligations.push(...observation.coverage.obligations);
      for (const member of observation.members) if (member.status === 'unresolved') check.obligations.push(...member.obligations);
      check.fail('unresolved', 'Complete coordinate enumeration is not established');
    }
    return observation.members.filter(m => m.status === 'established').map(m => check.take(coordinate(space, m.coordinate, context)));
  });
}
export function finiteJointDomain(space: DimensionalSpace, coordinates: readonly CoordinateData[], context: DimensionalEnvironment): DimensionalResult<DimensionalJointDomain> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    const keys = new Set<string>(), kept: CoordinateData[] = [];
    for (const raw of coordinates) { check.take(space.validateComponents(raw, context)); const key = coordinateDataKey(raw); if (!keys.has(key)) { keys.add(key); kept.push(dimensionalFreeze(raw)); } }
    return makeJointDomain(space.structure, space.occurrences?.map(s => s.role), kept, ['finite-subdomain', space.key, [...keys].sort()], raw => keys.has(coordinateDataKey(raw)) ? dimensionalEstablished() : dimensionalFailure('refuted', 'Coordinate is outside the selected joint domain'));
  });
}
export function symbolicJointDomain(space: DimensionalSpace, reference: NativeReference, observer: NativeReference, candidates?: readonly CoordinateData[]): DimensionalResult<DimensionalJointDomain> {
  if (![reference, observer].every(validReference)) return dimensionalFailure('invalid', 'Joint-domain observation requires exact references');
  observer = dimensionalFreeze(observer);
  const contains = (raw: CoordinateData, context: DimensionalEnvironment): DimensionalResult<void> => {
    const selected = context.jointObservers?.[observer.origin];
    if (!selected || !sameReference(selected.reference, observer) || !selected.consumerScopes.includes(context.native.scope)) return dimensionalFailure('unresolved', 'Joint membership has no admitted exact observer');
    try { return selected.contains(dimensionalFreeze(raw)); } catch (error) { return dimensionalFailure('engine-failure', String(error)); }
  };
  const joint = makeJointDomain(space.structure, space.occurrences?.map(s => s.role), candidates, ['symbolic-joint', space.key, reference, observer], contains, context => checkDimensionalClaim(`candidate-coverage:${joint.key}`, context));
  return dimensionalEstablished(joint);
}
export function subspace(space: DimensionalSpace, selected: DimensionalJointDomain, context: DimensionalEnvironment): DimensionalResult<DimensionalSpace> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(selected) && selected.tag === 'joint-domain' && termKey(selected.structure) === termKey(space.structure), 'Selected joint domain has a different structure witness');
    if (selected.candidates) {
      let uncertain = false;
      for (const raw of selected.candidates) {
        check.step(); const chosen = selected.contains(raw, context), parent = checkCoordinateMembership(space, raw, context);
        if (chosen.status === 'refuted') continue;
        if (chosen.status === 'established' && parent.status === 'refuted') check.fail('refuted', 'Selected joint domain is not a subset of the source domain');
        if (!['established', 'refuted', 'unresolved'].includes(chosen.status)) check.take(chosen);
        if (!['established', 'refuted', 'unresolved'].includes(parent.status)) check.take(parent);
        if (parent.status !== 'established') uncertain = true;
      }
      const coverage = selected.candidateCoverage(context);
      if (uncertain || coverage.status !== 'established') check.prove(`subset:${selected.key}:${space.joint.key}`);
    } else check.prove(`subset:${selected.key}:${space.joint.key}`);
    const structure = dynamicStructure(), joint = makeJointDomain(structure, selected.roles, selected.candidates, ['subspace', space.key, selected.key], selected.contains, selected.candidateCoverage);
    return check.take(makeDimensionalSpace(structure, space.occurrences, space.presentation, joint, ['subspace', space.key, selected.key], space.validateComponents, space.symbolicOccurrences));
  });
}
export function slots(space: DimensionalSpace): DimensionalSlots {
  const occurrences = space.occurrences?.map(occurrence => admitDimensionalObject({ tag: 'slot', key: dimensionalDigest(['slot', space.key, occurrence.role]), type: dimensionalType('Slot', termKey(space.structure)), space, occurrence } as DimensionalSlot));
  return admitDimensionalObject({ tag: 'slot-description', key: dimensionalDigest(['slots', space.key]), type: dimensionalType('SlotDescription', termKey(space.structure)), space, occurrences, symbolic: space.symbolicOccurrences });
}
export function axisOf(slot: DimensionalSlot): DimensionalResult<DimensionalAxisReference> {
  return isDimensionalObject(slot) && slot.occurrence.axis ? dimensionalEstablished(slot.occurrence.axis) : dimensionalFailure('refuted', 'Occurrence has no established nominal axis');
}
export function coordinateDomain(slot: DimensionalSlot): DimensionalDomainDescription {
  return admitDimensionalObject({ tag: 'domain-description', key: dimensionalDigest(['domain-description', slot.occurrence.domain.key]), type: dimensionalType('DomainDescription'), domain: slot.occurrence.domain, elementType: slot.occurrence.domain.elementType });
}
export function typedCoordinateComponent(component: CoordinateComponent, elementType: string): DimensionalResult<DimensionalComponent> {
  const error = validateDimensionalDatum(component.value, elementType);
  return error ? dimensionalFailure('invalid', error) : dimensionalEstablished(admitDimensionalObject({ tag: 'coordinate-component', key: dimensionalDigest(['component', componentKey(component), elementType]), type: dimensionalType('CoordinateComponent'), component: dimensionalFreeze(component), elementType }));
}

export function dimensionalHandleOrigin(reference: NativeReference, value: DimensionalObject): string {
  return `dimension-handle:${dimensionalDigest([referenceKey(reference), value.key, value.type])}`;
}
export function bindDimensionalObject(value: DimensionalObject, context: DimensionalEnvironment, suppliedReference?: NativeReference, consumerScopes: readonly string[] = [context.native.scope]): Extract<NativeValue, { tag: 'opaque' }> {
  if (!isDimensionalObject(value)) throw new Error('Cannot bind an unadmitted dimensional object');
  const reference = dimensionalFreeze(suppliedReference ?? { origin: `dimensions:${value.tag}:${value.key}`, revision: '1', scope: context.native.scope });
  if (!validReference(reference) || !consumerScopes.includes(context.native.scope)) throw new Error('Dimensional binding lacks exact consumer permission');
  const handleOrigin = dimensionalHandleOrigin(reference, value), existing = context.values[handleOrigin];
  if (existing && (!sameReference(existing.reference, reference) || existing.value.key !== value.key || existing.type !== value.type)) throw new Error('Dimensional binding origin is already assigned to a different exact value');
  context.values[handleOrigin] = Object.freeze({ reference, type: value.type, consumerScopes: dimensionalFreeze(consumerScopes), value });
  return Object.freeze({ tag: 'opaque', type: value.type, origin: handleOrigin, scope: reference.scope });
}
export function resolveDimensionalObject(value: NativeValue, context: DimensionalEnvironment): DimensionalResult<DimensionalObject> {
  if (value.tag !== 'opaque') return dimensionalFailure('invalid', 'Dimensional interface expects an opaque typed handle');
  const binding = context.values[value.origin];
  if (!binding) return dimensionalFailure('unresolved', 'The exact dimensional value is unavailable to this consumer');
  if (!validReference(binding.reference) || binding.reference.scope !== value.scope || binding.type !== value.type || !binding.consumerScopes.includes(context.native.scope) || !isDimensionalObject(binding.value) || binding.value.type !== binding.type || dimensionalHandleOrigin(binding.reference, binding.value) !== value.origin) return dimensionalFailure('invalid', 'Dimensional handle differs from its exact admitted type, scope, revision, object or consumer permission');
  return dimensionalEstablished(binding.value);
}
function nativeObligations(result: NativeEvaluation): DimensionalObligation[] {
  return (result.obligations ?? []).map(o => ({ claim: `${o.kind}:${referenceKey(o)}:${o.observation}`, status: o.status, reason: o.reason, reference: o, arguments: o.arguments }));
}
export function invokeDimensionalCallback(callback: Extract<NativeValue, { tag: 'callable' }>, arguments_: readonly NativeValue[], context: DimensionalEnvironment): DimensionalResult<NativeValue> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(!validateDimensionalDatum(callback), 'Pure callback has a malformed exact interface');
    const admitted: NativeCallback | undefined = context.native.callbacks?.[callback.reference.origin];
    check.require(admitted && sameReference(admitted.reference, callback.reference) && admitted.consumerScopes.includes(context.native.scope) && admitted.parameterTypes.join('\0') === callback.parameterTypes.join('\0') && admitted.resultType === callback.resultType, 'Callback has no independently admitted exact signature and consumer scope', 'unresolved');
    check.require(arguments_.length === callback.parameterTypes.length, 'Callback argument count differs from its signature');
    for (let i = 0; i < arguments_.length; i++) check.require(!validateDimensionalDatum(arguments_[i], callback.parameterTypes[i]), 'Callback argument differs from its exact descriptor');
    const immutable = dimensionalFreeze(arguments_), required = admitted.requires(immutable, 'complete');
    check.obligations.push({ claim: `callback-defined:${referenceKey(callback.reference)}`, status: required.status, reason: required.reason, reference: callback.reference, arguments: immutable });
    if (required.status !== 'established') check.fail(required.status, required.reason ?? 'Callback invocation condition is not established');
    const returned = admitted.invoke(immutable); check.obligations.push(...nativeObligations(returned));
    if (returned.status !== 'established') check.fail(returned.status, returned.reason ?? 'Callback did not establish its result');
    check.require(returned.value && !validateDimensionalDatum(returned.value, callback.resultType), 'Callback returned a malformed value or a different result descriptor', 'engine-failure');
    check.require(!(returned.obligations ?? []).some(o => o.status !== 'established'), 'Callback result carries an undischarged condition', 'engine-failure');
    return dimensionalFreeze(returned.value);
  });
}
export function makeDimensionalValues(space: DimensionalSpace, elementType: string, identity: unknown, read: DimensionalValues['read']): DimensionalValues {
  if (!isDimensionalObject(space) || !elementType) throw new Error('Values require an admitted exact space and element descriptor');
  return admitDimensionalObject({ tag: 'values', key: dimensionalDigest(['values', space.key, elementType, identity]), type: dimensionalType('Values', termKey(space.structure), elementType), space, elementType, read });
}
/** The key fixes the mathematical transformation whose observation theorem is checked. */
export function dimensionalTransformKey(kind: 'extend' | 'collapse' | 'reduce', value: DimensionalValues, target: DimensionalSpace, map: DimensionalMap, method: string): string {
  return `${kind}:${value.key}:${target.key}:${map.key}:${method}`;
}
function symbolicTransformation(transformation: string, target: DimensionalSpace, outputType: string, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    const selected = context.transformObservers?.[transformation];
    check.require(selected && validReference(selected.reference) && selected.transformation === transformation && selected.outputType === outputType && selected.consumerScopes.includes(context.native.scope), `Exact symbolic transformation has no admitted observation interface: ${transformation}`, 'unresolved');
    const observer = dimensionalFreeze(selected), claim = `transform-realisation:${transformation}:${referenceKey(observer.reference)}`;
    check.prove(claim);
    const result = makeDimensionalValues(target, outputType, ['symbolic-transformation', transformation, observer.reference], (c, ctx) => dimensionalOperation(ctx, (inner: DimensionalCheck) => {
      const current = ctx.transformObservers?.[transformation];
      inner.require(current && sameReference(current.reference, observer.reference) && current.transformation === transformation && current.outputType === outputType && current.consumerScopes.includes(ctx.native.scope), 'Symbolic transformation observation is unavailable in this exact revision and consumer scope', 'unresolved');
      inner.prove(claim); inner.take(observer.requires(c));
      const result = inner.take(observer.read(c)); inner.require(!validateDimensionalDatum(result, outputType), 'Symbolic observation result differs from its admitted element descriptor', 'engine-failure'); return dimensionalFreeze(result);
    }));
    observers.set(result, observer);
    return result;
  });
}
export function tabulateDimensionalValues(space: DimensionalSpace, elementType: string, entries: readonly { coordinate: CoordinateData; value: NativeValue }[], context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    const admitted = check.take(enumerateDimensionalSpace(space, context)), contents = new Map<string, NativeValue>();
    for (const entry of entries) {
      check.take(checkCoordinateMembership(space, entry.coordinate, context));
      const error = validateDimensionalDatum(entry.value, elementType); check.require(!error, error ?? 'Invalid dimensional element');
      const key = coordinateDataKey(entry.coordinate); check.require(!contents.has(key), 'Value table repeats a complete coordinate'); contents.set(key, dimensionalFreeze(entry.value));
    }
    check.require(contents.size === admitted.length && admitted.every(c => contents.has(coordinateDataKey(c.data))), 'Value table is not defined on exactly the admitted complete domain');
    const signature = [...contents].map(([key, value]) => [key, nativeDatumKey(value)]).sort(([a], [b]) => a.localeCompare(b));
    const table = makeDimensionalValues(space, elementType, ['table', signature], c => {
      const value = contents.get(coordinateDataKey(c.data));
      return value ? dimensionalEstablished(value) : dimensionalFailure('refuted', 'No element is defined at the requested complete coordinate');
    });
    materialised.set(table, contents);
    return rememberConstruction(table, 'table', [space]);
  });
}
export function at(value: DimensionalValues, atCoordinate: DimensionalCoordinate, context: DimensionalEnvironment): DimensionalResult<NativeValue> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(atCoordinate) && atCoordinate.tag === 'coordinate' && sameDimensionalSpace(value.space, atCoordinate.space), 'Coordinate does not belong to this value\'s exact space');
    check.take(checkCoordinateMembership(value.space, atCoordinate.data, context));
    check.obligations.push({ claim: `membership:${value.space.key}:${coordinateDataKey(atCoordinate.data)}`, status: 'established' });
    const result = check.take(value.read(atCoordinate, context)); const error = validateDimensionalDatum(result, value.elementType);
    check.require(!error, error ?? 'Dimensional read returned a malformed value', 'engine-failure'); return dimensionalFreeze(result);
  });
}
export function generate(space: DimensionalSpace, producer: Extract<NativeValue, { tag: 'callable' }>, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  producer = dimensionalFreeze(producer);
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(space) && space.tag === 'space', 'Generation requires an admitted exact space');
    check.require(producer.parameterTypes.length === 1 && producer.parameterTypes[0] === dimensionalType('Coordinate', termKey(space.structure)), 'Producer signature does not accept coordinates of the exact structure');
    const members = enumerateDimensionalSpace(space, context);
    if (members.status === 'established') {
      const entries = members.value!.map(c => ({ coordinate: c.data, value: check.take(invokeDimensionalCallback(producer, [bindDimensionalObject(c, context)], context)) }));
      return check.take(tabulateDimensionalValues(space, producer.resultType, entries, context));
    }
    if (members.status !== 'unresolved') check.take(members);
    check.prove(`callback-total:${referenceKey(producer.reference)}:${space.key}:${producer.resultType}`);
    return makeDimensionalValues(space, producer.resultType, ['generate', referenceKey(producer.reference)], (c, ctx) => invokeDimensionalCallback(producer, [bindDimensionalObject(c, ctx)], ctx));
  });
}
export function mapDimensionalValues(callback: Extract<NativeValue, { tag: 'callable' }>, value: DimensionalValues, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  callback = dimensionalFreeze(callback);
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values', 'Pointwise mapping requires an admitted dimensional value');
    check.require(callback.parameterTypes.length === 1 && callback.parameterTypes[0] === value.elementType, 'Pointwise callable has a different input descriptor');
    const members = enumerateDimensionalSpace(value.space, context);
    if (members.status === 'established') {
      const entries = members.value!.map(c => ({ coordinate: c.data, value: check.take(invokeDimensionalCallback(callback, [check.take(at(value, c, context))], context)) }));
      return check.take(tabulateDimensionalValues(value.space, callback.resultType, entries, context));
    }
    if (members.status !== 'unresolved') check.take(members);
    check.prove(`pointwise-total:${referenceKey(callback.reference)}:${value.key}`);
    return makeDimensionalValues(value.space, callback.resultType, ['map', value.key, referenceKey(callback.reference)], (c, ctx) => dimensionalOperation(ctx, (inner: DimensionalCheck) => inner.take(invokeDimensionalCallback(callback, [inner.take(at(value, c, ctx))], ctx))));
  });
}

export function makeCoordinateMap(category: DimensionalMap['category'], source: DimensionalSpace, target: DimensionalSpace, description: readonly CoordinatePair[] | Extract<NativeValue, { tag: 'callable' }>): DimensionalResult<DimensionalMap> {
  if (!isDimensionalObject(source) || !isDimensionalObject(target) || !['BackMap', 'Bijection', 'Embedding', 'Projection'].includes(category)) return dimensionalFailure('invalid', 'Coordinate map lacks its exact source and target descriptions');
  const backward = category === 'BackMap' || category === 'Bijection', from = backward ? target : source, to = backward ? source : target;
  const isTable = Array.isArray(description), table = isTable ? dimensionalFreeze(description as readonly CoordinatePair[]) : undefined;
  const callback = isTable ? undefined : description as Extract<NativeValue, { tag: 'callable' }>;
  if (callback && (callback.tag !== 'callable' || validateDimensionalDatum(callback) || callback.parameterTypes.length !== 1 || callback.parameterTypes[0] !== dimensionalType('Coordinate', termKey(from.structure)) || callback.resultType !== dimensionalType('Coordinate', termKey(to.structure)))) return dimensionalFailure('invalid', 'Map callback has the wrong direction or coordinate descriptors');
  if (table) {
    const mappings = new Map<string, string>();
    try { for (const pair of table) { const a = coordinateDataKey(pair.from), b = coordinateDataKey(pair.to); if (mappings.has(a) && mappings.get(a) !== b) return dimensionalFailure('refuted', 'Candidate map has multiple results for one coordinate'); mappings.set(a, b); } }
    catch { return dimensionalFailure('invalid', 'Malformed coordinate map table'); }
  }
  return dimensionalEstablished(admitDimensionalObject({ tag: 'coordinate-map', key: dimensionalDigest(['map', category, from.key, to.key, table?.map(p => [coordinateDataKey(p.from), coordinateDataKey(p.to)]).sort(), callback?.reference]), type: dimensionalType(category, termKey(backward ? target.structure : source.structure), termKey(backward ? source.structure : target.structure)), category, from, to, table, callback }));
}
export const backmap = (source: DimensionalSpace, target: DimensionalSpace, readSource: readonly CoordinatePair[] | Extract<NativeValue, { tag: 'callable' }>) => makeCoordinateMap('BackMap', source, target, readSource);
export function readCoordinateMap(map: DimensionalMap, argument: DimensionalCoordinate, context: DimensionalEnvironment): DimensionalResult<DimensionalCoordinate> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(map) && map.tag === 'coordinate-map' && sameDimensionalSpace(argument.space, map.from), 'Coordinate map input uses the wrong exact space or direction');
    check.take(checkCoordinateMembership(map.from, argument.data, context));
    if (map.table) {
      const candidates = map.table.filter(p => coordinateDataKey(p.from) === coordinateDataKey(argument.data));
      check.require(candidates.length > 0, 'Coordinate map has no image for an admitted input', 'refuted');
      check.require(candidates.every(p => coordinateDataKey(p.to) === coordinateDataKey(candidates[0].to)), 'Coordinate map is not single valued', 'refuted');
      return check.take(coordinate(map.to, candidates[0].to, context));
    }
    check.require(map.callback, 'Coordinate map has neither a relation table nor an admitted reader');
    const returned = check.take(invokeDimensionalCallback(map.callback, [bindDimensionalObject(argument, context)], context));
    const value = check.take(resolveDimensionalObject(returned, context));
    check.require(value.tag === 'coordinate' && sameDimensionalSpace(value.space, map.to), 'Coordinate map result is outside its exact target description', 'refuted');
    check.take(checkCoordinateMembership(map.to, value.data, context)); return value;
  });
}
export function checkCoordinateMap(map: DimensionalMap, required: { injective?: boolean; surjective?: boolean }, context: DimensionalEnvironment): DimensionalResult<readonly { from: DimensionalCoordinate; to: DimensionalCoordinate }[] | undefined> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(map) && map.tag === 'coordinate-map', 'Map checking requires an admitted map description');
    const source = enumerateDimensionalSpace(map.from, context);
    if (source.status !== 'established') {
      if (source.status !== 'unresolved') check.take(source);
      check.prove(`map-total:${map.key}`);
      if (required.injective) check.prove(`map-injective:${map.key}`);
      if (required.surjective) check.prove(`map-surjective:${map.key}`);
      return undefined;
    }
    const pairs = source.value!.map(from => ({ from, to: check.take(readCoordinateMap(map, from, context)) }));
    if (map.table) for (const p of map.table) { check.take(checkCoordinateMembership(map.from, p.from, context)); check.take(checkCoordinateMembership(map.to, p.to, context)); }
    if (required.injective) check.require(new Set(pairs.map(p => coordinateDataKey(p.to.data))).size === pairs.length, 'Coordinate map is not injective', 'refuted');
    if (required.surjective) {
      const target = enumerateDimensionalSpace(map.to, context);
      if (target.status === 'established') {
        const image = new Set(pairs.map(p => coordinateDataKey(p.to.data)));
        check.require(target.value!.every(c => image.has(coordinateDataKey(c.data))), 'Coordinate map is not surjective', 'refuted');
      } else if (target.status === 'unresolved') check.prove(`map-surjective:${map.key}`); else check.take(target);
    }
    return pairs;
  });
}
export function reindex(value: DimensionalValues, target: DimensionalSpace, map: DimensionalMap, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(target) && target.tag === 'space' && isDimensionalObject(map) && map.tag === 'coordinate-map', 'Reindex requires admitted values, target and map');
    check.require((map.category === 'BackMap' || map.category === 'Bijection') && sameDimensionalSpace(map.from, target) && sameDimensionalSpace(map.to, value.space), 'Reindex requires the exact backward target-to-source read map');
    const pairs = check.take(checkCoordinateMap(map, {}, context));
    if (pairs) {
      const entries = pairs.map(p => ({ coordinate: p.from.data, value: check.take(at(value, p.to, context)) }));
      return check.take(tabulateDimensionalValues(target, value.elementType, entries, context));
    }
    const reader = makeDimensionalValues(target, value.elementType, ['reindex', value.key, map.key], (c, ctx) => dimensionalOperation(ctx, (inner: DimensionalCheck) => inner.take(at(value, inner.take(readCoordinateMap(map, c, ctx)), ctx))));
    return rememberConstruction(reader, 'reindex', [value, target, map], map.callback && callbackIdentity(map.callback, context));
  });
}
export function reshape(value: DimensionalValues, target: DimensionalSpace, bijection: DimensionalMap, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(target) && target.tag === 'space' && isDimensionalObject(bijection) && bijection.tag === 'coordinate-map', 'Reshape requires admitted values, target and bijection');
    check.require(bijection.category === 'Bijection' && sameDimensionalSpace(bijection.from, target) && sameDimensionalSpace(bijection.to, value.space), 'Reshape requires a specified bijection in target-to-source read orientation');
    check.take(checkCoordinateMap(bijection, { injective: true, surjective: true }, context)); return check.take(reindex(value, target, bijection, context));
  });
}
export function slotPermutation(space: DimensionalSpace, order: readonly string[]): DimensionalResult<DimensionalPermutation> {
  if (!isDimensionalObject(space) || space.tag !== 'space') return dimensionalFailure('invalid', 'Permutation requires an admitted exact space');
  if (!space.occurrences || !coversNamesOnce(order, new Set(space.occurrences.map(s => s.role)))) return dimensionalFailure('invalid', 'Slot permutation must name every admitted occurrence exactly once');
  return dimensionalEstablished(admitDimensionalObject({ tag: 'permutation', key: dimensionalDigest(['permutation', space.key, order]), type: dimensionalType('Permutation', termKey(space.structure), termKey(dynamicStructure())), space, order: dimensionalFreeze(order) }));
}
export function reorder(value: DimensionalValues, permutation: DimensionalPermutation, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values', 'Reorder requires an admitted dimensional value');
    check.require(isDimensionalObject(permutation) && sameDimensionalSpace(value.space, permutation.space), 'Permutation belongs to a different exact space');
    const structure = dynamicStructure(), joint = makeJointDomain(structure, value.space.occurrences!.map(s => s.role), value.space.joint.candidates, ['reorder', value.space.joint.key, permutation.order], value.space.joint.contains, value.space.joint.candidateCoverage);
    const target = check.take(makeDimensionalSpace(structure, permutation.order.map(r => value.space.occurrences!.find(s => s.role === r)!), permutation.order, joint, ['reorder', value.space.key, permutation.order]));
    return makeDimensionalValues(target, value.elementType, ['reorder', value.key, permutation.key], (c, ctx) => dimensionalOperation(ctx, (inner: DimensionalCheck) => inner.take(at(value, inner.take(coordinate(value.space, c.data, ctx)), ctx))));
  });
}
export function restrict(value: DimensionalValues, selected: DimensionalJointDomain, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values', 'Restriction requires an admitted dimensional value');
    const target = check.take(subspace(value.space, selected, context));
    return makeDimensionalValues(target, value.elementType, ['restrict', value.key, selected.key], (c, ctx) => dimensionalOperation(ctx, (inner: DimensionalCheck) => inner.take(at(value, inner.take(coordinate(value.space, c.data, ctx)), ctx))));
  });
}
export function slice(value: DimensionalValues, slot: DimensionalSlot, component: CoordinateComponent, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  component = dimensionalFreeze(component);
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values', 'Slice requires an admitted dimensional value');
    check.require(isDimensionalObject(slot) && sameDimensionalSpace(slot.space, value.space) && value.space.occurrences, 'Slice requires a slot of this value\'s exact finite occurrence description');
    check.take(slot.occurrence.domain.contains(component, context));
    const role = slot.occurrence.role, structure = dynamicStructure(), occurrences = value.space.occurrences.filter(s => s.role !== role), presentation = value.space.presentation?.filter(r => r !== role);
    const restore = (raw: CoordinateData): CoordinateData => { if (raw.tag !== 'bindings') throw new Error('Slice fibre requires explicit bindings'); return rawBindings([...raw.entries, { role, component }]); };
    const candidates = value.space.joint.candidates?.filter(raw => raw.tag === 'bindings' && raw.entries.some(e => e.role === role && componentKey(e.component) === componentKey(component))).map(raw => rawBindings((raw as Extract<CoordinateData, { tag: 'bindings' }>).entries.filter(e => e.role !== role)));
    const joint = makeJointDomain(structure, occurrences.map(s => s.role), candidates, ['fibre', value.space.key, role, componentKey(component)], (raw, ctx) => checkCoordinateMembership(value.space, restore(raw), ctx), value.space.joint.candidateCoverage);
    const target = check.take(makeDimensionalSpace(structure, occurrences, presentation, joint, ['fibre', value.space.key, role, componentKey(component)]));
    return makeDimensionalValues(target, value.elementType, ['slice', value.key, slot.key, componentKey(component)], (c, ctx) => dimensionalOperation(ctx, (inner: DimensionalCheck) => inner.take(at(value, inner.take(coordinate(value.space, restore(c.data), ctx)), ctx))));
  });
}
export function broadcast(value: DimensionalValues, extra: DimensionalSpace, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(extra) && extra.tag === 'space', 'Broadcast requires admitted source values and an explicit extra space');
    const target = check.take(product(value.space, extra, context));
    return makeDimensionalValues(target, value.elementType, ['broadcast', value.key, extra.key], (c, ctx) => dimensionalOperation(ctx, (inner: DimensionalCheck) => {
      const pair = splitProductCoordinate(c.data, value.space, extra); inner.require(pair, 'Broadcast coordinate has no source and extra components');
      return inner.take(at(value, inner.take(coordinate(value.space, pair.left, ctx)), ctx));
    }));
  });
}
export function lift(value: DimensionalValues, extra: DimensionalSpace, rule: Extract<NativeValue, { tag: 'callable' }>, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  rule = dimensionalFreeze(rule);
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(extra) && extra.tag === 'space', 'Lift requires admitted source values and an explicit extra space');
    check.require(rule.parameterTypes.join('\0') === [dimensionalType('Coordinate', termKey(value.space.structure)), value.elementType, dimensionalType('Coordinate', termKey(extra.structure))].join('\0'), 'Lift rule does not accept the exact source coordinate, element and extra coordinate descriptors');
    const target = check.take(product(value.space, extra, context));
    const read = (c: DimensionalCoordinate, ctx: DimensionalEnvironment) => dimensionalOperation(ctx, (inner: DimensionalCheck) => {
      const pair = splitProductCoordinate(c.data, value.space, extra); inner.require(pair, 'Lift requires the complete product coordinate');
      const q = inner.take(coordinate(value.space, pair.left, ctx)), e = inner.take(coordinate(extra, pair.right, ctx));
      return inner.take(invokeDimensionalCallback(rule, [bindDimensionalObject(q, ctx), inner.take(at(value, q, ctx)), bindDimensionalObject(e, ctx)], ctx));
    });
    const members = enumerateDimensionalSpace(target, context);
    if (members.status === 'established') return check.take(tabulateDimensionalValues(target, rule.resultType, members.value!.map(c => ({ coordinate: c.data, value: check.take(read(c, context)) })), context));
    if (members.status !== 'unresolved') check.take(members);
    check.prove(`lift-total:${referenceKey(rule.reference)}:${value.key}:${extra.key}`);
    return makeDimensionalValues(target, rule.resultType, ['lift', value.key, extra.key, rule.reference], read);
  });
}
export function extend(value: DimensionalValues, target: DimensionalSpace, embedding: DimensionalMap, initialiser: Extract<NativeValue, { tag: 'callable' }>, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  initialiser = dimensionalFreeze(initialiser);
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(target) && target.tag === 'space' && isDimensionalObject(embedding) && embedding.tag === 'coordinate-map', 'Extension requires admitted values, target and embedding');
    check.require(embedding.category === 'Embedding' && sameDimensionalSpace(embedding.from, value.space) && sameDimensionalSpace(embedding.to, target), 'Extension requires a forward embedding of this exact source into its target');
    check.require(initialiser.parameterTypes.length === 1 && initialiser.parameterTypes[0] === dimensionalType('Coordinate', termKey(target.structure)) && initialiser.resultType === value.elementType, 'Extension initialiser has a different coordinate or result descriptor');
    const pairs = check.take(checkCoordinateMap(embedding, { injective: true }, context));
    const members = enumerateDimensionalSpace(target, context);
    if (pairs && members.status === 'established') {
      const image = new Map(pairs.map(p => [coordinateDataKey(p.to.data), p.from]));
      const entries = members.value!.map(c => {
        const source = image.get(coordinateDataKey(c.data));
        return { coordinate: c.data, value: source ? check.take(at(value, source, context)) : check.take(invokeDimensionalCallback(initialiser, [bindDimensionalObject(c, context)], context)) };
      });
      return check.take(tabulateDimensionalValues(target, value.elementType, entries, context));
    }
    if (members.status !== 'established' && members.status !== 'unresolved') check.take(members);
    // The observation theorem covers exact image membership, preservation and
    // the retained initialiser on its complement. Injection alone is insufficient.
    return check.take(symbolicTransformation(dimensionalTransformKey('extend', value, target, embedding, referenceKey(initialiser.reference)), target, value.elementType, context));
  });
}
function compareDimensionalElements(a: NativeValue, b: NativeValue, equality: NativeReference | undefined, context: DimensionalEnvironment): DimensionalResult<void> {
  if (nativeValueType(a) !== nativeValueType(b)) return dimensionalFailure('invalid', 'Fibre values have different element descriptors');
  const primitive = ['boolean', 'unit', 'scalar', 'text', 'byte', 'bytes', 'integer', 'natural', 'rational', 'ordering'];
  if (!equality && primitive.includes(a.tag) && a.tag === b.tag) return nativeDatumKey(a) === nativeDatumKey(b) ? dimensionalEstablished() : dimensionalFailure('refuted', 'Fibre values are unequal');
  if (!equality) return dimensionalFailure('unresolved', 'Fibre constancy requires the element type\'s admitted equality interface');
  const admitted = context.native.equalities?.[equality.origin];
  if (!admitted || !sameReference(admitted.laws.reference, equality) || admitted.laws.reference.type !== nativeValueType(a) || !admitted.laws.substitution || !admitted.consumerScopes.includes(context.native.scope)) return dimensionalFailure('unresolved', 'Element equality lacks exact admitted laws and consumer scope');
  if (!admitted.compare) return dimensionalFailure('unresolved', 'Element equality has no admitted observation procedure');
  try {
    const result = admitted.compare(dimensionalFreeze(a), dimensionalFreeze(b));
    if (result.status !== 'established') return dimensionalFailure(result.status, result.reason ?? 'Element equality is not established');
    if (typeof result.value !== 'boolean') return dimensionalFailure('engine-failure', 'Equality did not return a Boolean');
    return result.value ? dimensionalEstablished() : dimensionalFailure('refuted', 'Fibre values are unequal');
  } catch (error) { return dimensionalFailure('engine-failure', String(error)); }
}
export function collapse(value: DimensionalValues, projection: DimensionalMap, context: DimensionalEnvironment, equality?: NativeReference): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(projection) && projection.tag === 'coordinate-map', 'Collapse requires admitted values and projection');
    check.require(projection.category === 'Projection' && sameDimensionalSpace(projection.from, value.space), 'Collapse requires a forward projection from the exact value space');
    const pairs = check.take(checkCoordinateMap(projection, { surjective: true }, context));
    if (!pairs) {
      check.prove(`fibre-constant:${value.key}:${projection.key}`);
      return check.take(symbolicTransformation(dimensionalTransformKey('collapse', value, projection.to, projection, equality ? referenceKey(equality) : value.elementType), projection.to, value.elementType, context));
    }
    const fibres = new Map<string, { coordinate: CoordinateData; values: NativeValue[] }>();
    for (const pair of pairs) {
      const key = coordinateDataKey(pair.to.data), item = fibres.get(key) ?? { coordinate: pair.to.data, values: [] };
      item.values.push(check.take(at(value, pair.from, context))); fibres.set(key, item);
    }
    const entries = [...fibres.values()].map(f => {
      for (let i = 1; i < f.values.length; i++) check.take(compareDimensionalElements(f.values[0], f.values[i], equality, context));
      return { coordinate: f.coordinate, value: f.values[0] };
    });
    const output = tabulateDimensionalValues(projection.to, value.elementType, entries, context);
    if (output.status !== 'unresolved') return check.take(output);
    const content = new Map(entries.map(e => [coordinateDataKey(e.coordinate), e.value]));
    const captured = makeDimensionalValues(projection.to, value.elementType, ['collapse', value.key, projection.key, entries.map(e => [coordinateDataKey(e.coordinate), nativeDatumKey(e.value)])], c => {
      const element = content.get(coordinateDataKey(c.data)); return element ? dimensionalEstablished(element) : dimensionalFailure('contradictory', 'A surjectivity premise conflicts with the observed target coordinate');
    });
    materialised.set(captured, content);
    return rememberConstruction(captured, 'collapse', [value, projection], dimensionalFreeze(equality));
  });
}
export function admittedReducer(input: Omit<DimensionalReducer, 'tag' | 'key' | 'type'>): DimensionalResult<DimensionalReducer> {
  if (!validReference(input.reference) || !isDimensionalObject(input.source) || !isDimensionalObject(input.target) || !input.inputType || !input.outputType || !input.grouping || !input.completion || !['explicit', 'unordered'].includes(input.ordering) || !['reject', 'defined'].includes(input.empty) || input.ordering === 'explicit' && !input.order || typeof input.requires !== 'function' || typeof input.combine !== 'function') return dimensionalFailure('invalid', 'Reducer lacks an exact source/target, element, fibre, ordering, grouping, empty or completion contract');
  return dimensionalEstablished(admitDimensionalObject({ ...input, tag: 'reducer', key: dimensionalDigest(['reducer', referenceKey(input.reference), input.source.key, input.target.key, input.inputType, input.outputType, input.ordering, input.grouping, input.completion, input.empty]), type: dimensionalType('Reducer', termKey(input.source.structure), termKey(input.target.structure), input.inputType, input.outputType) }));
}
export function reduce(value: DimensionalValues, projection: DimensionalMap, reducer: DimensionalReducer, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(projection) && projection.tag === 'coordinate-map' && isDimensionalObject(reducer) && reducer.tag === 'reducer', 'Reduction requires admitted values, projection and complete reducer interface');
    check.require(projection.category === 'Projection' && sameDimensionalSpace(projection.from, value.space) && sameDimensionalSpace(reducer.source, value.space) && sameDimensionalSpace(reducer.target, projection.to) && reducer.inputType === value.elementType && reducer.consumerScopes.includes(context.native.scope), 'Reducer or projection differs from its admitted exact contract and consumer scope');
    const pairs = check.take(checkCoordinateMap(projection, {}, context));
    const targetMembers = enumerateDimensionalSpace(projection.to, context);
    if (targetMembers.status !== 'established' && targetMembers.status !== 'unresolved') check.take(targetMembers);
    if (!pairs || targetMembers.status === 'unresolved') return check.take(symbolicTransformation(dimensionalTransformKey('reduce', value, projection.to, projection, reducer.key), projection.to, reducer.outputType, context));
    const members = check.take(targetMembers);
    const entries = members.map(target => {
      let fibre = pairs.filter(p => coordinateDataKey(p.to.data) === coordinateDataKey(target.data)).map(p => p.from);
      if (!fibre.length && reducer.empty === 'reject') check.fail('refuted', 'Reducer contract excludes an empty fibre');
      if (reducer.ordering === 'explicit') {
        const ordered = [...reducer.order!(dimensionalFreeze(fibre))], expected = fibre.map(c => c.key).sort();
        check.require(ordered.length === fibre.length && ordered.map(c => c.key).sort().every((k, i) => k === expected[i]), 'Reducer ordering changed the complete fibre', 'engine-failure'); fibre = ordered;
      }
      const values = dimensionalFreeze(fibre.map(c => check.take(at(value, c, context))));
      check.take(reducer.requires(target, dimensionalFreeze(fibre), values));
      const result = check.take(reducer.combine(target, dimensionalFreeze(fibre), values));
      check.require(!validateDimensionalDatum(result, reducer.outputType), 'Reducer returned a value outside its exact output descriptor', 'engine-failure');
      return { coordinate: target.data, value: result };
    });
    return check.take(tabulateDimensionalValues(projection.to, reducer.outputType, entries, context));
  });
}
export function admittedInterpolation(input: Omit<DimensionalInterpolation, 'tag' | 'key' | 'type'>): DimensionalResult<DimensionalInterpolation> {
  if (!validReference(input.reference) || !isDimensionalObject(input.source) || !isDimensionalObject(input.target) || !input.inputType || !input.outputType || ![input.sampling, input.geometry, input.boundary, input.synthesis].every(Boolean) || typeof input.requires !== 'function' || typeof input.evaluate !== 'function') return dimensionalFailure('invalid', 'Interpolation lacks its exact sampling, geometry, boundary or synthesis contract');
  return dimensionalEstablished(admitDimensionalObject({ ...input, tag: 'interpolation', key: dimensionalDigest(['interpolation', input.reference, input.source.key, input.target.key, input.inputType, input.outputType, input.sampling, input.geometry, input.boundary, input.synthesis]), type: dimensionalType('Interpolation', termKey(input.source.structure), termKey(input.target.structure), input.inputType, input.outputType) }));
}
export function interpolate(value: DimensionalValues, target: DimensionalSpace, method: DimensionalInterpolation, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(target) && target.tag === 'space', 'Interpolation requires admitted source values and exact target space');
    check.require(isDimensionalObject(method) && sameDimensionalSpace(method.source, value.space) && sameDimensionalSpace(method.target, target) && method.inputType === value.elementType && method.consumerScopes.includes(context.native.scope), 'Interpolation method differs from its exact source, target, element or scope contract');
    const read = (c: DimensionalCoordinate, ctx: DimensionalEnvironment) => dimensionalOperation(ctx, (inner: DimensionalCheck) => {
      inner.require(method.consumerScopes.includes(ctx.native.scope), 'Interpolation method is unavailable in the consuming scope', 'unresolved');
      inner.take(method.requires(c)); const result = inner.take(method.evaluate(c, source => at(value, source, ctx)));
      inner.require(!validateDimensionalDatum(result, method.outputType), 'Interpolation result differs from its output descriptor', 'engine-failure'); return result;
    });
    const members = enumerateDimensionalSpace(target, context);
    if (members.status === 'established') return check.take(tabulateDimensionalValues(target, method.outputType, members.value!.map(c => ({ coordinate: c.data, value: check.take(read(c, context)) })), context));
    if (members.status !== 'unresolved') check.take(members);
    check.prove(`interpolation-total:${method.key}:${value.key}`);
    return makeDimensionalValues(target, method.outputType, ['interpolate', value.key, method.key], read);
  });
}
export function domainPolicy(name: DimensionalPolicy['name']): DimensionalResult<DimensionalPolicy> {
  return ['Exact', 'Inner', 'Outer', 'Left', 'Right'].includes(name) ? dimensionalEstablished(admitDimensionalObject({ tag: 'domain-policy', key: dimensionalDigest(['policy', name]), type: dimensionalType('DomainPolicy'), name })) : dimensionalFailure('invalid', 'Unknown dimensional domain policy');
}

/** Preparation contains no AxisReference and cannot publish a nominal identity. */
export type FreshAxisProposal = { contribution: NativeReference; description: DimensionalAxisDescription; effect: string };
export function prepareFreshAxis(description: DimensionalAxisDescription, contribution: NativeReference): DimensionalResult<FreshAxisProposal> {
  if (!isDimensionalObject(description) || description.tag !== 'axis-description' || !validReference(contribution)) return dimensionalFailure('invalid', 'Axis creation requires a formed description and identified contribution');
  return dimensionalEstablished(dimensionalFreeze({ contribution, description, effect: standardOrigin('Dimensions', 'IdentityCreation') }));
}

export type DimensionalSourceRequirement = { interface: string; clause: string; role: string; classification: 'static-required' | 'runtime-checkable' };
const dimensionalRequirementRoles: Readonly<Record<string, readonly string[]>> = {
  axisDescription: ['formed-coordinate-domain'], identified: ['established-axis', 'applicable-coordinate-domain'], positional: ['ordered-domain-bijection'], scalarSpace: [], product: ['complete-joint-product'], subspace: ['joint-domain-subset'],
  generate: ['pure-producer', 'complete-domain-definedness', 'element-result'], spaceOf: ['exact-value-description'], slots: ['admitted-occurrence-observation'], domain: ['complete-joint-domain'], axisOf: ['identified-occurrence'], coordinateDomain: ['hidden-coordinate-type-witness'],
  coordinate: ['complete-occurrence-assignment', 'component-types', 'joint-membership'], at: ['exact-space', 'joint-membership', 'defined-read'], backmap: ['read-orientation', 'typed-coordinate-map'], reindex: ['exact-map-spaces', 'total-single-valued-read-map', 'defined-source-read'],
  reorder: ['complete-slot-permutation', 'joint-domain-transport'], restrict: ['joint-domain-subset'], slice: ['exact-slot', 'component-membership', 'complete-joint-fibre'], reshape: ['specified-complete-domain-bijection', 'read-orientation'], broadcast: ['explicit-extra-space', 'complete-joint-product'],
  lift: ['pure-rule', 'complete-product-definedness'], extend: ['exact-forward-embedding', 'injectivity', 'image-membership', 'complement-initialisation'], collapse: ['exact-forward-projection', 'surjectivity', 'fibre-constancy'], reduce: ['exact-forward-projection', 'empty-fibre-contract', 'fibre-ordering', 'fibre-grouping', 'completion'],
  interpolate: ['sampling-contract', 'geometry-contract', 'boundary-contract', 'synthesis-contract'], map: ['pure-element-callable', 'pointwise-definedness'], align: ['unique-correspondence', 'exact-domain-policy', 'tagged-presence'], fill: ['established-presence', 'absent-provider-definedness'], freshAxis: ['operation-context', 'complete-commitment', 'freshness'],
};
export function dimensionalSourceRequirements(name: string): readonly DimensionalSourceRequirement[] {
  return (dimensionalRequirementRoles[name] ?? []).map(role => ({ interface: name, clause: ['align', 'fill'].includes(name) ? '6.7' : name === 'freshAxis' ? '5.8.2' : 'J.5', role, classification: ['joint-membership', 'component-membership', 'unique-correspondence'].includes(role) ? 'runtime-checkable' : 'static-required' }));
}
export function dimensionalResultToNative(result: DimensionalResult<NativeValue>): NativeEvaluation {
  const status = result.status === 'established' || result.status === 'refuted' || result.status === 'unresolved' || result.status === 'engine-failure' ? result.status : 'refuted';
  const obligations: NativeObligation[] = result.obligations.map(o => ({ origin: o.reference?.origin ?? `dimension:${o.claim}`, revision: o.reference?.revision ?? '1', scope: o.reference?.scope ?? 'dimensional-judgement', arguments: o.arguments ?? [], observation: 'complete', kind: 'callback', status: o.status === 'established' || o.status === 'refuted' || o.status === 'unresolved' || o.status === 'engine-failure' ? o.status : 'refuted', reason: o.reason }));
  return { status, value: status === 'established' ? result.value : undefined, reason: result.reason, category: status === 'established' ? undefined : result.status === 'invalid' || result.status === 'ambiguous' || result.status === 'contradictory' ? 'invalidity' : status === 'refuted' ? 'refutation' : status === 'engine-failure' ? 'engine-failure' : 'unsupported', obligations, usedInterfaces: [] };
}
export function evaluateDimensionalIndex(value: NativeValue, components: readonly NativeValue[], context: DimensionalEnvironment): NativeEvaluation {
  return dimensionalResultToNative(dimensionalOperation(context, (check: DimensionalCheck) => {
    const object = check.take(resolveDimensionalObject(value, context)); check.require(object.tag === 'values', 'Indexed object is not an admitted dimensional value');
    const supplied = components.map(c => {
      if (c.tag === 'opaque' && context.values[c.origin]?.value.tag === 'coordinate-component') {
        const object = check.take(resolveDimensionalObject(c, context)); check.require(object.tag === 'coordinate-component', 'Opaque coordinate component has a different witness'); return object.component;
      }
      return c;
    });
    return check.take(at(object, check.take(coordinateFromList(object.space, supplied, context)), context));
  }));
}
/** A complete value observation checks every admitted finite element before success. */
export function observeDimensionalValue(value: NativeValue, observation: string, context: DimensionalEnvironment): NativeEvaluation {
  return dimensionalResultToNative(dimensionalOperation(context, (check: DimensionalCheck) => {
    const object = check.take(resolveDimensionalObject(value, context));
    if (observation === 'descriptor' || observation === 'shape' || observation === 'domain' || observation === 'slots') return value;
    check.require(observation === 'complete' || observation === 'value', `No admitted dimensional observation contract for ${observation}`, 'unresolved');
    const observeElement = (element: NativeValue, claim: string) => {
      if (!context.native.observeValue) return;
      const observed = context.native.observeValue(element, 'complete');
      check.require(observed && ['established', 'refuted', 'unresolved', 'engine-failure'].includes(observed.status), 'Element observation returned a malformed judgement', 'engine-failure');
      check.obligations.push({ claim, status: observed.status, reason: observed.reason });
      if (observed.status !== 'established') check.fail(observed.status, observed.reason ?? 'Complete dimensional element observation is not established');
    };
    if (object.tag === 'values') {
      const members = enumerateDimensionalSpace(object.space, context);
      if (members.status === 'established') for (const c of members.value!) {
        const element = check.take(at(object, c, context));
        observeElement(element, `element-observation:${object.key}:${c.key}:complete`);
      }
      else if (members.status === 'unresolved') check.prove(`values-complete:${object.key}`);
      else check.take(members);
    } else if (object.tag === 'aligned-side' || object.tag === 'alignment') {
      const members = enumerateDimensionalSpace(object.space, context);
      if (members.status === 'established') for (const c of members.value!) {
        for (const side of object.tag === 'aligned-side' ? [object] : [object.left, object.right]) {
          const presence = check.take(alignedPresence(side, c, context));
          if (presence.tag === 'Present') observeElement(presence.value, `element-observation:${side.key}:${c.key}:complete`);
        }
      } else if (members.status === 'unresolved') check.prove(`alignment-complete:${object.key}`); else check.take(members);
    } else if (object.tag === 'coordinate') check.take(checkCoordinateMembership(object.space, object.data, context));
    else if (object.tag === 'coordinate-map') check.take(checkCoordinateMap(object, { injective: object.category === 'Embedding' || object.category === 'Bijection', surjective: object.category === 'Bijection' }, context));
    return value;
  }));
}
function callbackIdentity(callback: Extract<NativeValue, { tag: 'callable' }>, context: DimensionalEnvironment) {
  const registered = context.native.callbacks?.[callback.reference.origin];
  return dimensionalFreeze({ callback, requires: registered?.requires, invoke: registered?.invoke });
}
export function evaluateDimensionalInterface(origin: string, args: readonly NativeValue[], context: DimensionalEnvironment): NativeEvaluation | undefined {
  const prefix = standardOrigin('Dimensions', ''), name = origin.startsWith(prefix) ? origin.slice(prefix.length) : undefined;
  if (name === undefined || !(name in dimensionalRequirementRoles) && !name.startsWith('DomainPolicy::')) return undefined;
  const result = dimensionalOperation(context, (check: DimensionalCheck) => {
    const authority = nativeInterfaceAuthority(name.startsWith('DomainPolicy::') || name === 'freshAxis' ? standardOrigin('Dimensions', 'scalarSpace') : origin, context.native.environment);
    check.require(typeof authority !== 'string', typeof authority === 'string' ? authority : 'Missing dimensional dependency', 'unresolved');
    const arities: Record<string, number> = { axisDescription: 1, identified: 2, positional: 1, scalarSpace: 0, product: 2, subspace: 2, generate: 2, spaceOf: 1, slots: 1, domain: 1, axisOf: 1, coordinateDomain: 1, coordinate: 2, at: 2, backmap: 3, reindex: 3, reorder: 2, restrict: 2, slice: 3, reshape: 3, broadcast: 2, lift: 3, extend: 4, collapse: 2, reduce: 3, interpolate: 3, map: 2, align: 4, fill: 2, freshAxis: 1 };
    check.require(args.length === (name.startsWith('DomainPolicy::') ? 0 : arities[name]), 'Dimensional interface has the wrong number of arguments');
    const inputs: DimensionalObject[] = [], callbacks: ReturnType<typeof callbackIdentity>[] = [];
    const object = <K extends DimensionalObject['tag']>(i: number, tag: K): Extract<DimensionalObject, { tag: K }> => {
      const value = check.take(resolveDimensionalObject(args[i], context)); check.require(value.tag === tag, `Dimensional argument ${i + 1} requires ${tag}`); inputs.push(value);
      if (value.tag === 'coordinate-map' && value.callback) callbacks.push(callbackIdentity(value.callback, context));
      return value as Extract<DimensionalObject, { tag: K }>;
    };
    const callback = (i: number): Extract<NativeValue, { tag: 'callable' }> => { check.require(args[i]?.tag === 'callable', 'Dimensional argument requires a retained pure callable'); const retained = args[i] as Extract<NativeValue, { tag: 'callable' }>; callbacks.push(callbackIdentity(retained, context)); return retained; };
    let value: DimensionalObject;
    if (name.startsWith('DomainPolicy::')) value = check.take(domainPolicy(name.slice('DomainPolicy::'.length) as DimensionalPolicy['name']));
    else switch (name) {
      case 'axisDescription': value = check.take(axisDescription(object(0, 'dimension-domain'))); break;
      case 'identified': value = check.take(identified(object(0, 'axis-reference'), object(1, 'dimension-domain'))); break;
      case 'positional': value = check.take(positional(object(0, 'dimension-domain'))); break;
      case 'scalarSpace': value = scalarSpace(); break;
      case 'product': value = check.take(product(object(0, 'space'), object(1, 'space'), context)); break;
      case 'subspace': value = check.take(subspace(object(0, 'space'), object(1, 'joint-domain'), context)); break;
      case 'generate': value = check.take(generate(object(0, 'space'), callback(1), context)); break;
      case 'spaceOf': value = object(0, 'values').space; break;
      case 'slots': value = slots(object(0, 'space')); break;
      case 'domain': value = object(0, 'space').joint; break;
      case 'axisOf': value = check.take(axisOf(object(0, 'slot'))); break;
      case 'coordinateDomain': value = coordinateDomain(object(0, 'slot')); break;
      case 'coordinate': {
        const space = object(0, 'space'), bindings = object(1, 'coordinate-bindings'); check.require(termKey(bindings.structure) === termKey(space.structure), 'Coordinate bindings use another structure witness'); value = check.take(coordinate(space, bindings.data, context)); break;
      }
      case 'at': return check.take(at(object(0, 'values'), object(1, 'coordinate'), context));
      case 'backmap': value = check.take(backmap(object(0, 'space'), object(1, 'space'), callback(2))); break;
      case 'reindex': value = check.take(reindex(object(0, 'values'), object(1, 'space'), object(2, 'coordinate-map'), context)); break;
      case 'reorder': value = check.take(reorder(object(0, 'values'), object(1, 'permutation'), context)); break;
      case 'restrict': value = check.take(restrict(object(0, 'values'), object(1, 'joint-domain'), context)); break;
      case 'slice': value = check.take(slice(object(0, 'values'), object(1, 'slot'), object(2, 'coordinate-component').component, context)); break;
      case 'reshape': value = check.take(reshape(object(0, 'values'), object(1, 'space'), object(2, 'coordinate-map'), context)); break;
      case 'broadcast': value = check.take(broadcast(object(0, 'values'), object(1, 'space'), context)); break;
      case 'lift': value = check.take(lift(object(0, 'values'), object(1, 'space'), callback(2), context)); break;
      case 'extend': value = check.take(extend(object(0, 'values'), object(1, 'space'), object(2, 'coordinate-map'), callback(3), context)); break;
      case 'collapse': value = check.take(collapse(object(0, 'values'), object(1, 'coordinate-map'), context)); break;
      case 'reduce': value = check.take(reduce(object(0, 'values'), object(1, 'coordinate-map'), object(2, 'reducer'), context)); break;
      case 'interpolate': value = check.take(interpolate(object(0, 'values'), object(1, 'space'), object(2, 'interpolation'), context)); break;
      case 'map': value = check.take(mapDimensionalValues(callback(0), object(1, 'values'), context)); break;
      case 'align': value = check.take(alignDimensions(object(0, 'values'), object(1, 'values'), object(2, 'correspondence'), object(3, 'domain-policy'), context)); break;
      case 'fill': value = check.take(fillAlignedSide(object(0, 'aligned-side'), callback(1), context)); break;
      case 'freshAxis': object(0, 'axis-description'); return check.fail('unresolved', 'Fresh axis publication requires the complete semantic commitment of Task 10');
      default: check.fail('invalid', 'Unknown dimensional interface');
    }
    if (value.tag === 'values' || value.tag === 'alignment') rememberConstruction(value, name, inputs, callbacks);
    return bindDimensionalObject(value, context);
  });
  const native = dimensionalResultToNative(result); native.usedInterfaces = [{ origin, revision: '0.32.1', scope: 'pollyaxis:Dimensions' }]; return native;
}
