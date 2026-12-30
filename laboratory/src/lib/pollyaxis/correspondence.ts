/** Occurrence matching, complete joint coverage and tagged absence: §6.7. */
import { type NativeValue, type NativeReference } from './interfaces.ts';
import { termKey } from './types.ts';
import {
  admitDimensionalObject, at, bindDimensionalObject, checkCoordinateMembership,
  componentBindings, componentKey, coordinate, coordinateComponents,
  coordinateDataKey, dimensionalDigest, dimensionalEstablished, dimensionalFailure,
  dimensionalFreeze, dimensionalOperation, dimensionalType, dynamicStructure,
  enumerateDimensionalSpace, invokeDimensionalCallback, isDimensionalObject,
  makeDimensionalSpace, makeDimensionalValues, makeFiniteDomain, makeJointDomain,
  referenceKey, sameDimensionalSpace,
  tabulateDimensionalValues, validateDimensionalDatum,
  type CoordinateComponent, type CoordinateData, type DimensionBase, type DimensionSlot,
  type DimensionalCheck, type DimensionalCoordinate, type DimensionalDomain,
  type DimensionalEnvironment, type DimensionalPolicy, type DimensionalResult,
  type DimensionalSpace, type DimensionalStatus, type DimensionalValues,
} from './dimensions.ts';

export type OccurrencePair = {
  left: string; right: string; mode: 'identity' | 'position' | 'explicit';
  coordinates?: readonly { left: CoordinateComponent; right: CoordinateComponent }[];
};
export type PairingEvidence = { left: string; right: string; status: 'established' | 'refuted' | 'unresolved'; reason?: string };
export type CorrespondenceRequest = {
  kind: 'identity-exact' | 'positional-exact' | 'explicit'; policy?: DimensionalPolicy['name'];
  pairs?: readonly OccurrencePair[]; evidence?: readonly PairingEvidence[]; maxCandidates?: number;
};
export type CorrespondenceCandidate = { pairs: readonly OccurrencePair[]; status: DimensionalStatus; reason?: string; key: string };
export type CorrespondenceResolution = DimensionalResult<DimensionalCorrespondence> & { candidates: CorrespondenceCandidate[] };
export type DimensionalCorrespondence = DimensionBase & {
  tag: 'correspondence'; left: DimensionalSpace; right: DimensionalSpace;
  pairs: readonly OccurrencePair[]; contract: CorrespondenceRequest['kind'];
  commonOccurrences: readonly DimensionSlot[]; presentation?: readonly string[];
  rightToLeft: (raw: CoordinateData) => DimensionalResult<CoordinateData>;
  leftToRight: (raw: CoordinateData) => DimensionalResult<CoordinateData>;
};
export type DimensionalPresence = { tag: 'Present'; value: NativeValue } | { tag: 'Absent' };
export type DimensionalAlignedSide = DimensionBase & {
  tag: 'aligned-side'; space: DimensionalSpace; source: DimensionalValues; elementType: string;
  correspondence: DimensionalCorrespondence; side: 'left' | 'right';
};
export type DimensionalAlignment = DimensionBase & {
  tag: 'alignment'; space: DimensionalSpace; correspondence: DimensionalCorrespondence;
  policy: DimensionalPolicy['name']; left: DimensionalAlignedSide; right: DimensionalAlignedSide;
};

const sameInterpretation = (a: DimensionalDomain, b: DimensionalDomain) => a.elementType === b.elementType && referenceKey(a.interpretation) === referenceKey(b.interpretation);
const sameAxis = (a: DimensionSlot, b: DimensionSlot) => !!a.axis && !!b.axis && a.axis.key === b.axis.key;
function evidenceFor(left: string, right: string, request: CorrespondenceRequest): DimensionalResult<void> {
  const entries = request.evidence?.filter(e => e.left === left && e.right === right) ?? [];
  if (entries.some(e => e.status === 'established') && entries.some(e => e.status === 'refuted')) return dimensionalFailure('contradictory', 'The same occurrence pairing has contradictory evidence');
  if (entries.some(e => e.status === 'refuted')) return dimensionalFailure('refuted', entries.find(e => e.status === 'refuted')?.reason ?? 'Occurrence pairing is excluded');
  if (entries.length && !entries.some(e => e.status === 'established')) return dimensionalFailure('unresolved', entries[0].reason ?? 'Occurrence pairing evidence remains unresolved');
  return dimensionalEstablished();
}
function coordinateTable(pair: OccurrencePair, left: DimensionSlot, right: DimensionSlot, context: DimensionalEnvironment): DimensionalResult<readonly { left: CoordinateComponent; right: CoordinateComponent }[] | undefined> {
  if (pair.mode === 'identity') {
    if (!sameAxis(left, right)) return dimensionalFailure('refuted', 'Identity correspondence requires the same established nominal axis');
    if (!sameInterpretation(left.domain, right.domain)) return dimensionalFailure('unresolved', 'Identity pairing requires an established common coordinate interpretation or explicit conversion');
    return dimensionalEstablished();
  }
  if (pair.mode === 'position') {
    if (!left.positional || !right.positional || !left.domain.order || !right.domain.order || !left.domain.elements || !right.domain.elements) return dimensionalFailure('refuted', 'Positional pairing requires both admitted finite enumerations');
    if (left.domain.order.length !== right.domain.order.length) return dimensionalFailure('refuted', 'Positional pairing has unequal extents and does not broadcast');
    return dimensionalEstablished(left.domain.order.map((key, i) => ({ left: left.domain.elements!.find(c => c.key === key)!, right: right.domain.elements!.find(c => c.key === right.domain.order![i])! })));
  }
  if (!pair.coordinates) return dimensionalFailure('unresolved', 'Explicit pairing requires its coordinate conversion contract');
  const table = pair.coordinates;
  if (!Array.isArray(table) || table.some(p => !p || !p.left || !p.right || typeof p.left.key !== 'string' || typeof p.right.key !== 'string' || !p.left.key || !p.right.key || !p.left.value || !p.right.value || validateDimensionalDatum(p.left.value, left.domain.elementType) || validateDimensionalDatum(p.right.value, right.domain.elementType))) return dimensionalFailure('invalid', 'Explicit coordinate conversion has malformed entries or mismatched hidden type witnesses');
  if (new Set(table.map(p => componentKey(p.left))).size !== table.length || new Set(table.map(p => componentKey(p.right))).size !== table.length) return dimensionalFailure('refuted', 'An exact coordinate conversion must be single valued in both directions');
  if (left.domain.elements && left.domain.elements.some(c => !table.some(p => componentKey(p.left) === componentKey(c))) || right.domain.elements && right.domain.elements.some(c => !table.some(p => componentKey(p.right) === componentKey(c)))) return dimensionalFailure('refuted', 'Exact conversion does not cover the complete component domains');
  if (!left.domain.elements || !right.domain.elements) return dimensionalFailure('unresolved', 'Symbolic exact conversion requires its independent completeness proof');
  // Covering every admitted member is insufficient when the table also maps
  // unadmitted coordinates. Check both ends of every supplied conversion row.
  return dimensionalOperation(context, check => {
    for (const row of table) {
      check.take(left.domain.contains(row.left, context));
      check.take(right.domain.contains(row.right, context));
    }
    return table;
  });
}
function unionComponentDomain(left: DimensionalDomain, right: DimensionalDomain, rightToLeft: (c: CoordinateComponent) => DimensionalResult<CoordinateComponent>): DimensionalResult<DimensionalDomain> {
  if (left.elements && right.elements) {
    const values = new Map(left.elements.map(c => [c.key, c]));
    for (const c of right.elements) {
      const converted = rightToLeft(c); if (converted.status !== 'established') return dimensionalFailure(converted.status as Exclude<DimensionalStatus, 'established'>, converted.reason ?? 'Coordinate conversion is unresolved');
      const value = converted.value!, existing = values.get(value.key);
      if (existing && componentKey(existing) !== componentKey(value)) return dimensionalFailure('contradictory', 'The common coordinate interpretation assigns different values to one occurrence');
      values.set(value.key, value);
    }
    const retainedOrder = left.order && values.size === left.order.length ? left.order : undefined;
    return makeFiniteDomain({ origin: `domain-union:${left.key}:${right.key}`, revision: '1', scope: left.reference.scope }, left.elementType, [...values.values()], retainedOrder, left.interpretation);
  }
  if (!sameInterpretation(left, right)) return dimensionalFailure('unresolved', 'Symbolic component union requires an exact common coordinate interpretation');
  const key = dimensionalDigest(['component-union', left.key, right.key]);
  return dimensionalEstablished(admitDimensionalObject({
    tag: 'dimension-domain', key, type: dimensionalType('Domain', left.elementType), reference: { origin: `component-union:${key}`, revision: '1', scope: left.reference.scope }, interpretation: left.interpretation, elementType: left.elementType,
    contains: (c: CoordinateComponent, context: DimensionalEnvironment) => {
      const first = left.contains(c, context);
      return supported(first) ? first : membershipPolicy(first, right.contains(c, context), 'Outer');
    },
  } as DimensionalDomain));
}
function buildCorrespondence(left: DimensionalSpace, right: DimensionalSpace, pairs: readonly OccurrencePair[], request: CorrespondenceRequest, context: DimensionalEnvironment): DimensionalResult<DimensionalCorrespondence> {
  pairs = dimensionalFreeze(pairs);
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(left.occurrences && right.occurrences, 'Finite occurrence matching requires finite descriptions', 'unresolved');
    check.require(pairs.length === left.occurrences.length && pairs.length === right.occurrences.length && new Set(pairs.map(p => p.left)).size === pairs.length && new Set(pairs.map(p => p.right)).size === pairs.length, 'Correspondence must pair every occurrence once');
    const tables = new Map<string, readonly { left: CoordinateComponent; right: CoordinateComponent }[] | undefined>();
    for (const pair of pairs) {
      const a = left.occurrences.find(s => s.role === pair.left), b = right.occurrences.find(s => s.role === pair.right);
      check.require(a && b, 'Correspondence mentions an occurrence outside its exact spaces');
      tables.set(pair.left, check.take(coordinateTable(pair, a, b, context)));
    }
    const convert = (component: CoordinateComponent, pair: OccurrencePair, direction: 'left' | 'right'): DimensionalResult<CoordinateComponent> => {
      const table = tables.get(pair.left);
      if (!table) return dimensionalEstablished(component);
      const candidates = table.filter(p => componentKey(p[direction]) === componentKey(component));
      if (!candidates.length) return dimensionalFailure('refuted', 'Coordinate has no admitted counterpart under this exact conversion');
      if (candidates.length > 1) return dimensionalFailure('ambiguous', 'Coordinate conversion has several counterparts');
      return dimensionalEstablished(candidates[0][direction === 'left' ? 'right' : 'left']);
    };
    const map = (raw: CoordinateData, direction: 'left' | 'right'): DimensionalResult<CoordinateData> => dimensionalOperation(context, (inner: DimensionalCheck) => {
      const components = coordinateComponents(raw); inner.require(components && components.size === pairs.length, 'Correspondence requires a complete occurrence assignment');
      const result: Record<string, CoordinateComponent> = Object.create(null);
      for (const pair of pairs) {
        const from = direction === 'left' ? pair.left : pair.right, to = direction === 'left' ? pair.right : pair.left;
        inner.require(components.has(from), 'Correspondence input lacks a required occurrence'); result[to] = inner.take(convert(components.get(from)!, pair, direction));
      }
      return componentBindings(result);
    });
    const commonOccurrences = left.occurrences.map(slot => {
      const pair = pairs.find(p => p.left === slot.role)!, other = right.occurrences!.find(s => s.role === pair.right)!;
      const domain = check.take(unionComponentDomain(slot.domain, other.domain, c => convert(c, pair, 'right')));
      // Positional conversions already use the left enumeration as the common positions.
      return { ...slot, domain, positional: slot.positional && !!domain.order };
    });
    return admitDimensionalObject({ tag: 'correspondence', key: dimensionalDigest(['correspondence', left.key, right.key, pairs.map(p => [p.left, p.right, p.mode, tables.get(p.left)?.map(c => [componentKey(c.left), componentKey(c.right)])]).sort()]), type: dimensionalType('Correspondence', termKey(left.structure), termKey(right.structure)), left, right, pairs: dimensionalFreeze(pairs), contract: request.kind, commonOccurrences: dimensionalFreeze(commonOccurrences), presentation: left.presentation, rightToLeft: raw => map(raw, 'right'), leftToRight: raw => map(raw, 'left') } as DimensionalCorrespondence);
  });
}

function commonCandidates(correspondence: DimensionalCorrespondence, policy: DimensionalPolicy['name']): DimensionalResult<readonly CoordinateData[] | undefined> {
  const left = correspondence.left.joint.candidates, right = correspondence.right.joint.candidates;
  if (policy === 'Left') return dimensionalEstablished(left);
  const converted: CoordinateData[] = [];
  if (right) for (const raw of right) { const mapped = correspondence.rightToLeft(raw); if (mapped.status !== 'established') return dimensionalFailure(mapped.status as Exclude<DimensionalStatus, 'established'>, mapped.reason ?? 'Coordinate conversion failed'); converted.push(mapped.value!); }
  if (policy === 'Right') return dimensionalEstablished(right ? converted : undefined);
  if (policy === 'Inner' && (!left || !right)) return dimensionalEstablished(left ?? (right ? converted : undefined));
  if (!left || !right) return dimensionalEstablished();
  return dimensionalEstablished([...new Map([...left, ...converted].map(c => [coordinateDataKey(c), c])).values()]);
}
function sideMembership(correspondence: DimensionalCorrespondence, raw: CoordinateData, side: 'left' | 'right', context: DimensionalEnvironment): DimensionalResult<void> {
  if (side === 'left') return checkCoordinateMembership(correspondence.left, raw, context);
  const transformed = correspondence.leftToRight(raw);
  return transformed.status === 'established' ? checkCoordinateMembership(correspondence.right, transformed.value!, context) : { ...transformed, value: undefined };
}
const supported = (decision: DimensionalResult<void>) => decision.status === 'established' && decision.obligations.every(o => o.status === 'established');
const failed = (decision: DimensionalResult<unknown>) => !['established', 'unresolved', 'refuted'].includes(decision.status);
export function membershipPolicy(left: DimensionalResult<void>, right: DimensionalResult<void>, policy: DimensionalPolicy['name']): DimensionalResult<void> {
  if (policy === 'Left') return left; if (policy === 'Right') return right;
  const decisions = [left, right], error = decisions.find(failed);
  if (error) return error;
  const obligations = [...left.obligations, ...right.obligations];
  if (policy === 'Inner' || policy === 'Exact') {
    const excluded = decisions.find(r => r.status === 'refuted');
    if (excluded) return excluded;
    if (decisions.every(supported)) return { status: 'established', obligations };
  } else {
    const witness = decisions.find(supported);
    if (witness) return witness;
    if (decisions.every(r => r.status === 'refuted')) return dimensionalFailure('refuted', 'Coordinate is outside the complete union', obligations);
  }
  if (decisions.some(r => r.status === 'established' && !supported(r))) {
    return dimensionalFailure('engine-failure', 'A required membership has an undischarged condition', obligations);
  }
  return dimensionalFailure('unresolved', 'Result-domain membership is unresolved', obligations);
}
/** Known inequality refutes Exact even when a different coordinate is unresolved. */
export function checkDimensionalCoverage(correspondence: DimensionalCorrespondence, context: DimensionalEnvironment): DimensionalResult<void> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(correspondence), 'Coverage requires an admitted correspondence description');
    const candidates = new Map<string, CoordinateData>();
    for (const raw of correspondence.left.joint.candidates ?? []) candidates.set(coordinateDataKey(raw), raw);
    for (const raw of correspondence.right.joint.candidates ?? []) { const transformed = check.take(correspondence.rightToLeft(raw)); candidates.set(coordinateDataKey(transformed), transformed); }
    const candidateCoverage = [correspondence.left.joint.candidateCoverage(context), correspondence.right.joint.candidateCoverage(context)];
    // A refuted completeness claim leaves enumeration incomplete; an actual
    // invalidity, contradiction or engine failure cannot be erased by a
    // separately supplied proof of domain equality. Successful evidence must
    // also have its complete obligations discharged.
    for (const observation of candidateCoverage) {
      if (observation.status === 'established' || ['invalid', 'contradictory', 'engine-failure', 'ambiguous'].includes(observation.status)) check.take(observation);
    }
    let unresolved = !correspondence.left.joint.candidates || !correspondence.right.joint.candidates || candidateCoverage.some(observation => observation.status !== 'established');
    const failures: DimensionalResult<void>[] = [];
    for (const raw of candidates.values()) {
      check.step(); const left = sideMembership(correspondence, raw, 'left', context), right = sideMembership(correspondence, raw, 'right', context);
      // A positive membership is a premise. A typed exclusion is not a
      // positive obligation and cannot be relabelled as such.
      if (left.status === 'established') check.take(left);
      if (right.status === 'established') check.take(right);
      if (left.status === 'established' && right.status === 'refuted' || left.status === 'refuted' && right.status === 'established') check.fail('refuted', 'Complete joint coordinate coverage is unequal');
      if ([left, right].some(x => x.status === 'unresolved')) unresolved = true;
      failures.push(...[left, right].filter(x => !['established', 'refuted', 'unresolved'].includes(x.status)));
    }
    if (failures.length) check.take(failures[0]);
    const unchanged = sameDimensionalSpace(correspondence.left, correspondence.right) && correspondence.pairs.every(p => p.left === p.right && p.mode === 'identity');
    if (unresolved && !unchanged) check.prove(`coverage-equal:${correspondence.key}`);
  });
}
export function selectDimensionalCorrespondence(left: DimensionalSpace, right: DimensionalSpace, request: CorrespondenceRequest, context: DimensionalEnvironment): CorrespondenceResolution {
  const candidates: CorrespondenceCandidate[] = [];
  const result = dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(left) && isDimensionalObject(right) && left.tag === 'space' && right.tag === 'space', 'Correspondence requires two exact admitted spaces');
    check.require(left.occurrences && right.occurrences, 'Symbolic occurrence correspondence requires an independently checked mapping contract', 'unresolved');
    check.require(left.occurrences.length === right.occurrences.length, 'Complete occurrence matching has different ranks and cannot broadcast', 'refuted');
    if (request.kind !== 'explicit') {
      const all = [...left.occurrences, ...right.occurrences];
      check.require(request.kind === 'identity-exact' ? all.every(s => !!s.axis && !s.positional) : all.every(s => s.positional && !s.axis), 'Mixed identified and positional descriptions require an explicit applicable matching plan', 'unresolved');
    }
    const limit = request.maxCandidates ?? context.maxSteps ?? 100000;
    check.require(Number.isSafeInteger(limit) && limit > 0, 'Correspondence candidate limit must be positive');
    let exhausted = false, count = 0;
    const established: DimensionalResult<DimensionalCorrespondence>[] = [];
    const evaluate = (pairs: readonly OccurrencePair[]) => {
      if (++count > limit) { exhausted = true; return; }
      check.step();
      const edgeResults = pairs.map(p => evidenceFor(p.left, p.right, request));
      const contradiction = edgeResults.find(e => e.status === 'contradictory'); if (contradiction) check.take(contradiction);
      if (edgeResults.some(e => e.status === 'refuted')) return;
      const built = buildCorrespondence(left, right, pairs, request, context);
      // A failed prerequisite is neither an excluded matching nor a valid
      // input to the mapping fingerprint. Preserve its original evidence.
      if (failed(built)) check.take(built);
      const equality = built.status === 'established' && (request.policy ?? 'Exact') === 'Exact' ? checkDimensionalCoverage(built.value!, context) : dimensionalEstablished();
      if (failed(equality)) check.take(equality);
      const status = built.status !== 'established' ? built.status : equality.status !== 'established' ? equality.status : edgeResults.some(e => e.status === 'unresolved') ? 'unresolved' : 'established';
      const key = dimensionalDigest(pairs.map(p => [p.left, p.right, p.mode, p.coordinates?.map(c => [componentKey(c.left), componentKey(c.right)])]).sort());
      if (!candidates.some(c => c.key === key)) {
        candidates.push({ pairs: dimensionalFreeze(pairs), status, reason: built.reason ?? equality.reason ?? edgeResults.find(e => e.status !== 'established')?.reason, key });
        if (status === 'established') established.push({ ...built, obligations: [...built.obligations, ...equality.obligations] });
      }
    };
    if (request.kind === 'explicit') {
      check.require(request.pairs, 'Explicit correspondence requires its complete occurrence and coordinate map'); evaluate(request.pairs);
    } else if (request.kind === 'positional-exact') {
      check.require(left.presentation && right.presentation, 'Positional exactness requires both finite occurrence presentations', 'refuted');
      evaluate(left.presentation.map((role, i) => ({ left: role, right: right.presentation![i], mode: 'position' })));
    } else {
      const walk = (index: number, pairs: OccurrencePair[], used: Set<string>) => {
        if (exhausted) return;
        if (index === left.occurrences!.length) { evaluate(pairs); return; }
        const a = left.occurrences![index];
        for (const b of right.occurrences!) {
          check.step(); if (used.has(b.role) || !sameAxis(a, b) || evidenceFor(a.role, b.role, request).status === 'refuted') continue;
          walk(index + 1, [...pairs, { left: a.role, right: b.role, mode: 'identity' }], new Set(used).add(b.role));
        }
      };
      walk(0, [], new Set());
    }
    const possible = candidates.filter(c => c.status === 'unresolved');
    if (established.length > 1) check.fail('ambiguous', 'Two distinct complete occurrence mappings are established');
    if (exhausted) check.fail('unresolved', `Correspondence candidate budget exhausted (limit ${limit})`);
    if (possible.length) check.fail('unresolved', 'A competing complete mapping or its required condition remains unresolved');
    if (!established.length) check.fail('refuted', 'All complete occurrence correspondences are excluded');
    return check.take(established[0]);
  });
  return { ...result, candidates };
}

export function alignDimensions(left: DimensionalValues, right: DimensionalValues, correspondence: DimensionalCorrespondence, policy: DimensionalPolicy, context: DimensionalEnvironment): DimensionalResult<DimensionalAlignment> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(left) && left.tag === 'values' && isDimensionalObject(right) && right.tag === 'values', 'Alignment requires both admitted dimensional values');
    check.require(isDimensionalObject(correspondence) && isDimensionalObject(policy) && sameDimensionalSpace(left.space, correspondence.left) && sameDimensionalSpace(right.space, correspondence.right), 'Alignment refers to different exact value spaces or an unadmitted correspondence/policy');
    if (policy.name === 'Exact') check.take(checkDimensionalCoverage(correspondence, context));
    const candidates = check.take(commonCandidates(correspondence, policy.name)), structure = dynamicStructure();
    const contains = (raw: CoordinateData, ctx: DimensionalEnvironment): DimensionalResult<void> => {
      if (policy.name === 'Left') return sideMembership(correspondence, raw, 'left', ctx);
      if (policy.name === 'Right') return sideMembership(correspondence, raw, 'right', ctx);
      const first = sideMembership(correspondence, raw, 'left', ctx);
      if (policy.name === 'Outer' && supported(first)) return first;
      if (policy.name === 'Inner' && first.status === 'refuted') return first;
      return membershipPolicy(first, sideMembership(correspondence, raw, 'right', ctx), policy.name);
    };
    const coverage = (ctx: DimensionalEnvironment): DimensionalResult<void> => {
      // A proof about a carrier that is not retained cannot justify this
      // enumeration. Validate each candidate proof before using it.
      const carrier = (space: DimensionalSpace) => dimensionalOperation(ctx, (inner: DimensionalCheck) => {
        inner.require(space.joint.candidates, 'No retained coordinate carrier', 'unresolved');
        inner.take(space.joint.candidateCoverage(ctx));
      });
      if (policy.name === 'Right') return carrier(correspondence.right);
      const leftProof = carrier(correspondence.left);
      if (policy.name === 'Left' || (policy.name === 'Inner' && supported(leftProof))) return leftProof;
      const rightProof = carrier(correspondence.right);
      // One complete carrier bounds an intersection. The retained union
      // enumeration (also used by Exact) requires both complete carriers.
      if (policy.name === 'Inner' && supported(rightProof)) return rightProof;
      const proofs = [leftProof, rightProof], obligations = [...leftProof.obligations, ...rightProof.obligations];
      const error = proofs.find(failed);
      if (error) return { ...error, obligations };
      if (!proofs.every(supported)) return dimensionalFailure('unresolved', 'Complete alignment carrier coverage is not established', obligations);
      return { status: 'established', obligations };
    };
    const joint = makeJointDomain(structure, correspondence.commonOccurrences.map(s => s.role), candidates, ['aligned-domain', correspondence.key, policy.name], contains, coverage);
    const space = check.take(makeDimensionalSpace(structure, correspondence.commonOccurrences, correspondence.presentation, joint, ['aligned-space', correspondence.key, policy.name]));
    const side = (which: 'left' | 'right', source: DimensionalValues): DimensionalAlignedSide => admitDimensionalObject({ tag: 'aligned-side', key: dimensionalDigest(['aligned-side', source.key, correspondence.key, policy.name, which]), type: dimensionalType('AlignedSide', termKey(space.structure), source.elementType), space, source, elementType: source.elementType, correspondence, side: which });
    return admitDimensionalObject({ tag: 'alignment', key: dimensionalDigest(['alignment', left.key, right.key, correspondence.key, policy.name]), type: dimensionalType('Alignment', left.elementType, right.elementType), space, correspondence, policy: policy.name, left: side('left', left), right: side('right', right) });
  });
}
export function alignedPresence(side: DimensionalAlignedSide, location: DimensionalCoordinate, context: DimensionalEnvironment): DimensionalResult<DimensionalPresence> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(side) && side.tag === 'aligned-side' && sameDimensionalSpace(side.space, location.space), 'Aligned observation uses a different exact result space');
    check.take(checkCoordinateMembership(side.space, location.data, context));
    const raw = side.side === 'left' ? location.data : check.take(side.correspondence.leftToRight(location.data));
    const membership = checkCoordinateMembership(side.source.space, raw, context);
    if (membership.status === 'refuted') return { tag: 'Absent' } as DimensionalPresence;
    check.take(membership);
    return { tag: 'Present', value: check.take(at(side.source, check.take(coordinate(side.source.space, raw, context)), context)) } as DimensionalPresence;
  });
}
export function fillAlignedSide(side: DimensionalAlignedSide, provider: Extract<NativeValue, { tag: 'callable' }>, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  provider = dimensionalFreeze(provider);
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(side) && side.tag === 'aligned-side', 'Fill requires an admitted aligned side');
    check.require(provider.parameterTypes.length === 1 && provider.parameterTypes[0] === dimensionalType('Coordinate', termKey(side.space.structure)) && provider.resultType === side.elementType, 'Fill provider has a different coordinate or element descriptor');
    const read = (location: DimensionalCoordinate, ctx: DimensionalEnvironment) => dimensionalOperation(ctx, (inner: DimensionalCheck) => {
      const presence = inner.take(alignedPresence(side, location, ctx));
      return presence.tag === 'Present' ? presence.value : inner.take(invokeDimensionalCallback(provider, [bindDimensionalObject(location, ctx)], ctx));
    });
    const members = enumerateDimensionalSpace(side.space, context);
    if (members.status === 'established') return check.take(tabulateDimensionalValues(side.space, side.elementType, members.value!.map(c => ({ coordinate: c.data, value: check.take(read(c, context)) })), context));
    if (members.status !== 'unresolved') check.take(members);
    check.prove(`fill-total:${side.key}:${referenceKey(provider.reference)}`);
    return makeDimensionalValues(side.space, side.elementType, ['fill', side.key, provider.reference], read);
  });
}

export type CoordinateRelation = {
  source: DimensionalSpace; target: DimensionalSpace;
  rows: readonly { target: CoordinateData; sources: readonly CoordinateData[] }[];
};
export type RelationReadContract = {
  resultType: string; missing?: Extract<NativeValue, { tag: 'callable' }>;
  selection: 'unique' | 'selector' | 'reducer'; selector?: Extract<NativeValue, { tag: 'callable' }>;
  reducer?: {
    reference: NativeReference; consumerScopes: readonly string[]; ordering: string; grouping: string; completion: string;
    requires: (target: DimensionalCoordinate, sources: readonly DimensionalCoordinate[]) => DimensionalResult<void>;
    combine: (target: DimensionalCoordinate, sources: readonly DimensionalCoordinate[], values: readonly NativeValue[]) => DimensionalResult<NativeValue>;
  };
};
/** A relation supplies no implicit inverse, selection, reduction or missing value. */
export function readCoordinateRelation(value: DimensionalValues, relation: CoordinateRelation, contract: RelationReadContract, context: DimensionalEnvironment): DimensionalResult<DimensionalValues> {
  return dimensionalOperation(context, (check: DimensionalCheck) => {
    check.require(isDimensionalObject(value) && value.tag === 'values' && isDimensionalObject(relation.target) && relation.target.tag === 'space', 'Relation reading requires admitted source values and target space');
    check.require(sameDimensionalSpace(value.space, relation.source), 'Coordinate relation has a different exact source');
    const targets = check.take(enumerateDimensionalSpace(relation.target, context)), table = new Map<string, readonly CoordinateData[]>();
    for (const row of relation.rows) {
      check.take(checkCoordinateMembership(relation.target, row.target, context));
      const key = coordinateDataKey(row.target); check.require(!table.has(key), 'Relation repeats a target row instead of recording its complete candidate set');
      const distinct = new Map<string, CoordinateData>(); for (const raw of row.sources) { check.take(checkCoordinateMembership(relation.source, raw, context)); distinct.set(coordinateDataKey(raw), raw); }
      table.set(key, [...distinct.values()]);
    }
    const entries = targets.map(target => {
      const sources = (table.get(coordinateDataKey(target.data)) ?? []).map(raw => check.take(coordinate(relation.source, raw, context)));
      let returned: NativeValue;
      if (!sources.length) {
        check.require(contract.missing, 'Coordinate relation has no source and no explicit absence or initialisation provider', 'refuted');
        returned = check.take(invokeDimensionalCallback(contract.missing, [bindDimensionalObject(target, context)], context));
      } else if (contract.selection === 'unique') {
        check.require(sources.length === 1, 'Several source coordinates require an explicit selector or reducer', 'ambiguous'); returned = check.take(at(value, sources[0], context));
      } else if (contract.selection === 'selector') {
        check.require(contract.selector, 'Coordinate relation has no explicit selector');
        const coordinateType = dimensionalType('Coordinate', termKey(value.space.structure));
        const selected = check.take(invokeDimensionalCallback(contract.selector, [{ tag: 'list', elementType: coordinateType, items: sources.map(s => bindDimensionalObject(s, context)) }], context));
        const candidate = sources.find(c => { const handle = bindDimensionalObject(c, context); return selected.tag === 'opaque' && selected.type === handle.type && selected.origin === handle.origin && selected.scope === handle.scope; });
        check.require(candidate, 'Selector returned a coordinate outside the complete admitted candidate set', 'refuted'); returned = check.take(at(value, candidate, context));
      } else {
        const reducer = contract.reducer;
        check.require(reducer && reducer.consumerScopes.includes(context.native.scope) && reducer.ordering && reducer.grouping && reducer.completion, 'Coordinate relation lacks its admitted reducer contract');
        check.take(reducer.requires(target, dimensionalFreeze(sources)));
        returned = check.take(reducer.combine(target, dimensionalFreeze(sources), dimensionalFreeze(sources.map(c => check.take(at(value, c, context))))));
      }
      check.require(!validateDimensionalDatum(returned, contract.resultType), 'Coordinate relation result differs from its exact output descriptor', 'engine-failure'); return { coordinate: target.data, value: returned };
    });
    return check.take(tabulateDimensionalValues(relation.target, contract.resultType, entries, context));
  });
}
