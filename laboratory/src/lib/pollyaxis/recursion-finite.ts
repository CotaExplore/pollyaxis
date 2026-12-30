/** D.8.5 and D.8.9. Enumerate complete declared products and prove the
 * prerequisites of each selector. Source order supplies no priority. */
import { type NativeValue, nativeEqualityInterface, snapshotInterfaces, standardInterfaces, standardOrigin, validateNativeCarrier } from './interfaces.ts';
import { type Check, checking, datumKey, verifyFiniteRecursion,
  type FiniteRecursionModel, type FiniteRecursionSolution,
  type RecursionResult, type RecursionLimits } from './recursion.ts';

export type FiniteComponentAssignment = Readonly<Record<string, string>>;
export type FiniteComponentCarrier = {
  origin: string; type: string;
  values: readonly {key: string; value: NativeValue}[];
  order?: readonly (readonly [string, string])[];
};
export type FiniteProductRecursion = {
  extent: readonly string[]; components: readonly FiniteComponentCarrier[];
  table: readonly {from: FiniteComponentAssignment; to: FiniteComponentAssignment}[];
};
export type FiniteSelectorBlock = {family: 'least' | 'greatest'; origins: readonly string[]};
export type NestedFiniteRecursionSolution = {
  kind: 'nested-finite'; assignment: FiniteComponentAssignment;
  values: Readonly<Record<string, NativeValue>>; carrierSize: number;
  selection: readonly FiniteSelectorBlock[];
};
const text = (x: unknown) => typeof x === 'string' && x.length > 0;
const record = (x: unknown) => x !== null && typeof x === 'object' && !Array.isArray(x);
type Row = FiniteProductRecursion['table'][number];

// An undeclared payload field must not make a second copy of a value
// distinguishable. Retain all actual nominal and callable reference fields.
function canonicalShape(value: NativeValue): boolean {
  const exact = (v: object, ...keys: string[]) =>
    Object.keys(v).length === keys.length && keys.every(k => Object.hasOwn(v, k));
  const fields = (...keys: string[]) => exact(value, 'tag', ...keys);
  const equality = (ref: object) => exact(ref, 'origin', 'revision', 'scope', 'kind', 'type');
  switch (value.tag) {
    case 'unit': return fields();
    case 'rational': return fields('numerator','denominator');
    case 'division': return fields('quotient','remainder');
    case 'error': return fields('type');
    case 'opaque': return fields('type','origin','scope');
    case 'callable': return fields('reference','parameterTypes','resultType')
      && exact(value.reference,'origin','revision','scope');
    case 'equality': return fields('reference') && equality(value.reference);
    case 'option': return fields('elementType','value') && (value.value === null || canonicalShape(value.value));
    case 'result': return fields('valueType','errorType','variant','value') && canonicalShape(value.value);
    case 'list': return fields('elementType','items') && value.items.every(canonicalShape);
    case 'finite-set': return fields('elementType','items','equality') && equality(value.equality)
      && value.items.every(canonicalShape);
    case 'finite-map': return fields('keyType','valueType','entries','equality') && equality(value.equality)
      && value.entries.every(e => exact(e,'key','value') && canonicalShape(e.key) && canonicalShape(e.value));
    default: return fields('value');
  }
}

// J.2–J.4. The native shape validator alone neither authenticates a
// collection's equality nor proves that a finite map is single-valued.
// Normalise only for comparison, preserving the original returned payload.
let textLaw: ReturnType<typeof nativeEqualityInterface>;
function comparisonValue(value: NativeValue, check: Check): NativeValue {
  check.step();
  const child = (v: NativeValue) => comparisonValue(v, check);
  switch (value.tag) {
    case 'option': return value.value === null ? value : {...value, value:child(value.value)};
    case 'result': return {...value, value:child(value.value)};
    case 'list': return {...value, items:value.items.map(child)};
    case 'finite-set': case 'finite-map': {
      const law = textLaw ??= nativeEqualityInterface(standardOrigin('Text','equal'), snapshotInterfaces(standardInterfaces()));
      const ref = value.equality;
      if (!law || !law.substitution || ref.origin !== law.reference.origin || ref.revision !== law.reference.revision ||
          ref.type !== law.reference.type || ref.scope !== law.reference.scope || ref.kind !== law.reference.kind)
        check.fail('unresolved','Collection identity needs an independently admitted exact equality','unsupported');
      // Text::equal is exact scalar-sequence equality. No host comparison
      // on a user-defined carrier is inferred from its reference or spelling.
      const key = (v: NativeValue) => {
        check.step();
        check.require(v.tag === 'text','Text equality requires a Text key');
        return v.value;
      };
      if (value.tag === 'finite-set') {
        const elements = new Map(value.items.map(v => [key(v), v]));
        return {...value,items:[...elements.keys()].sort().map(k => elements.get(k)!)};
      }
      const entries = new Map<string,typeof value.entries[number]>();
      for (const entry of value.entries) {
        const k = key(entry.key);
        check.require(!entries.has(k),'Finite map contains duplicate equal keys');
        entries.set(k,{key:entry.key,value:child(entry.value)});
      }
      return {...value,entries:[...entries.keys()].sort().map(k => entries.get(k)!)};
    }
    default: return value;
  }
}

function build(input: FiniteProductRecursion, check: Check) {
  check.require(record(input) && Array.isArray(input.components) && Array.isArray(input.table) &&
    Array.isArray(input.extent) && input.extent.every(text) &&
    new Set(input.extent).size === input.extent.length, 'Invalid finite product extent or carrier');
  const extent = [...input.extent].sort();
  const values = new Map<string, Map<string,NativeValue>>();
  const orders = new Map<string, Set<string>>();
  const pair = (a: string, b: string) => JSON.stringify([a,b]);
  for (const component of input.components as readonly FiniteComponentCarrier[]) {
    check.require(record(component) && extent.includes(component.origin) && !values.has(component.origin)
      && text(component.type) && Array.isArray(component.values), 'Missing, foreign or repeated finite component');
    const keys = new Map<string,NativeValue>(), seen = new Set<string>();
    for (const item of component.values) {
      check.require(record(item) && text(item.key) && !keys.has(item.key), 'Malformed or duplicate finite key');
      check.datum(item.value, component.type);
      const error = validateNativeCarrier(item.value);
      check.require(!error && canonicalShape(item.value), error ?? 'Undeclared field in a finite component value');
      const identity = datumKey(comparisonValue(item.value,check));
      check.require(!seen.has(identity), 'Different keys cannot duplicate the same declared value');
      seen.add(identity); keys.set(item.key, item.value);
    }
    values.set(component.origin, keys);
    if (component.order !== undefined) {
      check.require(Array.isArray(component.order), 'A supplied component order must be an array');
      const relation = new Set<string>();
      for (const edge of component.order) {
        check.step();
        check.require(Array.isArray(edge) && edge.length === 2 && keys.has(edge[0]) && keys.has(edge[1]),
          'Component order refers outside its carrier');
        relation.add(pair(edge[0],edge[1]));
      }
      orders.set(component.origin, relation);
    }
  }
  check.require(values.size === extent.length, 'Finite product omits a component');
  const size = extent.reduce((n, name) => n * BigInt(values.get(name)!.size), 1n);
  check.require(BigInt(input.table.length) === size, 'A finite table must have one row per product element');
  const encode = (a: FiniteComponentAssignment) => {
    check.extent(extent, a);
    check.require(extent.every(o => values.get(o)!.has(a[o])), 'Finite assignment escapes its declared carrier');
    return JSON.stringify(extent.map(o => a[o]));
  };
  // Distinct complete tuples, each in the product, numbering exactly its
  // cardinality imply exhaustive coverage even for the unit (empty) product.
  const rows = new Map<string, Row>();
  const table: [string,string][] = [];
  for (const row of input.table as readonly Row[]) {
    check.step(); check.require(record(row), 'Malformed finite table row');
    const key = encode(row.from);
    check.require(!rows.has(key), 'Repeated input in finite product table');
    rows.set(key,row); table.push([key,encode(row.to)]);
  }
  const keys = [...rows.keys()].sort();
  const carrier = keys.map(key => ({ key, values: Object.fromEntries(
    extent.map(o => [o, values.get(o)!.get(rows.get(key)!.from[o])!])) }));
  const leq = (a: FiniteComponentAssignment, b: FiniteComponentAssignment, origins: readonly string[]) => {
    check.step(1 + origins.length);
    return origins.every(o => orders.get(o)!.has(pair(a[o], b[o])));
  };
  const model: FiniteRecursionModel = {extent, carrier, table};
  if (orders.size === extent.length) {
    const order: [string,string][] = [];
    for (const a of keys) for (const b of keys)
      if (leq(rows.get(a)!.from,rows.get(b)!.from,extent)) order.push([a,b]);
    model.order = order;
  }
  return {model, leq};
}

export function materializeFiniteProductRecursion(input: FiniteProductRecursion,
  limits?: RecursionLimits): RecursionResult<FiniteRecursionModel> {
  return checking(limits, (check: Check) => structuredClone(build(input, check).model));
}

function full(model: FiniteRecursionModel, family: FiniteRecursionSolution['family'], check: Check) {
  check.step();
  if (!check.remaining) check.fail('unresolved','Finite checking budget exhausted','resource-exhaustion');
  const result = verifyFiniteRecursion(model, family, {
    maxSteps: check.remaining, maxIntegerBits: check.integerBits, maxSyntaxDepth: check.syntaxDepth,
  });
  if (result.status !== 'established')
    check.fail(result.status, result.reason ?? 'Finite interpretation unavailable', result.category, result.witness);
  return result.value!;
}

export function verifyFiniteProductRecursion(input: FiniteProductRecursion, family: FiniteRecursionSolution['family'],
  limits?: RecursionLimits): RecursionResult<FiniteRecursionSolution> {
  return checking(limits, (check: Check) => structuredClone(full(build(input,check).model, family, check)));
}

export function verifyNestedFiniteRecursion(input: FiniteProductRecursion, blocks: readonly FiniteSelectorBlock[],
  limits?: RecursionLimits): RecursionResult<NestedFiniteRecursionSolution> {
  return checking(limits, (check: Check) => {
    const { model, leq } = build(input, check);
    check.require(Array.isArray(blocks), 'Expected explicit finite selector blocks');
    const seen = new Set<string>();
    const selection = (blocks as readonly FiniteSelectorBlock[]).map(block => {
      check.require(record(block) && Object.keys(block).length === 2 && Object.hasOwn(block,'family') &&
        Object.hasOwn(block,'origins') && ['least','greatest'].includes(block.family) &&
        Array.isArray(block.origins) && block.origins.length, 'Malformed finite selector block');
      for (const o of block.origins) {
        check.require(model.extent.includes(o) && !seen.has(o), 'Foreign or repeated selector origin');
        seen.add(o);
      }
      return {family: block.family, origins: [...block.origins].sort()};
    });
    check.require(seen.size === model.extent.length, 'Nested selection omits a member');
    // Validate all order, lattice and monotonicity premises over the original
    // complete product. Its ordinary least result supplies no nested priority.
    full(model, 'least', check);
    const select = (rows: readonly Row[], level: number): Row => {
      check.depth(level);
      if (level === selection.length) {
        check.require(rows.length === 1, 'A complete selection should determine exactly one tuple');
        return rows[0];
      }
      const {family,origins} = selection[level];
      const fibres = new Map<string, Row[]>();
      for (const row of rows) {
        check.step();
        const key = JSON.stringify(origins.map(o => row.from[o]));
        if (!fibres.has(key)) fibres.set(key,[]);
        fibres.get(key)!.push(row);
      }
      const fixed: Row[] = [];
      for (const fibre of fibres.values()) {
        const inner = select(fibre, level + 1);
        if (origins.every(o => inner.from[o] === inner.to[o])) fixed.push(inner);
      }
      const extremal = fixed.filter(a => fixed.every(b => family === 'least'
        ? leq(a.from,b.from,origins) : leq(b.from,a.from,origins)));
      if (extremal.length !== 1)
        check.fail('engine-failure', 'Nested block does not have the proved extremum', 'engine-failure');
      return extremal[0];
    };
    const chosen = select(input.table,0);
    if (!model.extent.every(o => chosen.from[o] === chosen.to[o]))
      check.fail('engine-failure', 'Nested interpretation violates an original equation', 'engine-failure');
    const key = JSON.stringify(model.extent.map(o => chosen.from[o]));
    const values = model.carrier.find(point => point.key === key)!.values;
    return structuredClone({kind:'nested-finite' as const, assignment:chosen.from, values,
      carrierSize:model.carrier.length, selection});
  });
}
