/** D.8.2, D.8.8 and D.8.9. Check supplied rational identities against the
 * original expression trees. A failed certificate does not refute existence.
 * No cancellation may erase a divisor or an exceptional branch. */
import { type Check, checking, recursionRational, type Rational, type RecursionLimits,
  type RecursionResult } from './recursion.ts';

export type RationalRecursionExpression =
 | { tag:'literal'; value:Rational }
 | { tag:'variable'; origin:string }
 | { tag:'negate'; operand:RationalRecursionExpression }
 | { tag:'add'|'subtract'|'multiply'|'divide'; left:RationalRecursionExpression; right:RationalRecursionExpression }
 | { tag:'power'; base:RationalRecursionExpression; exponent:number }
 | { tag:'if-zero'; test:RationalRecursionExpression; zero:RationalRecursionExpression; nonzero:RationalRecursionExpression };
export type RationalRecursionSystem = {
  extent: readonly string[]; equations: Readonly<Record<string,RationalRecursionExpression>>;
};
type Power = readonly [string,number];
type Term = { coefficient:Rational; powers:readonly Power[] };
export type SparsePolynomial = readonly Term[];
type Poly = SparsePolynomial;
type Coefficients = Readonly<Record<string,Poly>>;
type Witness = Readonly<Record<string,Rational>>;
type Combination = {
  coefficients:Coefficients; divisorPowers?:Readonly<Record<string,number>>;
  zeroCoefficients?:Coefficients; nonzeroPowers?:Readonly<Record<string,number>>;
};
export type RationalCaseCoordinate = Combination & { origin:string; power:number };
export type RationalRecursionCertificate = {
  schema:'pollyaxis.rational-relation-uniqueness/1'; witness:Witness;
  coordinates:readonly RationalCaseCoordinate[];
};
type CaseProof = {id:string; coordinates:readonly RationalCaseCoordinate[]} | {id:string; contradiction:Combination};
export type RationalCasesRecursionCertificate = {
  schema:'pollyaxis.rational-cases-uniqueness/1'; witness:Witness; cases:readonly CaseProof[];
};
type Divisor = {id:string; numerator:Poly};
type Condition = {id:string; relation:'zero'|'nonzero'; numerator:Poly};
type Model = {extent:readonly string[]; equations:Coefficients; divisors:readonly Divisor[]};
type Branch = {id:string; conditions:readonly Condition[]; model:Model};
export type RationalRecursionSolution = Model & {
  theorem:'rational-witness-and-localised-polynomial-coordinate-identities';
  solution:Witness; coordinateProofs:readonly RationalCaseCoordinate[];
  divisorValues:readonly {id:string; value:Rational}[];
};
type CasesSolution = {
  theorem:'rational-witness-and-exhaustive-case-identities'; solution:Witness;
  cases:readonly (Branch & {conclusion:'no-solution'|'coordinates'})[];
};
type Fraction = {n:Poly; d:Poly; divisors:Divisor[]; conditions:Condition[]};

const one = recursionRational(1), minusOne = recursionRational(-1);
const constant = (coefficient:Rational):Poly => coefficient.numerator ? [{coefficient,powers:[]}] : [];
const variable = (name:string):Poly => [{coefficient:one,powers:[[name,1]]}];
const unit = constant(one);
const record = (x:unknown) => x !== null && typeof x === 'object' && !Array.isArray(x);
const shape = (x:unknown, required:string[], optional:string[] = []) =>
  record(x) && required.every(k => Object.hasOwn(x as object,k)) &&
  Object.keys(x as object).every(k => required.includes(k) || optional.includes(k));
const natural = (n:number) => Number.isSafeInteger(n) && n >= 0;
const compare = (a:string,b:string) => a < b ? -1 : a > b ? 1 : 0;
const divisorId = (path:string[]) => JSON.stringify([path.slice(1).includes('test') ?
  'condition' : 'division', ...path]);

/** Inputs are sparse. All merging is by the full ordered exponent vector. */
function algebra(names:readonly string[], check:Check) {
  const extent = new Set(names);
  check.require(names.every(n => typeof n === 'string' && n.length > 0) && names.length === extent.size,
    'Invalid or repeated rational variable');
  function normalize(poly:Poly):Poly {
    check.require(Array.isArray(poly), 'Expected a sparse polynomial');
    const terms = new Map<string,Term>();
    for (const t of poly as Poly) {
      check.step();
      check.require(shape(t,['coefficient','powers']) && Array.isArray(t.powers), 'Malformed polynomial term');
      const seen = new Set<string>();
      const powers:Power[] = [];
      for (const entry of t.powers) {
        check.step();
        check.require(Array.isArray(entry) && entry.length === 2 && extent.has(entry[0]) &&
          !seen.has(entry[0]) && natural(entry[1]), 'Invalid, foreign or duplicate monomial variable');
        seen.add(entry[0]);
        if (entry[1]) powers.push([entry[0],entry[1]]);
      }
      powers.sort((a,b) => compare(a[0],b[0]));
      const key = JSON.stringify(powers), before = terms.get(key);
      const raw = check.rational(t.coefficient);
      const coefficient = before ? check.add(before.coefficient,raw) : raw;
      if (coefficient.numerator) terms.set(key,{coefficient,powers}); else terms.delete(key);
    }
    return [...terms.keys()].sort().map(k => terms.get(k)!);
  }
  const add = (a:Poly,b:Poly) => normalize([...a,...b]);
  const sub = (a:Poly,b:Poly) => add(a, b.map(t => ({...t, coefficient:check.multiply(t.coefficient,minusOne)})));
  const mul = (a:Poly,b:Poly):Poly => {
    const out:Term[] = [];
    for (const x of a) for (const y of b) {
      check.step();
      const p = new Map(x.powers);
      for (const [name,n] of y.powers) {
        check.step();
        const exponent = (p.get(name) ?? 0) + n;
        if (!natural(exponent)) check.fail('unresolved','Exponent exceeds exact checking resources','resource-exhaustion');
        p.set(name,exponent);
      }
      out.push({powers:[...p],coefficient:check.multiply(x.coefficient,y.coefficient)});
    }
    return normalize(out);
  };
  const power = (p:Poly,n:number) => {
    check.require(natural(n),'A polynomial exponent must be a nonnegative safe integer');
    let result = unit;
    while (n) {
      check.step();
      if (n % 2) result = mul(result,p);
      n = Math.floor(n/2);
      if (n) p = mul(p,p);
    }
    return result;
  };
  return {normalize,add,sub,mul,power};
}
type Algebra = ReturnType<typeof algebra>;

export function normalizeRationalPolynomial(poly:Poly, extent:readonly string[], limits?:RecursionLimits):RecursionResult<Poly> {
  return checking(limits,(check:Check) => {
    check.require(Array.isArray(extent),'Expected an exact rational variable extent');
    return structuredClone(algebra(extent,check).normalize(poly));
  });
}

/** For each possible branch, retain N/D without cancellation, all numerator
 * nonzero requirements induced by original divisions and each local guard. */
function extract(system:RationalRecursionSystem, allowCases:boolean, check:Check) {
  check.require(shape(system,['extent','equations']), 'Malformed rational system');
  const extent = check.extent(system.extent,system.equations);
  const ring = algebra(extent,check);
  const {add,sub,mul,power} = ring;
  const active = new Set<object>();
  function expand(e:RationalRecursionExpression, path:string[]):Fraction[] {
    check.depth(path.length);
    check.require(record(e) && !active.has(e),'Malformed or cyclic rational expression');
    active.add(e);
    const leaf = (n:Poly):Fraction[] => [{n,d:unit,divisors:[],conditions:[]}];
    const child = (x:RationalRecursionExpression,k:string) => expand(x,[...path,k]);
    try {
      switch (e.tag) {
        case 'literal':
          check.require(shape(e,['tag','value']),'Malformed rational literal');
          return leaf(constant(check.rational(e.value)));
        case 'variable':
          check.require(shape(e,['tag','origin']) && extent.includes(e.origin),'Foreign rational variable');
          return leaf(variable(e.origin));
        case 'negate':
          check.require(shape(e,['tag','operand']),'Malformed negation');
          return child(e.operand,'operand').map(a => ({...a,n:sub([],a.n)}));
        case 'power':
          check.require(shape(e,['tag','base','exponent']) && natural(e.exponent),'Malformed rational power');
          return child(e.base,'base').map(a => ({...a,n:power(a.n,e.exponent),d:power(a.d,e.exponent)}));
        case 'if-zero': {
          if (!allowCases) check.fail('unresolved','A conditional rational equation needs a complete cases certificate','unsupported');
          check.require(shape(e,['tag','test','zero','nonzero']),'Malformed conditional');
          const tests = child(e.test,'test'), out:Fraction[] = [];
          for (const relation of ['zero','nonzero'] as const) {
            const arms = child(e[relation],relation);
            for (const test of tests) for (const arm of arms) {
              check.step(1 + test.conditions.length + arm.conditions.length);
              const guard = {id:JSON.stringify(['guard',...path]),relation,numerator:test.n};
              out.push({...arm,divisors:[...test.divisors,...arm.divisors],
                conditions:[...test.conditions,guard,...arm.conditions]});
            }
          }
          return out;
        }
        case 'multiply': case 'divide': case 'add': case 'subtract': {
          check.require(shape(e,['tag','left','right']),'Malformed rational operation');
          const left = child(e.left,'left'), right = child(e.right,'right'), out:Fraction[] = [];
          for (const a of left) for (const b of right) {
            check.step(1+a.conditions.length+b.conditions.length);
            const divisors = [...a.divisors,...b.divisors], conditions = [...a.conditions,...b.conditions];
            if (e.tag === 'divide') {
              divisors.push({id:divisorId(path),numerator:b.n});
              out.push({n:mul(a.n,b.d), d:mul(a.d,b.n), divisors, conditions});
            } else {
              const n = e.tag === 'multiply' ? mul(a.n,b.n)
                : (e.tag === 'add' ? add : sub)(mul(a.n,b.d),mul(a.d,b.n));
              out.push({n,d:mul(a.d,b.d),divisors,conditions});
            }
          }
          return out;
        }
        default: return check.fail('unresolved','Rational expression outside the declared rule vocabulary','unsupported');
      }
    } finally { active.delete(e); }
  }
  let cases:{conditions:Condition[]; divisors:Divisor[]; equations:Coefficients}[] =
    [{conditions:[],divisors:[],equations:{}}];
  for (const name of extent) {
    const expressions = expand(system.equations[name],[name]);
    const next:typeof cases = [];
    for (const expr of expressions) {
      const equation = sub(mul(variable(name),expr.d),expr.n);
      for (const previous of cases) {
        check.step(1 + previous.conditions.length + previous.divisors.length + extent.length);
        next.push({equations:{...previous.equations,[name]:equation},
          conditions:[...previous.conditions,...expr.conditions],divisors:[...previous.divisors,...expr.divisors]});
      }
    }
    cases = next;
  }
  const branches:Branch[] = cases.map(({conditions,divisors,equations}) => ({
    id:JSON.stringify(conditions.map(c => [c.id,c.relation])),conditions,model:{extent,equations,divisors},
  }));
  return {branches, ring, extent};
}

export function extractRationalRecursion(system:RationalRecursionSystem, limits?:RecursionLimits):RecursionResult<Model> {
  return checking(limits,(check:Check) => structuredClone(extract(system,false,check).branches[0].model));
}
export function extractRationalRecursionCases(system:RationalRecursionSystem, limits?:RecursionLimits):RecursionResult<Branch[]> {
  return checking(limits,(check:Check) => structuredClone(extract(system,true,check).branches));
}

/** Evaluate the original equations at the supplied witness, independently of
 * the polynomial identities. An inactive alternative is not evaluated. */
function existence(system:RationalRecursionSystem, witness:Witness, check:Check) {
  const extent = check.extent(system.extent,witness);
  for (const o of extent) check.rational(witness[o]);
  const divisors:{id:string;value:Rational}[] = [];
  function evaluate(e:RationalRecursionExpression, path:string[]):Rational {
    check.depth(path.length);
    const child = (x:RationalRecursionExpression,k:string) => evaluate(x,[...path,k]);
    switch (e.tag) {
      case 'literal': return e.value;
      case 'variable': return witness[e.origin];
      case 'negate': return check.multiply(minusOne,child(e.operand,'operand'));
      case 'power': return check.power(child(e.base,'base'),e.exponent);
      case 'if-zero': return child(e.test,'test').numerator ? child(e.nonzero,'nonzero') : child(e.zero,'zero');
      default: {
        const a = child(e.left,'left'), b = child(e.right,'right');
        if (e.tag === 'add') return check.add(a,b);
        if (e.tag === 'subtract') return check.subtract(a,b);
        if (e.tag === 'multiply') return check.multiply(a,b);
        check.require(b.numerator !== 0n,'The existence witness is undefined at an original divisor');
        divisors.push({id:divisorId(path),value:b});
        return check.divide(a,b);
      }
    }
  }
  for (const origin of extent)
    check.require(!check.compare(evaluate(system.equations[origin],[origin]),witness[origin]),
      'The existence witness fails an original rational equation');
  return divisors;
}

function prove(branch:Branch, proof:CaseProof, witness:Witness, ring:Algebra, check:Check) {
  const {extent,equations,divisors} = branch.model;
  const zeros = new Map<string,Poly>(), nonzeros = new Map<string,Poly>();
  for (const guard of branch.conditions)
    (guard.relation === 'zero' ? zeros : nonzeros).set(guard.id,guard.numerator);
  const allowed = new Map(divisors.map(d => [d.id,d.numerator]));
  const generators = new Map(Object.entries(equations));
  // At any defined solution the RHS vanishes. All factors used to localise
  // the LHS must be nonzero by a genuine divisor or that specific case.
  function identity(proof:Combination, lhs:Poly) {
    let rhs:Poly = [];
    const sum = (coefficients:Coefficients, basis:Map<string,Poly>) => {
      check.require(record(coefficients),'Expected a mapping of polynomial multipliers');
      for (const [id,p] of Object.entries(coefficients)) {
        check.require(basis.has(id),'Multiplier uses a foreign equation or an unavailable zero premise');
        rhs = ring.add(rhs,ring.mul(ring.normalize(p),basis.get(id)!));
      }
    };
    const localize = (powers:Readonly<Record<string,number>>, basis:Map<string,Poly>) => {
      check.require(record(powers),'Expected a mapping of nonzero factor powers');
      for (const [id,n] of Object.entries(powers)) {
        check.require(basis.has(id) && natural(n),'Unproved nonzero premise or invalid exponent');
        lhs = ring.mul(lhs,ring.power(basis.get(id)!,n));
      }
    };
    sum(proof.coefficients,generators);
    if (proof.zeroCoefficients !== undefined) sum(proof.zeroCoefficients,zeros);
    if (proof.divisorPowers !== undefined) localize(proof.divisorPowers,allowed);
    if (proof.nonzeroPowers !== undefined) localize(proof.nonzeroPowers,nonzeros);
    check.require(!ring.sub(lhs,rhs).length,'The supplied polynomial identity is false');
  }
  const optional = ['divisorPowers','zeroCoefficients','nonzeroPowers'];
  if ('contradiction' in proof) {
    check.require(shape(proof,['id','contradiction']) && shape(proof.contradiction,['coefficients'],optional),
      'Malformed contradiction proof');
    identity(proof.contradiction,unit);
    return 'no-solution' as const;
  }
  check.require(shape(proof,['id','coordinates']) && Array.isArray(proof.coordinates) &&
    proof.coordinates.length === extent.length,'A proof must cover every rational coordinate');
  const seen = new Set<string>();
  for (const coordinate of proof.coordinates) {
    check.require(shape(coordinate,['origin','power','coefficients'],optional) && extent.includes(coordinate.origin) &&
      !seen.has(coordinate.origin) && natural(coordinate.power) && coordinate.power > 0,
      'Expected one positive-power conclusion per declared coordinate');
    seen.add(coordinate.origin);
    const difference = ring.sub(variable(coordinate.origin),constant(witness[coordinate.origin]));
    identity(coordinate,ring.power(difference,coordinate.power));
  }
  return 'coordinates' as const;
}

export function verifyRationalRecursionCertificate(system:RationalRecursionSystem,
  proof:RationalRecursionCertificate | undefined, limits?:RecursionLimits):RecursionResult<RationalRecursionSolution> {
  return checking(limits,(check:Check) => {
    const {branches:[branch],ring} = extract(system,false,check);
    if (proof === undefined) return check.fail('unresolved','An independent rational uniqueness certificate is required','unsupported');
    check.require(shape(proof,['schema','witness','coordinates']) && proof.schema === 'pollyaxis.rational-relation-uniqueness/1',
      'Unrecognised rational uniqueness certificate');
    const divisorValues = existence(system,proof.witness,check);
    prove(branch,{id:branch.id,coordinates:proof.coordinates},proof.witness,ring,check);
    const coordinateProofs = [...proof.coordinates].sort((a,b) => compare(a.origin,b.origin));
    return structuredClone({...branch.model, theorem:'rational-witness-and-localised-polynomial-coordinate-identities' as const,
      solution:proof.witness,coordinateProofs,divisorValues});
  });
}

export function verifyRationalRecursionCasesCertificate(system:RationalRecursionSystem,
  proof:RationalCasesRecursionCertificate | undefined, limits?:RecursionLimits):RecursionResult<CasesSolution> {
  return checking(limits,(check:Check) => {
    const {branches,ring} = extract(system,true,check);
    if (proof === undefined) return check.fail('unresolved','An exhaustive rational cases certificate is required','unsupported');
    check.require(shape(proof,['schema','witness','cases']) && proof.schema === 'pollyaxis.rational-cases-uniqueness/1' &&
      Array.isArray(proof.cases) && proof.cases.length === branches.length,'Incomplete or malformed rational cases certificate');
    existence(system,proof.witness,check);
    const byId = new Map<string,CaseProof>();
    for (const part of proof.cases) {
      check.require(record(part) && typeof part.id === 'string' && !byId.has(part.id),'Repeated or malformed case');
      byId.set(part.id,part);
    }
    const cases = branches.map(branch => {
      const part = byId.get(branch.id);
      check.require(part,'The proof omitted a required joint case');
      return {...branch,conclusion:prove(branch,part,proof.witness,ring,check)};
    });
    return structuredClone({theorem:'rational-witness-and-exhaustive-case-identities' as const,solution:proof.witness,cases});
  });
}
