/** One construct-specific identity rule for the total → mean example in
 * consolidated research §6. The authenticated machine supplies the snapshots,
 * origin freshness and publication checks. Nothing here admits its own law. */
import {
  executionDigest, executionEstablished, executionFailure, executionFreeze,
  executionLawApplicable, executionReferenceKey as key, sameExecutionReference as same,
  validExecutionReference, type ExecutionChecker, type ExecutionLawDescription,
  type RuntimeTerm
} from './execution.ts';
import { standardOrigin, type NativeReference, type NativeValue } from './interfaces.ts';

export type MigrationProfile = {
  subject: NativeReference; kind: NativeReference; directionKind: NativeReference;
  domain: NativeReference; aggregate: NativeReference;
  total: NativeReference; mean: NativeReference;
  extend: NativeReference; convert: NativeReference;
  continuity: NativeReference; checker: NativeReference;
};
type Rational = Extract<NativeValue, {tag:'rational'}>;
const type = '@' + standardOrigin('Core','Rational');
const equal = (a:unknown,b:unknown) => executionDigest(a) === executionDigest(b);
const reject = (reason:string) => executionFailure<boolean>('refuted',reason,'migration');
const unknown = (reason:string) => executionFailure<boolean>('unresolved',reason,'migration');
const text = (value:string) => ({tag:'text',value});
const isScalar = (t:RuntimeTerm): t is RuntimeTerm & {value:Rational;identity:NativeReference} =>
  t.type === type && t.applicable && !!t.identity && t.value?.tag === 'rational';

/** Bind one independently selected, scoped subject, kind, q, old and new
 * conditions and operation vocabulary to the statement submitted for admission. */
export function totalMeanMigration(input:MigrationProfile) {
  const p = executionFreeze(input), scope = p.subject.scope;
  const roles = [p.subject,p.kind,p.directionKind,p.domain,p.aggregate,p.total,p.mean,p.extend,p.convert,p.continuity,p.checker];
  if (roles.some(r => !validExecutionReference(r) || r.scope !== scope) ||
      new Set(roles.map(r=>r.origin)).size !== roles.length)
    throw new TypeError('Migration needs distinct, exact references in one scope');
  const sourceDigest = executionDigest(['total-mean/v1',p]);
  const description:ExecutionLawDescription = executionFreeze({
    purpose:'continuity', reference:p.continuity, checker:p.checker,
    consumerScopes:[scope], sourceDigest, statement:{tag:'atom',origin:'total-mean:'+sourceDigest}
  });
  const evaluate:ExecutionChecker['evaluate'] = (change,law,consumer) => {
    const start = change.before.data, end = change.after;
    if (consumer.scope !== scope || law.key !== executionDigest(description) ||
        !start.conditions.some(r => same(r,p.continuity)))
      return unknown('No applicable initial continuity rule');
    const index = start.occurrences.findIndex(o => same(o.reference,p.subject));
    const old = start.occurrences[index], next = end.occurrences[index];
    if (!old || !next || !same(old.kind,p.kind) || !old.exists || old.activity !== 'active' ||
        old.state?.tag !== 'text') return reject('This migration requires the active identified aggregate');
    if (old.participationStatus === 'unresolved') return unknown('Participation is unresolved');
    const q = old.terms[0], q1 = next.terms[0];
    if (!q || !isScalar(q) || q.origin !== 'q' || !same(q.identity,p.aggregate) ||
        !same(q.domain,p.domain) || !q.condition || !same(q.condition,p.total))
      return reject('Starting aggregate, domain or total condition differs');
    for (const ref of [p.total,p.mean]) {
      const authority = consumer.laws[key(ref)];
      if (!authority || !same(authority.reference,ref) || authority.purpose !== 'governance')
        return unknown('Missing independent governance authority');
      const availability = executionLawApplicable(authority,consumer);
      if (availability.status !== 'established') return availability;
    }
    // The complete description has two jointly interpreted parts. Order here
    // binds syntax only. There is no intermediate configuration.
    const [extend,convert] = change.description;
    if (change.description.length !== 2 || extend.creates?.length !== 2)
      return reject('Extension and conversion must be proposed together');
    const [axis,coordinate] = extend.creates;
    const [subject,label,a] = extend.arguments;
    if (label?.tag !== 'text' || !label.value || a?.tag !== 'rational' ||
        !equal(subject,text(key(p.subject))) ||
        !equal(change.description,[
          {occurrence:extend.occurrence,operation:p.extend,arguments:[subject,label,a],resourceUses:[],creates:[axis,coordinate]},
          {occurrence:convert.occurrence,operation:p.convert,arguments:[subject,text(key(p.aggregate)),text(key(p.total)),text(key(p.mean))],resourceUses:[]}
        ])) return reject('Unmatched migration description');
    const directions = start.nominalIdentities ?? [];
    if (old.terms.length !== directions.length+1)
      return reject('Coordinate extent differs from the direction extent');
    // A closed representation of the finite family, one independent term per
    // direction, followed by cross-multiplication over canonical rationals.
    let n = 0n, d = 1n;
    for (const [i,dir] of directions.entries()) {
      const term = old.terms[i+1];
      if (!same(dir.kind,p.directionKind) || dir.type !== 'Direction' || dir.description.tag !== 'text' ||
          !isScalar(term) || term.origin !== key(dir.reference) || !same(term.domain,p.domain) ||
          term.condition !== undefined)
        return reject('Coordinate does not denote the declared direction and domain');
      n = n*term.value.denominator + term.value.numerator*d;
      d *= term.value.denominator;
    }
    if (n*q.value.denominator !== q.value.numerator*d)
      return reject('Initial total is false');
    if (!q1 || !isScalar(q1) ||
        (q.value.numerator*a.denominator + a.numerator*q.value.denominator)*q1.value.denominator !==
        BigInt(directions.length+1)*q1.value.numerator*q.value.denominator*a.denominator)
      return reject('New aggregate fails exact transfer');
    const added:RuntimeTerm = {origin:key(axis),type,identity:coordinate,domain:p.domain,applicable:true,value:a};
    const replacement = {...old,terms:[{...q,condition:p.mean,value:q1.value},...old.terms.slice(1),added]};
    const frame = {...start,
      occurrences:start.occurrences.map((o,i)=>i===index?replacement:o),
      nominalIdentities:[...directions,{reference:axis,kind:p.directionKind,type:'Direction',description:label}]
    };
    if (!equal(end,frame)) return reject('The proposed result violates the migration frame');
    return executionEstablished(true);
  };
  return {description,evaluate};
}
