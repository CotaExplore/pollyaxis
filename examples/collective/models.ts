/** Engineering and computing. Adapted from the Pollyaxis Task 25 collective execution test. */
import test from 'node:test';
import assert from 'node:assert/strict';
import { loadUnicode18 } from '../../src/lib/pollyaxis/unicode18.ts';
import { prepareSourceExecution, runSourceExecution, type PreparedSourceExecution, type SourceExecutionRequest } from '../../src/lib/pollyaxis/runner.ts';
import { createExecutionRuntime, bindExecutionConfiguration, bindExecutionContribution, readExecutionCommitOutcome, type NativeExecutionRuntime } from '../../src/lib/pollyaxis/source-execution.ts';
import { executionInterfaces } from '../../src/lib/pollyaxis/execution-interfaces.ts';
import { emptyConfiguration, evidenceDependency, evidenceDependencyStatement, executionDigest, executionEstablished, executionFailure, executionReferenceKey, NativeExecutionMachine, type ChangeContribution, type ConfigurationData, type ExecutionResult, type RuntimeEvidence, type RuntimeOccurrence } from '../../src/lib/pollyaxis/execution.ts';
import { executionFixtureAuthority } from '../../src/lib/pollyaxis/execution.test-helpers.ts';
import { encodeWireValue, type WireValue } from '../../src/lib/pollyaxis/value-codec.ts';
import { nativeValueType, standardOrigin, type NativeValue } from '../../src/lib/pollyaxis/interfaces.ts';
import { admittedAxisReference, bindDimensionalObject, dimensionalEstablished, dimensionalFailure, domainPolicy, enumerateDimensionalSpace, finiteJointDomain, identified, makeFiniteDomain, makeJointDomain, makeDimensionalSpace, makeDimensionalValues, product, resolveDimensionalObject, subspace, tabulateDimensionalValues, type DimensionalEnvironment, type DimensionalResult, type DimensionalSpace } from '../../src/lib/pollyaxis/dimensions.ts';
import { alignedPresence, selectDimensionalCorrespondence, type PairingEvidence } from '../../src/lib/pollyaxis/correspondence.ts';

const tables = loadUnicode18('src/lib/pollyaxis/unicode18-data');
const environment = executionInterfaces();
const sourceId = 'cover.plyx';
const integer = (value: number): NativeValue => ({ tag: 'integer', value: BigInt(value) });
import {readFileSync} from 'node:fs';
const source=readFileSync(new URL('./cover.plyx',import.meta.url),'utf8');
let preparedPromise: Promise<PreparedSourceExecution> | undefined;
async function prepare() {
  preparedPromise ??= prepareSourceExecution([{ id: sourceId, source }], tables, environment);
  const prepared = await preparedPromise;
  assert.equal(prepared.status, 'prepared', JSON.stringify(prepared.diagnostics));
  return prepared;
}
function request(prepared: PreparedSourceExecution, runtime: NativeExecutionRuntime, entry: string, args: NativeValue[], id: string): SourceExecutionRequest {
  return { id, entry, profile: prepared.profile, normativeSpecification: prepared.normativeSpecification, sourceDigests: { ...prepared.sourceDigests }, interfaceDigests: { ...prepared.interfaceDigests }, arguments: args.map(value => encodeWireValue(value, runtime.valueCodec)), providerProfiles: { ...runtime.providerProfiles }, providerTrust: [...runtime.allowedTrust] };
}
function established<T>(result: ExecutionResult<T> | DimensionalResult<T>): T {
  assert.equal(result.status, 'established', result.reason);
  return result.value!;
}
async function change(runtime: NativeExecutionRuntime, contributions: ChangeContribution[], after: ConfigurationData, id: string, entry = contributions.length === 1 ? 'single' : contributions.length === 2 ? 'pair' : 'triple') {
  const prepared = await prepare();
  const before = runtime.machine.current();
  const args = [established(bindExecutionConfiguration(runtime, before)), ...contributions.map(part => established(bindExecutionContribution(runtime, part))), established(bindExecutionConfiguration(runtime, after))];
  const result = await runSourceExecution(prepared, request(prepared, runtime, entry, args, id), { runtime });
  assert.equal(result.status, 'completed', JSON.stringify({ reason: result.reason, diagnostics: result.diagnostics }));
  const returned = runtime.valueCodec.decode(result.value as never, '$');
  return { outcome: established(readExecutionCommitOutcome(runtime, returned)), result, before };
}
const part = (f: ReturnType<typeof executionFixtureAuthority>, occurrence: string, operation = occurrence): ChangeContribution => ({ occurrence, operation: f.ref(operation), arguments: [], resourceUses: [] });
const numberAt = (data: ConfigurationData, key: string): bigint => { const value = data.values[key]; if (value.tag !== 'integer') throw new Error(`Expected exact Integer at ${key}`); return value.value; };


type Model = {
  name: string, keys: string[], initial: number[], good: number[], bad: number[],
  admits: (a:bigint,b:bigint)=>boolean
};
const models: Model[] = [
 {name:'balance', keys:['front','rear'], initial:[400,600], good:[440,660], bad:[410,690],
  admits:(f,r)=>f+r>=1000n && 60n*f===40n*r},
 {name:'roles', keys:['author','reviewer'], initial:[17,51], good:[51,17], bad:[51,98],
  admits:(a,b)=>[17n,51n].includes(a)&&[17n,51n].includes(b)&&a!==b},
 {name:'beam', keys:['position','right'], initial:[1,25], good:[3,75], bad:[3,60],
  admits:(x,r)=>x>=0n && x<=4n && 4n*r===100n*x},
 {name:'robot', keys:['left','right'], initial:[-20,20], good:[-30,30], bad:[-30,25],
  admits:(l,r)=>l<r && l+r===0n},
 {name:'circuit', keys:['branchA','branchB'], initial:[4,6], good:[7,3], bad:[9,1],
  admits:(a,b)=>a+b===10n && a>=0n && b>=0n && a<=8n && b<=8n},
 {name:'protocol', keys:['writer','reader'], initial:[1,1], good:[2,2], bad:[2,3],
  admits:(w,r)=>w===r && [1n,2n].includes(w)},
 {name:'features', keys:['columnOrder','coefficientOrder'], initial:[12,12], good:[21,21], bad:[21,99],
  admits:(c,w)=>c===w && [12n,21n].includes(c)},
 {name:'field', keys:['west','east'], initial:[12,20], good:[14,18], bad:[18,14],
  admits:(w,e)=>(w===12n && e===20n)||(w===14n && e===18n)},
 {name:'equations', keys:['x','y'], initial:[2,3], good:[3,2], bad:[4,1],
  admits:(x,y)=>x+y===5n && x*y===6n}
];
test('Complete proposals', async () => {
 for (const {name,keys,initial,good,bad,admits} of models) {
  assert.ok(admits(BigInt(initial[0]),BigInt(initial[1])));
  for (const target of [good,bad]) {
    const blocked=target===bad;
    const entry='pair';
    const f = executionFixtureAuthority(name+':'+target.join('-')), observed: ConfigurationData[] = [];
    f.defaults({ meaning: candidate => {
      observed.push(machine.current().data);
      const [a,b] = keys.map(key => numberAt(candidate.after, key));
      return admits(a,b) ? executionEstablished(true) : executionFailure('refuted','Proposed pair violates the model');
    }, preservation: candidate => {
      const changed = keys.filter(key => numberAt(candidate.before.data, key) !== numberAt(candidate.after, key));
      const declared = candidate.description.map(item => item.operation.origin).sort();
      return executionDigest(changed.sort()) === executionDigest(declared) ? executionEstablished(true) : executionFailure('refuted', 'The complete variation boundary differs from its declared contributions');
    } });
    const machine: NativeExecutionMachine = f.machine({ values: Object.fromEntries(keys.map((key, i) => [key, integer(initial[i])])) });
    const runtime = createExecutionRuntime(machine, { native: { environment, scope: f.scope } }), before = machine.current();
    for (let mask = 1; mask < 3; mask++) {
      const selected = keys.filter((_key, i) => mask & (1 << i));
      const after = { ...before.data, values: Object.fromEntries(keys.map((key, i) => [key, integer(mask & (1 << i) ? target[i] : initial[i])])) };
      const result = await change(runtime, selected.map(key => part(f, `proper:${mask}:${key}`, key)), after, `${entry}:proper:${mask}`);
      assert.equal(result.outcome.status, 'refuted');
      assert.equal(machine.current(), before);
      assert.equal(machine.transitions().length, 0);
    }
    const after = { ...before.data, values: Object.fromEntries(keys.map((key, i) => [key, integer(target[i])])) };
    const result = await change(runtime, keys.map(key => part(f, `joint:${key}`, key)), after, `${entry}:whole`, entry);

    console.log(name,target,'singles refuted; pair',result.outcome.status,'transitions',machine.transitions().length);
    assert.equal(result.outcome.status,blocked?'refuted':'established');
    assert.equal(machine.transitions().length,blocked?0:1);
    assert.deepEqual(keys.map(key=>Number(numberAt(machine.current().data,key))),blocked?initial:target);
    assert.ok(observed.length && observed.every(snapshot=>snapshot===before.data));
  }
 }
});
