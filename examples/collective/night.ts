/** Observatory runs. Adapted from the Pollyaxis Task 25 collective execution test. */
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

import {ask} from './night-query.mjs'
test('Night allocations', async () => {
  const pairs=await ask('night.json')
  assert.equal(pairs.length,3)
  console.log('Plans returned by Night:',pairs.length)
  const initial=[1,4,1],keys=['x','y','z']
  for (const [target,reserved,expected] of [[[2,2,2],2,true],[[2,2,2],3,false],[[3,0,3],0,true],[[2,1,3],0,false]] as const) {
    const blocked=!expected,entry='triple';
    const f=executionFixtureAuthority('night:'+reserved+':'+target.join('-')), observed:ConfigurationData[]=[];
    f.defaults({meaning:candidate=>{
      observed.push(machine.current().data)
      const [m,a,z0]=keys.map(key=>numberAt(candidate.after,key))
      if (!pairs.some(([x,y,z])=>x===m && y===a && z===z0))return executionFailure('refuted','Outside the queried allocations')
      if (a<BigInt(reserved)) return executionFailure('refuted','Insufficient calibration')
      return executionEstablished(true)
    }, preservation: candidate => {
      const changed = keys.filter(key => numberAt(candidate.before.data, key) !== numberAt(candidate.after, key));
      const declared = candidate.description.map(item => item.operation.origin).sort();
      return executionDigest(changed.sort()) === executionDigest(declared) ? executionEstablished(true) : executionFailure('refuted', 'The complete variation boundary differs from its declared contributions');
    } });
    const machine: NativeExecutionMachine = f.machine({ values: Object.fromEntries(keys.map((key, i) => [key, integer(initial[i])])) });
    const runtime = createExecutionRuntime(machine, { native: { environment, scope: f.scope } }), before = machine.current();
    for (let mask = 1; mask < 7; mask++) {
      const selected = keys.filter((_key, i) => mask & (1 << i));
      const after = { ...before.data, values: Object.fromEntries(keys.map((key, i) => [key, integer(mask & (1 << i) ? target[i] : initial[i])])) };
      const result = await change(runtime, selected.map(key => part(f, `proper:${mask}:${key}`, key)), after, `${entry}:proper:${mask}`);
      console.log(selected.join('+'),result.outcome.status);assert.equal(result.outcome.status, 'refuted');
      assert.equal(machine.current(), before);
      assert.equal(machine.transitions().length, 0);
    }
    const after = { ...before.data, values: Object.fromEntries(keys.map((key, i) => [key, integer(target[i])])) };
    const result = await change(runtime, keys.map(key => part(f, `joint:${key}`, key)), after, `${entry}:whole`, entry);

    console.log('minimum calibration',reserved,'proposal',target,'triple',result.outcome.status,'transitions',machine.transitions().length,'current',keys.map(key=>Number(numberAt(machine.current().data,key))));
    assert.equal(result.outcome.status,blocked?'refuted':'established');
    assert.equal(machine.transitions().length,blocked?0:1);
    assert.deepEqual(keys.map(key=>Number(numberAt(machine.current().data,key))),blocked?initial:target);
    assert.ok(observed.length && observed.every(snapshot=>snapshot===before.data));
  }
});
