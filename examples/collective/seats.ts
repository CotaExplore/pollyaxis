/** Two tickets, one change. Run from the repository root. */
import test from 'node:test';
import assert from 'node:assert/strict';
import { loadUnicode18 } from '../../src/lib/pollyaxis/unicode18.ts';
import { prepareSourceExecution, runSourceExecution, type PreparedSourceExecution, type SourceExecutionRequest } from '../../src/lib/pollyaxis/runner.ts';
import { createExecutionRuntime, bindExecutionConfiguration, bindExecutionContribution, readExecutionCommitOutcome, type NativeExecutionRuntime } from '../../src/lib/pollyaxis/source-execution.ts';
import { executionInterfaces } from '../../src/lib/pollyaxis/execution-interfaces.ts';
import { executionDigest, executionEstablished, executionFailure, NativeExecutionMachine, type ChangeContribution, type ConfigurationData, type ExecutionResult } from '../../src/lib/pollyaxis/execution.ts';
import { executionFixtureAuthority } from '../../src/lib/pollyaxis/execution.test-helpers.ts';
import { encodeWireValue } from '../../src/lib/pollyaxis/value-codec.ts';
import { type NativeValue } from '../../src/lib/pollyaxis/interfaces.ts';
import type { DimensionalResult } from '../../src/lib/pollyaxis/dimensions.ts';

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
async function change(runtime: NativeExecutionRuntime, contributions: ChangeContribution[], after: ConfigurationData, id: string, entry = contributions.length === 1 ? 'single' : 'pair') {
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

test('Exchange two seats without a double booking', async () => {
  const f = executionFixtureAuthority('tickets');
  const tickets = ['first', 'second'];
  const seats = (data: ConfigurationData) => tickets.map(k => numberAt(data,k));
  const observed: ConfigurationData[] = [];
  f.defaults({
    meaning: candidate => {
      observed.push(machine.current().data);
      const [a,b] = seats(candidate.after);
      return (a === 1n && b === 2n) || (a === 2n && b === 1n)
        ? executionEstablished(true)
        : executionFailure('refuted','Each seat must appear exactly once');
    },
    preservation: candidate => {
      const changed = tickets.filter(k => numberAt(candidate.before.data,k) !== numberAt(candidate.after,k));
      const declared = candidate.description.map(item => item.operation.origin);
      return executionDigest(changed.sort()) === executionDigest(declared.sort())
        ? executionEstablished(true)
        : executionFailure('refuted','The proposal must name exactly the changed tickets');
    }
  });
  const values = (a:number,b:number) => ({first:integer(a),second:integer(b)});
  const machine: NativeExecutionMachine = f.machine({values:values(1,2)});
  const runtime = createExecutionRuntime(machine,{native:{environment,scope:f.scope}});
  const before = machine.current();
  // Seat A is 1 and seat B is 2.
  for (const [label,keys,a,b] of [
    ['First ticket only',['first'],2,2],
    ['Second ticket only',['second'],1,1],
    ['Both tickets',tickets,2,1]
  ] as const) {
    const after = {...before.data,values:values(a,b)};
    const result = await change(runtime,keys.map(k => part(f,label+':'+k,k)),after,label);
    const both = keys.length === 2;
    assert.equal(result.outcome.status,both ? 'established' : 'refuted');
    assert.equal(machine.transitions().length,both ? 1 : 0);
    if (!both) assert.equal(machine.current(),before);
    const current = seats(machine.current().data);
    assert.deepEqual(current,both ? [2n,1n] : [1n,2n]);
    console.log(label, result.outcome.status, 'Current seats', current.map(n => n===1n?'A':'B').join(', '));
  }
  assert.ok(observed.length && observed.every(snapshot => snapshot === before.data));
});
