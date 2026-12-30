import type {SourceExecutionOutcome} from '../src/lib/pollyaxis/runner.ts';

export type ExecutionExitCode=0|2|3|4|5;
export type ExecutionExitObservation=Pick<SourceExecutionOutcome,'id'|'status'|'exitCode'>;
const severity:Readonly<Record<ExecutionExitCode,number>>={0:0,5:1,3:2,2:3,4:4};

/** Command failures remain reportable independently of a request's lifetime. */
export function combineExecutionExitCodes(left:ExecutionExitCode,right:ExecutionExitCode):ExecutionExitCode {
 return severity[right]>severity[left]?right:left;
}

/** An observation history is not a set of simultaneously pending requests.
 * Later observations of the same request supersede its earlier checkpoint for
 * process status, while every independently identified request still counts.
 */
export function finalExecutionExitCode(history:Iterable<ExecutionExitObservation>,commandExitCode:ExecutionExitCode=0):ExecutionExitCode {
 const latest=new Map<string,ExecutionExitObservation>();
 for(const observation of history)latest.set(observation.id,observation);
 let exit=commandExitCode;
 for(const observation of latest.values())exit=combineExecutionExitCodes(exit,observation.status==='continuing'?3:observation.exitCode??0);
 return exit;
}
