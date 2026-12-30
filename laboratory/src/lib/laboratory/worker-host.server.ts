import { Worker } from "node:worker_threads";
import { existsSync } from "node:fs";
import { encodeLaboratoryResult, interruptedResult } from "./result.ts";
import { validateLaboratoryRequest } from "./request.ts";
import type { LaboratoryRequest } from "./types.ts";

type Running = { cancel: () => string };
type Completed = { at: number; result: string };
const running = new Map<string, Running>();
const completed = new Map<string, Completed>();
const cancelledBeforeStart = new Map<string, number>();
const KEEP_MS = 60_000;
export const LABORATORY_BUDGET_MS = 30_000;

function prune(): void {
  const oldest = Date.now() - KEEP_MS;
  for (const [id, value] of completed) if (value.at < oldest) completed.delete(id);
  for (const [id, at] of cancelledBeforeStart) if (at < oldest) cancelledBeforeStart.delete(id);
  while (completed.size > 32) completed.delete(completed.keys().next().value!);
  while (cancelledBeforeStart.size > 128) cancelledBeforeStart.delete(cancelledBeforeStart.keys().next().value!);
}

function remember(id: string, result: string): string {
  completed.set(id, { at: Date.now(), result });
  prune();
  return result;
}

export async function runLaboratoryWorker(input: LaboratoryRequest): Promise<string> {
  const request = validateLaboratoryRequest(input);
  prune();
  if (running.has(request.id) || completed.has(request.id)) return encodeLaboratoryResult(interruptedResult(request, "invalid", "This request identity has already been used."));
  if (cancelledBeforeStart.delete(request.id)) return remember(request.id, encodeLaboratoryResult(interruptedResult(request, "cancelled", "Analysis was cancelled before it started.")));
  if (running.size >= 4) return remember(request.id, encodeLaboratoryResult(interruptedResult(request, "unresolved", "The four local analysis workers are occupied. No judgement has been made.")));
  // Production SSR chunks sit beside _native; source execution uses the retained tree.
  // Resolve from this module so a detached application never needs the build directory.
  const file = [new URL("../_native/tools/laboratory-worker.ts", import.meta.url),
    new URL("../../../tools/laboratory-worker.ts", import.meta.url)].find(candidate => existsSync(candidate));
  if (!file) return remember(request.id, encodeLaboratoryResult(interruptedResult(request, "engine-failure", "The native laboratory worker is unavailable in this installation.")));
  return new Promise<string>((resolveResult) => {
    let worker: Worker;
    try { worker = new Worker(file, { workerData: request, execArgv: ["--experimental-strip-types"], resourceLimits: { maxOldGenerationSizeMb: 512 } }); }
    catch (error) { resolveResult(remember(request.id, encodeLaboratoryResult(interruptedResult(request, "engine-failure", String(error))))); return; }
    let finished = false;
    const finish = (result: string): string => {
      if (finished) return completed.get(request.id)?.result ?? result;
      finished = true;
      clearTimeout(timer);
      running.delete(request.id);
      remember(request.id, result);
      void worker.terminate();
      resolveResult(result);
      return result;
    };
    const timer = setTimeout(() => finish(encodeLaboratoryResult(interruptedResult(request, "unresolved", "Analysis exceeded the configured 30 second worker budget. This is not a proof of failure or divergence."))), LABORATORY_BUDGET_MS);
    running.set(request.id, { cancel: () => finish(encodeLaboratoryResult(interruptedResult(request, "cancelled", "Local analysis was cancelled. No mathematical outcome is asserted."))) });
    worker.once("message", (value: unknown) => {
      if (typeof value !== "string") { finish(encodeLaboratoryResult(interruptedResult(request, "engine-failure", "The worker returned an invalid report."))); return; }
      try {
        const report = JSON.parse(value) as { id?: unknown; station?: unknown; schema?: unknown };
        if (report.id !== request.id || report.station !== request.station || report.schema !== "pollyaxis.laboratory-result/1") throw new Error("Mismatched worker report identity.");
        finish(value);
      } catch (error) { finish(encodeLaboratoryResult(interruptedResult(request, "engine-failure", String(error)))); }
    });
    worker.once("error", (error) => finish(encodeLaboratoryResult(interruptedResult(request, "engine-failure", error.message))));
    worker.once("exit", (code) => { if (!finished) finish(encodeLaboratoryResult(interruptedResult(request, "engine-failure", `The analysis worker exited without a report (code ${code}).`))); });
  });
}

export function cancelLaboratoryWorker(id: string): string {
  prune();
  const active = running.get(id);
  if (active) return JSON.stringify({ status: "cancelled", id, result: active.cancel() });
  const done = completed.get(id);
  if (done) return JSON.stringify({ status: "completed", id, result: done.result });
  cancelledBeforeStart.set(id, Date.now());
  prune();
  return JSON.stringify({ status: "requested", id });
}
