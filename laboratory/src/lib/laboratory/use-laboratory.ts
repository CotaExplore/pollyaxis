import { useEffect, useRef, useState } from "react";
import { laboratoryDigestText } from "./request-identity.ts";
import { cancelLaboratory, runLaboratory } from "./functions.ts";
import type { AnalysisStation, LaboratoryRequest, LaboratoryResult } from "./types.ts";

export type LaboratoryAnalysis = { result: LaboratoryResult | undefined; running: boolean; cancelling: boolean; error?: string; run: () => Promise<void>; cancel: () => Promise<void> };
type Active = LaboratoryRequest & { generation: number; digest?: string };
type State = { station: AnalysisStation; input: string; generation: number; id: string; running: boolean; cancelling: boolean; result?: LaboratoryResult; error?: string };

export async function browserInputDigest(station: AnalysisStation, input: string): Promise<string> {
  const hash = await crypto.subtle.digest("SHA-256", new TextEncoder().encode(laboratoryDigestText(station, input)));
  return Array.from(new Uint8Array(hash), (byte) => byte.toString(16).padStart(2, "0")).join("");
}

export function useLaboratory(station: AnalysisStation, input: string): LaboratoryAnalysis {
  const current = useRef({ station, input, generation: 0 });
  // Returning to earlier text is still a new edit. It must not revive that
  // text's completed result or its now-cancelled pending state.
  if (current.current.station !== station || current.current.input !== input) {
    current.current = { station, input, generation: current.current.generation + 1 };
  }
  const generation = current.current.generation;
  const active = useRef<Active | undefined>(undefined);
  const [state, setState] = useState<State>({ station, input, generation, id: "", running: false, cancelling: false });

  useEffect(() => () => {
    const request = active.current;
    if (request?.generation === generation) {
      active.current = undefined;
      void cancelLaboratory({ data: { id: request.id } }).catch(() => undefined);
    }
  }, [generation]);

  function isCurrent(request: Active): boolean {
    return active.current?.id === request.id && current.current.generation === request.generation && current.current.station === request.station && current.current.input === request.input;
  }

  function accept(request: Active, encoded: string): void {
    if (!isCurrent(request)) return;
    const result = JSON.parse(encoded) as LaboratoryResult;
    if (result.schema !== "pollyaxis.laboratory-result/1" || result.id !== request.id || result.station !== request.station || result.inputDigest !== request.digest || !Array.isArray(result.diagnostics)) throw new Error("The returned analysis does not identify this exact input and request.");
    active.current = undefined;
    setState({ station: request.station, input: request.input, generation: request.generation, id: request.id, running: false, cancelling: false, result });
  }

  async function run(): Promise<void> {
    if (current.current.generation !== generation) return;
    const old = active.current;
    if (old) void cancelLaboratory({ data: { id: old.id } }).catch(() => undefined);
    const request: Active = { id: crypto.randomUUID(), station, input, generation };
    active.current = request;
    setState({ station, input, generation, id: request.id, running: true, cancelling: false });
    try {
      request.digest = await browserInputDigest(station, input);
      if (!isCurrent(request)) return;
      const encoded = await runLaboratory({ data: { id: request.id, station, input } });
      accept(request, encoded);
    } catch (error) {
      if (!isCurrent(request)) return;
      active.current = undefined;
      setState({ station, input, generation, id: request.id, running: false, cancelling: false, error: error instanceof Error ? error.message : String(error) });
    }
  }

  async function cancel(): Promise<void> {
    if (current.current.generation !== generation) return;
    const request = active.current;
    if (!request || request.generation !== generation) return;
    setState((value) => ({ ...value, cancelling: true }));
    try {
      const response = JSON.parse(await cancelLaboratory({ data: { id: request.id } })) as { result?: string };
      if (response.result) accept(request, response.result);
    } catch (error) {
      if (isCurrent(request)) setState((value) => ({ ...value, cancelling: false, error: `Cancellation could not be confirmed: ${error instanceof Error ? error.message : String(error)}` }));
    }
  }

  const matches = state.generation === generation && state.station === station && state.input === input;
  return { result: matches ? state.result : undefined, running: matches && state.running, cancelling: matches && state.cancelling,
    error: matches ? state.error : undefined, run, cancel };
}
