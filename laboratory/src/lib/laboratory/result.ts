import { createHash } from "node:crypto";
import { laboratoryDigestText } from "./request-identity.ts";
import { diagnostic } from "../pollyaxis/diagnostics.ts";
import type { AnalysisStatus, LaboratoryRequest, LaboratoryResult, StationAnalysis } from "./types.ts";

export function laboratoryInputDigest(request: Pick<LaboratoryRequest, "station" | "input">): string {
  return createHash("sha256").update(laboratoryDigestText(request.station, request.input), "utf8").digest("hex");
}

export function laboratoryResult(request: LaboratoryRequest, analysis: StationAnalysis): LaboratoryResult {
  return { ...analysis, schema: "pollyaxis.laboratory-result/1", id: request.id, station: request.station,
    inputDigest: laboratoryInputDigest(request), specification: "0.32.4", sourceProfile: "0.32.1", unicode: "18.0.0" };
}

export function interruptedResult(request: LaboratoryRequest, status: Extract<AnalysisStatus, "cancelled" | "unresolved" | "engine-failure" | "invalid">, reason: string): LaboratoryResult {
  const code = status === "unresolved" ? "E_ANALYSIS_LIMIT" : status === "invalid" ? "E_LAB_INPUT" : "E_ENGINE";
  const diagnostics = status === "cancelled" ? [] : [diagnostic(`station:${request.station}`, { start: 0, end: 0, line: 1, column: 0 }, code,
    "engine", status === "invalid" ? "established-invalidity" : status, reason)];
  if (status === "unresolved") diagnostics[0].capability = {kind:"resource-limit",detail:reason};
  return laboratoryResult(request, { status, summary: reason, mechanism: "Pollyaxis laboratory request worker",
    diagnostics,
    obligations: [], data: { cancellation: status === "cancelled" ? { requested: true, externalEffects: "none" } : undefined },
    scope: "This request runs local analysis without external providers. Interruption establishes no mathematical result." });
}

/** Reports contain data only. Private engine authority, callbacks and host collections are not a wire encoding. */
export function encodeLaboratoryResult(result: LaboratoryResult): string {
  return JSON.stringify(result, (_key, value: unknown) => {
    if (typeof value === "bigint") return { type: "Integer", decimal: value.toString() };
    if (typeof value === "function" || typeof value === "symbol" || value instanceof Map || value instanceof Set) throw new Error("The station returned a non-data value instead of a report.");
    if (typeof value === "number" && !Number.isFinite(value)) throw new Error("The station returned a non-finite report number.");
    return value;
  });
}
