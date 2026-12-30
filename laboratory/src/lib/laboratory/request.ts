import { SourceError, validateUtf8 } from "../pollyaxis/source.ts";
import { ANALYSIS_STATIONS, type LaboratoryRequest } from "./types.ts";

export function validateLaboratoryRequest(value: unknown): LaboratoryRequest {
  if (!value || typeof value !== "object" || Array.isArray(value)) throw new Error("A laboratory request must be an object.");
  const request = value as Record<string, unknown>;
  if (Object.keys(request).sort().join(",") !== "id,input,station") throw new Error("A laboratory request requires exactly id, input and station.");
  if (typeof request.id !== "string" || !/^[A-Za-z0-9_-]{16,128}$/.test(request.id)) throw new Error("The request identity is invalid.");
  if (typeof request.station !== "string" || !ANALYSIS_STATIONS.includes(request.station as LaboratoryRequest["station"])) throw new Error("Unknown laboratory station.");
  if (typeof request.input !== "string") throw new Error("Laboratory input must be exact text.");
  if (request.input.length > 1_000_000) throw new Error("Laboratory input exceeds the transport limit of one million characters.");
  return request as LaboratoryRequest;
}

export function validateCancellation(value: unknown): { id: string } {
  if (!value || typeof value !== "object" || Array.isArray(value)) throw new Error("A cancellation requires a request identity.");
  const item = value as Record<string, unknown>;
  if (Object.keys(item).join(",") !== "id" || typeof item.id !== "string" || !/^[A-Za-z0-9_-]{16,128}$/.test(item.id)) throw new Error("Invalid cancellation identity.");
  return { id: item.id };
}

export function requestEncodingError(bytes: Uint8Array) {
  try {
    validateUtf8(bytes);
  } catch (error) {
    if (!(error instanceof SourceError)) throw error;
    return { code: "E_TRANSPORT_ENCODING", message: error.message,
      primary: { source: "request-body", span: error.span } };
  }
}
