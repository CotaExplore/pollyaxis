import type { Diagnostic } from "../pollyaxis/diagnostics.ts";

export const ANALYSIS_STATIONS = ["order", "axes", "collective", "joint", "evidence", "logic", "align", "calls"] as const;
export type AnalysisStation = (typeof ANALYSIS_STATIONS)[number];
export type AnalysisStatus = "established" | "refuted" | "invalid" | "ambiguous" | "contradictory" | "unresolved" | "application-failure" | "continuing" | "engine-failure" | "cancelled";
export type StationAnalysis = {
  status: AnalysisStatus;
  summary: string;
  mechanism: string;
  diagnostics: Diagnostic[];
  obligations: unknown[];
  data: Record<string, unknown>;
  scope: string;
  limitations?: string[];
  sourceDocuments?: { id: string; text: string }[];
};
export type LaboratoryRequest = { id: string; station: AnalysisStation; input: string };
export type LaboratoryResult = StationAnalysis & {
  schema: "pollyaxis.laboratory-result/1";
  id: string;
  station: AnalysisStation;
  inputDigest: string;
  specification: "0.32.4";
  sourceProfile: "0.32.1";
  unicode: "18.0.0";
};
export type StationExample = {
  id: string;
  station: AnalysisStation;
  title: string;
  input: string;
  format: "source" | "json";
  clauses: string[];
};
export type StationProps = { initialInput?: string };
