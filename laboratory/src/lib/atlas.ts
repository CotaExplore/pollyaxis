export type StationId =
  | "order"
  | "axes"
  | "collective"
  | "joint"
  | "evidence"
  | "logic"
  | "align"
  | "calls"
  | "atlas";

export const STATIONS: { id: StationId; label: string; section: string }[] = [
  { id: "order", label: "Order", section: "§2.3 · §16.2" },
  { id: "axes", label: "Axes", section: "§6.1 · §16.3" },
  { id: "collective", label: "Collective", section: "§15.4 · §16.11" },
  { id: "joint", label: "Joint", section: "§15.8 · §16.11" },
  { id: "evidence", label: "Evidence", section: "§9" },
  { id: "logic", label: "Logic", section: "§10 · §16.5" },
  { id: "align", label: "Align", section: "§6.7 · §16.13" },
  { id: "calls", label: "Calls", section: "§11 · §13" },
  { id: "atlas", label: "Atlas", section: "§1–§16" },
];

export { STATION_REFERENCE } from "./laboratory/reference-data.ts";
export type { StationReferenceEntry } from "./laboratory/reference-types.ts";
