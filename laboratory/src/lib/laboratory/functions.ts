import type { LaboratoryRequest } from "./types.ts";

/** Standalone loopback transport. The historical worker retains validation and execution authority. */
async function request(path: string, data: unknown): Promise<string> {
  if (location.protocol === "file:") throw new Error("Start the local laboratory server to run native analysis.");
  const response = await fetch(path, { method: "POST", headers: { "Content-Type": "application/json" }, body: JSON.stringify(data) });
  const report = await response.text();
  if (!response.ok) throw new Error(report);
  return report;
}
export const runLaboratory = ({ data }: { data: LaboratoryRequest }) => request("/api/laboratory/run", data);
export const cancelLaboratory = ({ data }: { data: { id: string } }) => request("/api/laboratory/cancel", data);
