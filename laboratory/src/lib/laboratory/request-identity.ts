import type { AnalysisStation } from "./types.ts";

export function laboratoryDigestText(station: AnalysisStation, input: string): string {
  // A JSON array starts with "[". The scalar representation starts with a station name.
  return !/[\uD800-\uDFFF]/u.test(input) ? station + "\0" + input : JSON.stringify([station, input]);
}
