#!/usr/bin/env node
import { readFileSync } from "node:fs";
import { parseStrictJson, WireCodecError } from "../src/lib/pollyaxis/value-codec.ts";
import { validateLaboratoryRequest } from "../src/lib/laboratory/request.ts";
import { runLaboratoryWorker } from "../src/lib/laboratory/worker-host.server.ts";
import type { LaboratoryRequest } from "../src/lib/laboratory/types.ts";

function rejectRequest(status: "invalid" | "unresolved" | "engine-failure", error: unknown): void {
  const exitCode = status === "invalid" ? 2 : status === "unresolved" ? 3 : 4;
  process.stdout.write(JSON.stringify({ schema: "pollyaxis.laboratory-request-error/1", status, exitCode,
    reason: error instanceof Error ? error.message : String(error),
    ...(error instanceof WireCodecError ? { code: error.code, path: error.path } : {}) }) + "\n");
  process.exitCode = exitCode;
}

async function main(): Promise<void> {
  const args = process.argv.slice(2);
  if (args.length !== 1) { rejectRequest("invalid", "Usage: node --experimental-strip-types tools/analyse-laboratory.ts REQUEST.json|-"); return; }
  let bytes: Buffer;
  try { bytes = readFileSync(args[0] === "-" ? 0 : args[0]); }
  catch (error) { rejectRequest("engine-failure", error); return; }
  let request: LaboratoryRequest;
  try { request = validateLaboratoryRequest(parseStrictJson(new TextDecoder("utf-8", { fatal: true }).decode(bytes))); }
  catch (error) { rejectRequest(error instanceof WireCodecError && error.category === "unsupported" ? "unresolved" : "invalid", error); return; }
  try {
    const encoded = await runLaboratoryWorker(request);
    process.stdout.write(encoded + "\n");
    const result = JSON.parse(encoded) as { status: string };
    process.exitCode = result.status === "established" || result.status === "application-failure" ? 0 : result.status === "unresolved" || result.status === "continuing" ? 3 : result.status === "engine-failure" ? 4 : result.status === "cancelled" ? 5 : 2;
  } catch (error) { rejectRequest("engine-failure", error); }
}

await main();
