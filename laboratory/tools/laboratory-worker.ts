import { parentPort, workerData } from "node:worker_threads";
import { analyseLaboratory } from "../src/lib/laboratory/analyse.ts";
import { encodeLaboratoryResult, interruptedResult } from "../src/lib/laboratory/result.ts";
import { validateLaboratoryRequest } from "../src/lib/laboratory/request.ts";

if (!parentPort) throw new Error("The laboratory worker requires its parent request channel.");
const request = validateLaboratoryRequest(workerData);
try {
  parentPort.postMessage(encodeLaboratoryResult(await analyseLaboratory(request)));
} catch (error) {
  parentPort.postMessage(encodeLaboratoryResult(interruptedResult(request, "engine-failure", error instanceof Error ? error.message : String(error))));
}
