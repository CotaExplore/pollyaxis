import { laboratoryContext, type LaboratoryContext } from "./context.ts";
import { analyseOrder, analyseLogic, analyseCalls } from "./source-stations.ts";
import { analyseAxes, analyseCollective, analyseJoint } from "./relational-stations.ts";
import { analyseEvidence, analyseAlign } from "./evidence-alignment.ts";
import { laboratoryResult } from "./result.ts";
import { validateLaboratoryRequest } from "./request.ts";
import type { LaboratoryRequest, LaboratoryResult } from "./types.ts";

/** The same dispatch is called by the headless command and the application worker. */
export async function analyseLaboratory(request: LaboratoryRequest, context: LaboratoryContext = laboratoryContext()): Promise<LaboratoryResult> {
  const selected = validateLaboratoryRequest(request);
  const adapters = { order: analyseOrder, axes: analyseAxes, collective: analyseCollective, joint: analyseJoint,
    evidence: analyseEvidence, logic: analyseLogic, align: analyseAlign, calls: analyseCalls };
  return laboratoryResult(selected, await adapters[selected.station](selected.input, context));
}
