import { SOURCE_EXAMPLES } from "./source-examples.ts";
import { RELATIONAL_EXAMPLES } from "./relational-examples.ts";
import { EVIDENCE_EXAMPLES, ALIGN_EXAMPLES } from "./evidence-examples.ts";
import type { StationExample } from "./types.ts";

export const LABORATORY_EXAMPLES: StationExample[] = [...SOURCE_EXAMPLES, ...RELATIONAL_EXAMPLES, ...EVIDENCE_EXAMPLES, ...ALIGN_EXAMPLES];
