import type { ScalarWireValue } from "../pollyaxis/value-codec.ts";
import type { StationExample } from "./types.ts";

/** Editable finite input, not a proof certificate or a grant of runtime authority. */
export type AlignmentPolicy = "Exact" | "Inner" | "Outer" | "Left" | "Right";
export type AlignmentCell =
  | { at: string[]; state: "present"; value: ScalarWireValue | null }
  | { at: string[]; state: "absent" | "unknown" };
export type AlignmentSideInput = {
  slots: { role: string; axis: string }[];
  elementType: ScalarWireValue["type"];
  outside: "absent" | "unknown";
  cells: AlignmentCell[];
};
export type AlignmentInput = {
  schema: "pollyaxis.alignment-case/1";
  axes: { name: string; coordinates: string[] }[];
  left: AlignmentSideInput;
  right: AlignmentSideInput;
  policy: AlignmentPolicy;
  matching: {
    kind: "identity-exact" | "explicit";
    maxCandidates: number;
    pairs?: { left: string; right: string; mode: "identity" }[];
    evidence?: { left: string; right: string; status: "established" | "refuted" | "unresolved"; reason?: string }[];
  };
};

export const formatFiniteInput = (input: unknown): string => JSON.stringify(input, null, 2);
const integer = (decimal: string): ScalarWireValue => ({ type: "Integer", decimal });

export function coverageInput(policy: AlignmentPolicy = "Inner", unknownThursday = false): AlignmentInput {
  return {
    schema: "pollyaxis.alignment-case/1",
    axes: [{ name: "day", coordinates: ["Mon", "Tue", "Wed", "Thu"] }],
    left: {
      slots: [{ role: "day", axis: "day" }], elementType: "Integer", outside: "absent",
      cells: [
        { at: ["Mon"], state: "present", value: integer("4") },
        { at: ["Tue"], state: "present", value: integer("6") },
        { at: ["Wed"], state: "present", value: integer("8") },
      ],
    },
    right: {
      slots: [{ role: "day", axis: "day" }], elementType: "Integer", outside: "absent",
      cells: [
        { at: ["Tue"], state: "present", value: integer("1") },
        { at: ["Wed"], state: "present", value: integer("1") },
        unknownThursday ? { at: ["Thu"], state: "unknown" } : { at: ["Thu"], state: "present", value: integer("9") },
      ],
    },
    policy, matching: { kind: "identity-exact", maxCandidates: 1000 },
  };
}

export function repeatedInput(pairing: "none" | "straight" | "exchanged" = "none"): AlignmentInput {
  const side = (): AlignmentSideInput => ({
    slots: [{ role: "first", axis: "person" }, { role: "second", axis: "person" }],
    elementType: "Integer", outside: "absent",
    cells: [
      { at: ["Ada", "Ada"], state: "present", value: integer("1") },
      { at: ["Ada", "Bea"], state: "present", value: integer("2") },
      { at: ["Bea", "Ada"], state: "present", value: integer("3") },
      { at: ["Bea", "Bea"], state: "present", value: integer("4") },
    ],
  });
  const input: AlignmentInput = {
    schema: "pollyaxis.alignment-case/1",
    axes: [{ name: "person", coordinates: ["Ada", "Bea"] }],
    left: side(), right: side(), policy: "Exact",
    matching: { kind: "identity-exact", maxCandidates: 1000 },
  };
  if (pairing !== "none") input.matching = {
    kind: "explicit", maxCandidates: 1000,
    pairs: [
      { left: "first", right: pairing === "straight" ? "first" : "second", mode: "identity" },
      { left: "second", right: pairing === "straight" ? "second" : "first", mode: "identity" },
    ],
  };
  return input;
}

export function uniqueInput(): AlignmentInput {
  const input = coverageInput("Exact");
  input.axes = [{ name: "east", coordinates: ["Mon", "Tue", "Wed"] }];
  input.left.slots[0].axis = "east";
  input.right = structuredClone(input.left);
  return input;
}

const alignExample = (id: string, title: string, input: AlignmentInput): StationExample => ({
  id, station: "align", title, input: formatFiniteInput(input), format: "json", clauses: ["§6.7", "§J.5", "§J.8.1"],
});
const missingValue = uniqueInput();
missingValue.right.cells[1] = { at: ["Tue"], state: "present", value: null };
const invalidCoordinate = coverageInput();
invalidCoordinate.right.cells[0].at = ["Friday"];
const unknownCoverage = uniqueInput();
unknownCoverage.right.cells[1] = { at: ["Tue"], state: "unknown" };
const stopped = repeatedInput();
stopped.matching.maxCandidates = 1;
const conditionalAlternative = repeatedInput();
conditionalAlternative.matching.evidence = [{ left: "first", right: "second", status: "unresolved", reason: "This competing occurrence pairing has not been settled in the supplied finite model." }];

export const ALIGN_EXAMPLES: StationExample[] = [
  ...(["Inner", "Outer", "Left", "Right", "Exact"] as const).map(policy => alignExample(`align-${policy.toLowerCase()}`, `${policy}: unequal day coverage`, coverageInput(policy))),
  alignExample("align-exact-unknown", "Exact: known Mon mismatch and unknown Thu", coverageInput("Exact", true)),
  alignExample("align-outer-unknown", "Outer: unknown membership remains unresolved", coverageInput("Outer", true)),
  alignExample("align-unknown-coverage", "Exact: no counterexample, membership unresolved", unknownCoverage),
  alignExample("align-repeated", "Repeated axis: two actual correspondences", repeatedInput()),
  alignExample("align-straight", "Repeated axis: explicit straight map", repeatedInput("straight")),
  alignExample("align-exchanged", "Repeated axis: explicit exchanged map", repeatedInput("exchanged")),
  alignExample("align-unresolved-alternative", "One established mapping and an unresolved alternative", conditionalAlternative),
  alignExample("align-unique", "One identity each: exact coverage", uniqueInput()),
  alignExample("align-missing-value", "Present member with unavailable payload", missingValue),
  alignExample("align-invalid", "Invalid: coordinate outside declared carrier", invalidCoordinate),
  alignExample("align-stopped", "Candidate budget cannot establish uniqueness", stopped),
];

export const arithmeticCheck = (answer: string): string => `import Core\nimport Integer\ncheck match(Integer::compare(Integer::add(2, 2), ${answer})) {\n  case Core::Ordering::Equal() -> true;\n  case Core::Ordering::Less() -> false;\n  case Core::Ordering::Greater() -> false;\n}`;

export type FiniteQuantifierInput = {
  schema: "pollyaxis.evidence-case/1"; kind: "finite-quantifier"; quantifier: "forall" | "exists";
  domain: { origin: string; revision: string; scope: string; complete: boolean; values: string[] };
  expected: { origin: string; revision: string; scope: string };
  observations: { member: string; proposition: unknown[] }[];
};

export function finiteSampleInput(complete = false): FiniteQuantifierInput {
  return {
    schema: "pollyaxis.evidence-case/1", kind: "finite-quantifier", quantifier: "forall",
    domain: { origin: "D", revision: "1", scope: "laboratory:finite-sample", complete, values: Array.from({ length: 12 }, (_, index) => String(index + 1)) },
    expected: { origin: "D", revision: "1", scope: "laboratory:finite-sample" },
    observations: Array.from({ length: 12 }, (_, index) => ({ member: String(index + 1), proposition: ["true"] })),
  };
}

const staleSample = finiteSampleInput(true);
staleSample.domain.revision = "2";
const sourceExample = (id: string, title: string, input: string): StationExample => ({ id, station: "evidence", title, input, format: "source", clauses: ["§9.2", "§9.4", "§10.1", "§J.8"] });
const finiteExample = (id: string, title: string, input: unknown): StationExample => ({ id, station: "evidence", title, input: formatFiniteInput(input), format: "json", clauses: ["§9.2", "§9.4", "§10.1", "§K.5"] });

export const EVIDENCE_EXAMPLES: StationExample[] = [
  sourceExample("evidence-holds", "Check 2 + 2 = 4", arithmeticCheck("4")),
  sourceExample("evidence-counter", "Check 2 + 2 = 5", arithmeticCheck("5")),
  finiteExample("evidence-sample", "Twelve samples with incomplete coverage", finiteSampleInput()),
  finiteExample("evidence-complete", "Twelve elements with complete finite coverage", finiteSampleInput(true)),
  finiteExample("evidence-stopped", "Correspondence search reaches its candidate budget", { schema: "pollyaxis.evidence-case/1", kind: "correspondence-search", alignment: stopped }),
  sourceExample("evidence-proof", "A checked proof discharges the exact conclusion", "import Core\nimport Logic\nproof ready() assumes { a: true; b: true; } proves (true and true) {\n  evidence joined: (true and true) by Logic::andIntroduction(a,b);\n  conclude joined;\n}\ncheck (true and true) by ready()"),
  sourceExample("evidence-invalid", "Invalid source: a check requires Boolean", "import Core\ncheck 2"),
  sourceExample("evidence-unresolved", "An external Boolean observation is unavailable", 'import Core\nexternal fn fetch(x: Core::Boolean) -> Core::Boolean = "unknown"\ncheck fetch(true)'),
  finiteExample("evidence-contradictory", "Contradictory scoped assumptions", { schema: "pollyaxis.evidence-case/1", kind: "proposition", scope: "laboratory:conditional-premises", assumptions: [["atom", "P"], ["not", ["atom", "P"]]], conclusion: ["atom", "Q"] }),
  finiteExample("evidence-stale-domain", "A changed domain revision cannot reuse old coverage", staleSample),
];

export type AlignmentPresenceReport = { status: string; tag?: "Present" | "Absent"; value?: ScalarWireValue; reason?: string };
export type AlignmentReportRow = { coordinate: Record<string, string>; left: AlignmentPresenceReport; right: AlignmentPresenceReport };
