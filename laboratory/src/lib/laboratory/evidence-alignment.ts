import { createHash } from "node:crypto";
import { decodeFormula } from "../pollyaxis/certificate-codec.ts";
import { alignedPresence, alignDimensions, checkDimensionalCoverage, selectDimensionalCorrespondence, type CorrespondenceRequest } from "../pollyaxis/correspondence.ts";
import { diagnostic, type Diagnostic } from "../pollyaxis/diagnostics.ts";
import {
  admittedAxisReference, axisDescription, bindDimensionalObject, componentBindings,
  coordinate, coordinateComponents, dimensionalEstablished, dimensionalFailure,
  domainPolicy, dynamicStructure, makeDimensionalSpace, makeDimensionalValues, makeFiniteDomain,
  makeJointDomain, observeDimensionalMembers, type CoordinateData, type DimensionSlot,
  type DimensionalAxisReference, type DimensionalDomain, type DimensionalEnvironment,
  type DimensionalResult, type DimensionalStatus,
} from "../pollyaxis/dimensions.ts";
import { decideFiniteQuantifier } from "../pollyaxis/evidence.ts";
import { lockInterfaces, nativeValueType, standardOrigin, type InterfaceBinding, type NativeValue } from "../pollyaxis/interfaces.ts";
import { processMathematics, type MathematicalOptions, type MathematicalResult } from "../pollyaxis/mathematics.ts";
import { entail, type Decision, type Formula } from "../pollyaxis/propositions.ts";
import { application, atom, TYPE } from "../pollyaxis/types.ts";
import { decodeScalarValue, encodeScalarValue, parseStrictJson, WireCodecError, type ScalarWireValue } from "../pollyaxis/value-codec.ts";
import type { LaboratoryContext } from "./context.ts";
import type { AlignmentCell, AlignmentInput, AlignmentPolicy, AlignmentPresenceReport, AlignmentReportRow, AlignmentSideInput } from "./evidence-examples.ts";
import type { AnalysisStatus, StationAnalysis } from "./types.ts";

const EVIDENCE_SOURCE = "laboratory-evidence.pollyaxis";
const EVIDENCE_JSON = "laboratory-evidence.json";
const ALIGNMENT_JSON = "laboratory-align.json";
const AXES_SOURCE = "laboratory-align-axes.pollyaxis";
const scalarTypes = ["Boolean", "Integer", "Rational", "Text", "Bytes"] as const;
const policies: AlignmentPolicy[] = ["Exact", "Inner", "Outer", "Left", "Right"];
const digest = (text: string) => createHash("sha256").update(text).digest("hex");
const plain = <T>(value: T): T => JSON.parse(JSON.stringify(value, (_key, item: unknown) => typeof item === "bigint" ? item.toString() : item)) as T;

function object(input: unknown, required: string[], optional: string[] = [], path = "$"): Record<string, unknown> {
  if (!input || typeof input !== "object" || Array.isArray(input)) throw new WireCodecError("Expected an object", path);
  const value = input as Record<string, unknown>;
  if (required.some(key => !Object.hasOwn(value, key)) || Object.keys(value).some(key => !required.includes(key) && !optional.includes(key))) {
    throw new WireCodecError(`Expected members ${required.join(", ")}${optional.length ? `; optional: ${optional.join(", ")}` : ""}`, path);
  }
  return value;
}
function string(input: unknown, path: string): string {
  if (typeof input !== "string" || !input.length) throw new WireCodecError("Expected a nonempty string", path);
  return input;
}
function array(input: unknown, path: string, maximum = 4096): unknown[] {
  if (!Array.isArray(input)) throw new WireCodecError("Expected an array", path);
  if (input.length > maximum) throw new WireCodecError(`Finite laboratory input exceeds the ${maximum}-item capability`, path, "unsupported");
  return input;
}
function oneOf<T extends string>(input: unknown, choices: readonly T[], path: string): T {
  if (typeof input !== "string" || !choices.includes(input as T)) throw new WireCodecError(`Expected one of ${choices.join(", ")}`, path);
  return input as T;
}
function unique(values: string[], path: string): void {
  if (new Set(values).size !== values.length) throw new WireCodecError("Repeated identities are not allowed here", path);
}
function formula(input: unknown, path: string): Formula {
  const depth = (value: unknown, level = 0): void => {
    if (level > 60) throw new WireCodecError("Finite proposition nesting budget exceeded", path, "unsupported");
    if (Array.isArray(value)) value.forEach(item => { if (Array.isArray(item)) depth(item, level + 1); });
  };
  depth(input);
  try { return decodeFormula(input); }
  catch (error) { throw new WireCodecError(error instanceof Error ? error.message : "Malformed finite formula", path); }
}

function outcomeDiagnostic(source: string, input: string, status: AnalysisStatus, message: string, obligations: unknown[], code = "E_LAB_EVIDENCE"): Diagnostic[] {
  if (status === "established" || status === "cancelled") return [];
  const judgement = status === "contradictory" ? "established-contradiction" : status === "ambiguous" ? "established-ambiguity" : status === "unresolved" ? "unresolved" : status === "engine-failure" ? "engine-failure" : "established-invalidity";
  const item = diagnostic(source, { start: 0, end: new TextEncoder().encode(input).length, line: 1, column: 0 }, code, status === "engine-failure" ? "engine" : "evidence", judgement, message);
  item.obligations = plain(obligations);
  if (status === "unresolved" && /budget (?:exceeded|exhausted)|exceeds .*capability/i.test(message))
    item.capability = { kind: "resource-limit", detail: message };
  else if (code === "E_WIRE_UNSUPPORTED") item.capability = { kind: "unsupported-analysis", detail: message };
  if (status === "refuted" || status === "contradictory" || status === "ambiguous") {
    item.evidence = plain(obligations.filter(row => typeof row === "object" && row !== null && "status" in row && row.status === status)
      .map(row => typeof row === "object" && row !== null && "evidence" in row ? row.evidence : row));
  }
  return [item];
}

function failedInput(input: string, source: string, error: unknown): StationAnalysis {
  const known = error instanceof WireCodecError;
  const status: AnalysisStatus = known ? error.category === "unsupported" ? "unresolved" : "invalid" : "engine-failure";
  const reason = error instanceof Error ? error.message : String(error);
  return {
    status, summary: reason, mechanism: known ? "strict finite-input and scalar-profile validation" : "laboratory adapter failure",
    diagnostics: outcomeDiagnostic(source, input, status, reason, [], known ? error.code : "E_LAB_ADAPTER"), obligations: [],
    data: { inputKind: "finite-input", ...(known ? { path: error.path } : {}) }, scope: "This submitted input only.",
    sourceDocuments: [{ id: source, text: input }],
  };
}

/** A non-entailed proposition is not refuted; its negation must be established. */
function decide(assumptions: Formula[], conclusion: Formula): { decision: Decision; positive: Decision; negative?: Decision } {
  const positive = entail(assumptions, conclusion, { maxAtoms: 16 });
  if (positive.status !== "unresolved") return { decision: positive, positive };
  const negative = entail(assumptions, { tag: "not", arg: conclusion }, { maxAtoms: 16 });
  if (negative.status === "established") return { decision: { ...negative, status: "refuted" }, positive, negative };
  return { decision: positive, positive, negative };
}

function mathematicalStatus(result: MathematicalResult, requireCheck: boolean): AnalysisStatus {
  if (result.status === "engine-failure" || result.static.status === "engine-failure") return "engine-failure";
  if (result.static.status === "invalid") return "invalid";
  if (result.checks.some(check => check.status === "contradictory")) return "contradictory";
  const refuted = (check: MathematicalResult["checks"][number]) => check.status === "refuted" ||
    (check.kind === "check" && check.proofCategory === "refutation" && check.countermodel !== undefined);
  if (result.checks.some(check => check.status === "invalid" && !refuted(check)) || result.obligations.some(item => item.status === "invalid" && !result.checks.some(check => refuted(check) && check.source === item.source &&
    ((check.span.start === item.span.start && check.span.end === item.span.end) ||
     (item.role === "proof-rule-application" && item.reason === check.reason && check.span.start <= item.span.start && item.span.end <= check.span.end))))) return "invalid";
  if (result.checks.some(refuted)) return "refuted";
  if (result.status === "invalid") return "invalid";
  if (result.status === "unresolved" || result.static.status === "unresolved" || result.checks.some(check => check.status === "unresolved") || result.obligations.some(item => item.status === "unresolved" || item.status === "later-task")) return "unresolved";
  if (requireCheck && !result.checks.some(check => check.kind === "check" || check.kind === "proof")) return "unresolved";
  return "established";
}

async function analyseSource(source: string, context: LaboratoryContext): Promise<StationAnalysis> {
  const result = await processMathematics([{ id: EVIDENCE_SOURCE, source }], context.tables, context.environment);
  const status = mathematicalStatus(result, true);
  const obligations = plain(result.obligations);
  const checks = plain(result.checks);
  const queried = checks.filter(check => check.kind === "check" || check.kind === "proof");
  const summary = queried.length
    ? `${queried.length} check/proof obligation${queried.length === 1 ? "" : "s"}: ${status}.`
    : status === "invalid" ? "The source is invalid before a check can be discharged." : "The source contains no discharged check or proof obligation.";
  return {
    status, summary, mechanism: "processMathematics: native source formation, scoped proof kernel and exact observations",
    diagnostics: result.diagnostics.length ? plain(result.diagnostics) : outcomeDiagnostic(EVIDENCE_SOURCE, source, status, summary, obligations),
    obligations, scope: `Exact source ${digest(source)} with the supplied current standard interfaces.`,
    data: {
      inputKind: "source", checks, sourceEvidence: plain(result.sourceEvidence), evidenceTransfers: plain(result.evidenceTransfers),
      admission: result.mathematicalAdmission, sources: result.static.sources, interfaces: result.static.dependencies,
      checkedLayers: result.checkedLayers, pendingLayers: result.pendingLayers, capabilityGaps: result.capabilityGaps,
    },
    sourceDocuments: [{ id: EVIDENCE_SOURCE, text: source }],
  };
}

export async function analyseEvidence(input: string, context: LaboratoryContext): Promise<StationAnalysis> {
  if (!input.trimStart().startsWith("{")) return analyseSource(input, context);
  try {
    const raw = parseStrictJson(input);
    if (!raw || typeof raw !== "object" || Array.isArray(raw)) throw new WireCodecError("Expected an evidence input object");
    const header = raw as Record<string, unknown>;
    if (header.schema !== "pollyaxis.evidence-case/1") throw new WireCodecError("Unknown evidence input schema", "$.schema", "unsupported");
    if (header.kind === "correspondence-search") {
      const record = object(raw, ["schema", "kind", "alignment"]);
      const result = await analyseAlign(JSON.stringify(record.alignment), context);
      // The nested input is shown separately so its byte spans remain exact.
      return { ...result, mechanism: `Evidence of uniqueness: ${result.mechanism}`, data: { ...result.data, inputKind: "correspondence-search" } };
    }
    if (header.kind === "proposition") {
      const record = object(raw, ["schema", "kind", "scope", "assumptions", "conclusion"]);
      const scope = string(record.scope, "$.scope");
      const assumptions = array(record.assumptions, "$.assumptions", 64).map((item, index) => formula(item, `$.assumptions[${index}]`));
      const conclusion = formula(record.conclusion, "$.conclusion");
      const decision = decide(assumptions, conclusion);
      const status = decision.decision.status;
      const summary = decision.decision.reason ?? `The scoped proposition is ${status} under the supplied assumptions.`;
      const obligations = [{ role: "scoped-proposition", status, scope, conclusion, assumptions, evidence: decision }];
      return {
        status, summary, mechanism: "entail: native finite Boolean evidence for the proposition and its negation",
        diagnostics: outcomeDiagnostic(EVIDENCE_JSON, input, status, summary, obligations), obligations,
        data: { inputKind: "proposition", scope, assumptions, conclusion, ...decision }, scope: `Conditional mathematical model in ${scope}. Supplied assumptions do not become external facts or runtime authority.`,
        sourceDocuments: [{ id: EVIDENCE_JSON, text: input }],
      };
    }
    if (header.kind === "finite-quantifier") {
      const record = object(raw, ["schema", "kind", "quantifier", "domain", "expected", "observations"]);
      const quantifier = oneOf(record.quantifier, ["forall", "exists"] as const, "$.quantifier");
      const domain = object(record.domain, ["origin", "revision", "scope", "complete", "values"], [], "$.domain");
      const expected = object(record.expected, ["origin", "revision", "scope"], [], "$.expected");
      if (typeof domain.complete !== "boolean") throw new WireCodecError("Complete must be an explicit Boolean premise", "$.domain.complete");
      const values = array(domain.values, "$.domain.values", 1024).map((value, index) => string(value, `$.domain.values[${index}]`));
      const reference = (value: Record<string, unknown>, path: string) => ({ origin: string(value.origin, `${path}.origin`), revision: string(value.revision, `${path}.revision`), scope: string(value.scope, `${path}.scope`) });
      const domainReference = reference(domain, "$.domain"), expectedReference = reference(expected, "$.expected");
      const observations = array(record.observations, "$.observations", 1024).map((value, index) => {
        const path = `$.observations[${index}]`, item = object(value, ["member", "proposition"], [], path);
        const member = string(item.member, `${path}.member`);
        if (!values.includes(member)) throw new WireCodecError("Observation is outside the supplied finite domain", `${path}.member`);
        return { member, proposition: formula(item.proposition, `${path}.proposition`) };
      });
      unique(observations.map(item => item.member), "$.observations");
      const instances = observations.map(item => ({ ...item, ...decide([], item.proposition) }));
      const byMember = new Map(instances.map(item => [item.member, item.decision]));
      const decision = decideFiniteQuantifier(quantifier, { ...domainReference, complete: domain.complete, values, equality: (a, b) => a === b }, expectedReference,
        member => byMember.get(member) ?? { status: "unresolved", method: "no supplied instance evidence", atoms: [], reason: `No proposition observation is supplied for ${member}` });
      const status: AnalysisStatus = decision.failure === "implementation" ? "engine-failure" : decision.status;
      const summary = decision.reason ?? `${quantifier} is ${status} on the exact supplied finite domain.`;
      const obligations = [{ role: "finite-domain-identity-and-coverage", quantifier, expected: expectedReference, ...decision }];
      return {
        status, summary, mechanism: "decideFiniteQuantifier with native finite Boolean decisions for each supplied instance",
        diagnostics: outcomeDiagnostic(EVIDENCE_JSON, input, status, summary, obligations), obligations,
        data: { inputKind: "finite-quantifier", quantifier, domain: { ...domainReference, complete: domain.complete, values }, expected: expectedReference, instances, decision },
        scope: `Conditional finite model in ${domainReference.scope}; completeness is an explicit premise, never inferred from observed samples. No facts are transferred to another domain, revision or scope.`,
        sourceDocuments: [{ id: EVIDENCE_JSON, text: input }],
      };
    }
    throw new WireCodecError("Unsupported evidence input kind", "$.kind", "unsupported");
  } catch (error) { return failedInput(input, EVIDENCE_JSON, error); }
}

function decodeAlignment(raw: unknown): AlignmentInput {
  const root = object(raw, ["schema", "axes", "left", "right", "policy", "matching"]);
  if (root.schema !== "pollyaxis.alignment-case/1") throw new WireCodecError("Unknown alignment input schema", "$.schema", "unsupported");
  const axes = array(root.axes, "$.axes", 16).map((entry, index) => {
    const path = `$.axes[${index}]`, item = object(entry, ["name", "coordinates"], [], path);
    const coordinates = array(item.coordinates, `${path}.coordinates`, 256).map((value, at) => string(value, `${path}.coordinates[${at}]`));
    unique(coordinates, `${path}.coordinates`);
    return { name: string(item.name, `${path}.name`), coordinates };
  });
  unique(axes.map(axis => axis.name), "$.axes");
  const side = (input: unknown, path: string): AlignmentSideInput => {
    const item = object(input, ["slots", "elementType", "outside", "cells"], [], path);
    const slots = array(item.slots, `${path}.slots`, 6).map((slot, index) => {
      const loc = `${path}.slots[${index}]`, parsed = object(slot, ["role", "axis"], [], loc);
      const axis = string(parsed.axis, `${loc}.axis`);
      if (!axes.some(value => value.name === axis)) throw new WireCodecError("Occurrence names an undeclared axis", `${loc}.axis`);
      return { role: string(parsed.role, `${loc}.role`), axis };
    });
    unique(slots.map(slot => slot.role), `${path}.slots`);
    const size = slots.reduce((count, slot) => count * axes.find(axis => axis.name === slot.axis)!.coordinates.length, 1);
    if (size > 4096) throw new WireCodecError("Cartesian carrier exceeds the 4096-coordinate capability", `${path}.slots`, "unsupported");
    const elementType = oneOf(item.elementType, scalarTypes, `${path}.elementType`);
    const cells: AlignmentCell[] = array(item.cells, `${path}.cells`).map((cell, index) => {
      const loc = `${path}.cells[${index}]`, parsed = object(cell, ["at", "state"], ["value"], loc);
      const at = array(parsed.at, `${loc}.at`, 6).map((value, component) => string(value, `${loc}.at[${component}]`));
      if (at.length !== slots.length) throw new WireCodecError("A coordinate must assign every occurrence exactly once", `${loc}.at`);
      at.forEach((label, component) => { if (!axes.find(axis => axis.name === slots[component].axis)!.coordinates.includes(label)) throw new WireCodecError("Coordinate component is outside its declared finite carrier", `${loc}.at[${component}]`); });
      const state = oneOf(parsed.state, ["present", "absent", "unknown"] as const, `${loc}.state`);
      if (state !== "present") {
        if (Object.hasOwn(parsed, "value")) throw new WireCodecError("Absent or unresolved membership cannot carry a Present payload", `${loc}.value`);
        return { at, state };
      }
      if (!Object.hasOwn(parsed, "value")) throw new WireCodecError("Present needs a typed payload, or explicit null for an unavailable observation", `${loc}.value`);
      if (parsed.value === null) return { at, state, value: null };
      const value = encodeScalarValue(decodeScalarValue(parsed.value, `${loc}.value`));
      if (value.type !== elementType) throw new WireCodecError("Payload differs from this side's exact element descriptor", `${loc}.value.type`);
      return { at, state, value };
    });
    unique(cells.map(cell => JSON.stringify(cell.at)), `${path}.cells`);
    return { slots, elementType, outside: oneOf(item.outside, ["absent", "unknown"] as const, `${path}.outside`), cells };
  };
  const matching = object(root.matching, ["kind", "maxCandidates"], ["pairs", "evidence"], "$.matching");
  const kind = oneOf(matching.kind, ["identity-exact", "explicit"] as const, "$.matching.kind");
  if (!Number.isSafeInteger(matching.maxCandidates) || (matching.maxCandidates as number) < 1) throw new WireCodecError("Candidate budget must be a positive safe integer", "$.matching.maxCandidates");
  if ((matching.maxCandidates as number) > 4096) throw new WireCodecError("Candidate budget exceeds this laboratory's 4096-candidate capability", "$.matching.maxCandidates", "unsupported");
  const pairs = matching.pairs === undefined ? undefined : array(matching.pairs, "$.matching.pairs", 6).map((value, index) => {
    const path = `$.matching.pairs[${index}]`, pair = object(value, ["left", "right", "mode"], [], path);
    return { left: string(pair.left, `${path}.left`), right: string(pair.right, `${path}.right`), mode: oneOf(pair.mode, ["identity"] as const, `${path}.mode`) };
  });
  if (kind === "identity-exact" && pairs !== undefined) throw new WireCodecError("Explicit pairs require explicit matching", "$.matching.pairs");
  const evidence = matching.evidence === undefined ? undefined : array(matching.evidence, "$.matching.evidence", 72).map((value, index) => {
    const path = `$.matching.evidence[${index}]`, item = object(value, ["left", "right", "status"], ["reason"], path);
    return { left: string(item.left, `${path}.left`), right: string(item.right, `${path}.right`), status: oneOf(item.status, ["established", "refuted", "unresolved"] as const, `${path}.status`), ...(item.reason === undefined ? {} : { reason: string(item.reason, `${path}.reason`) }) };
  });
  const left = side(root.left, "$.left"), right = side(root.right, "$.right");
  for (const item of evidence ?? []) if (!left.slots.some(slot => slot.role === item.left) || !right.slots.some(slot => slot.role === item.right)) throw new WireCodecError("Pairing evidence mentions an occurrence outside its exact spaces", "$.matching.evidence");
  return { schema: "pollyaxis.alignment-case/1", axes, left, right, policy: oneOf(root.policy, policies, "$.policy"), matching: { kind, maxCandidates: matching.maxCandidates as number, ...(pairs === undefined ? {} : { pairs }), ...(evidence === undefined ? {} : { evidence }) } };
}

function take<T>(result: DimensionalResult<T>): T {
  if (result.status !== "established" || result.value === undefined) throw new Error(result.reason ?? `Native formation unexpectedly returned ${result.status}`);
  return result.value;
}

/** Axis identity is obtained from checked source declarations, not from JSON labels. */
async function declareAxes(model: AlignmentInput, context: LaboratoryContext) {
  const revision = digest(JSON.stringify(model.axes)), scope = `unit:${AXES_SOURCE}`;
  const native: DimensionalEnvironment = { values: {}, native: { environment: context.environment, scope }, maxSteps: 200000 };
  const bindings: InterfaceBinding[] = [], nativeValues: NonNullable<MathematicalOptions["nativeValues"]> = {};
  const domains = new Map<string, DimensionalDomain>();
  const descriptionBinding = context.environment.modules.find(module => module.name === "Dimensions")?.bindings.find(binding => binding.name === "AxisDescription");
  if (!descriptionBinding) throw new Error("Current interface environment lacks Dimensions::AxisDescription");
  const textType = nativeValueType({ tag: "text", value: "" });
  model.axes.forEach((axis, index) => {
    const origin = `laboratory:alignment:${revision}::description${index}`;
    const reference = { origin, revision, scope: `laboratory:alignment:${revision}` };
    const domain = take(makeFiniteDomain({ origin: `${origin}:carrier`, revision, scope }, textType, axis.coordinates.map(key => ({ key, value: { tag: "text" as const, value: key } })), undefined, { origin: `${origin}:coordinates`, revision, scope }));
    domains.set(axis.name, domain);
    const value = bindDimensionalObject(take(axisDescription(domain)), native, reference);
    bindings.push({ name: `description${index}`, origin, category: "value", type: application(atom(descriptionBinding.origin, descriptionBinding.kind, descriptionBinding.positive), [atom(standardOrigin("Core", "Text"))], TYPE) });
    nativeValues[origin] = { reference, value };
  });
  const environment = lockInterfaces({ ...context.environment, modules: [...context.environment.modules, { name: "LaboratoryAxes", origin: `laboratory:alignment:${revision}`, revision, bindings }] });
  native.native.environment = environment;
  const source = `import Dimensions\nimport LaboratoryAxes\n${model.axes.map((_axis, index) => `axis axis${index} = LaboratoryAxes::description${index}`).join("\n")}\n`;
  const checked = await processMathematics([{ id: AXES_SOURCE, source }], context.tables, environment, { nativeValues, dimensions: { values: native.values } });
  const status = mathematicalStatus(checked, false);
  const axes = new Map<string, DimensionalAxisReference>();
  const declarations: { label: string; name: string; origin: string; revision: string; scope: string }[] = [];
  if (status === "established") {
    const sourceRevision = checked.static.sources.find(item => item.source === AXES_SOURCE)?.sha256;
    if (!sourceRevision) throw new Error("Checked axis declarations lack their source revision");
    model.axes.forEach((axis, index) => {
      const declaration = checked.static.declarations.find(item => item.category === "axis" && item.name === `axis${index}`);
      if (!declaration) throw new Error("Checked source did not produce the requested nominal axis declaration");
      const reference = { origin: declaration.origin, revision: sourceRevision, scope };
      axes.set(axis.name, take(admittedAxisReference(reference, "source-declaration")));
      declarations.push({ label: axis.name, name: declaration.name, ...reference });
    });
  }
  return { status, checked, axes, domains, native, declarations, source };
}

const descriptor = (type: ScalarWireValue["type"]) => nativeValueType(decodeScalarValue(
  type === "Integer" ? { type, decimal: "0" } : type === "Rational" ? { type, numerator: "0", denominator: "1" } : type === "Bytes" ? { type, hex: "" } : type === "Boolean" ? { type, value: false } : { type, value: "" },
));

function makeSide(model: AlignmentSideInput, name: "left" | "right", formed: Awaited<ReturnType<typeof declareAxes>>, revision: string) {
  const slots: DimensionSlot[] = model.slots.map(slot => ({ role: slot.role, domain: formed.domains.get(slot.axis)!, axis: formed.axes.get(slot.axis)!, positional: false }));
  const candidates: CoordinateData[] = [];
  const visit = (index: number, entries: Record<string, { key: string; value: NativeValue }>) => {
    if (index === slots.length) { candidates.push(componentBindings(entries)); return; }
    const slot = slots[index];
    for (const component of slot.domain.elements ?? []) visit(index + 1, { ...entries, [slot.role]: component });
  };
  visit(0, {});
  const contents = new Map(model.cells.map(cell => [JSON.stringify(cell.at), cell]));
  const cellAt = (raw: CoordinateData) => {
    const components = coordinateComponents(raw);
    return components ? contents.get(JSON.stringify(slots.map(slot => components.get(slot.role)?.key))) : undefined;
  };
  const structure = dynamicStructure(), roles = slots.map(slot => slot.role);
  const joint = makeJointDomain(structure, roles, candidates, [revision, name, model], raw => {
    const state = cellAt(raw)?.state ?? model.outside;
    return state === "present" ? dimensionalEstablished() : state === "absent" ? dimensionalFailure("refuted", `The ${name} input establishes absence at this complete coordinate`) : dimensionalFailure("unresolved", `The ${name} input leaves membership unresolved at this complete coordinate`);
  });
  const space = take(makeDimensionalSpace(structure, slots, roles, joint, [revision, name]));
  const values = makeDimensionalValues(space, descriptor(model.elementType), [revision, name, "values"], location => {
    const cell = cellAt(location.data);
    return cell?.state === "present" && cell.value !== null ? dimensionalEstablished(decodeScalarValue(cell.value)) : dimensionalFailure("unresolved", `The ${name} member has no available payload observation`);
  });
  return { space, values };
}

function coordinates(raw: CoordinateData): Record<string, string> {
  return Object.fromEntries([...(coordinateComponents(raw) ?? [])].map(([role, component]) => [role, component.key]));
}
function presence(result: ReturnType<typeof alignedPresence>): AlignmentPresenceReport {
  return { status: result.status, ...(result.reason ? { reason: result.reason } : {}), ...(result.value?.tag === "Present" ? { tag: "Present", value: encodeScalarValue(result.value.value) } : result.value?.tag === "Absent" ? { tag: "Absent" } : {}) };
}
function mostSevere(statuses: DimensionalStatus[]): DimensionalStatus {
  return ["engine-failure", "contradictory", "invalid", "ambiguous", "refuted", "unresolved", "established"].find(status => statuses.includes(status as DimensionalStatus)) as DimensionalStatus;
}

export async function analyseAlign(input: string, context: LaboratoryContext): Promise<StationAnalysis> {
  try {
    const model = decodeAlignment(parseStrictJson(input));
    const formed = await declareAxes(model, context);
    const sourceDocuments = [{ id: ALIGNMENT_JSON, text: input }, { id: AXES_SOURCE, text: formed.source }];
    const sourceObligations = plain(formed.checked.obligations);
    if (formed.status !== "established") return {
      status: formed.status, summary: "The generated nominal axis declarations were not admitted by the source engine.",
      mechanism: "processMathematics: source axis declarations and exact finite coordinate descriptions",
      diagnostics: plain(formed.checked.diagnostics), obligations: sourceObligations, data: { inputKind: "finite-alignment", model, checks: plain(formed.checked.checks) },
      scope: "Exact supplied finite model and generated axis declarations.", sourceDocuments,
    };
    const revision = digest(input), left = makeSide(model.left, "left", formed, revision), right = makeSide(model.right, "right", formed, revision);
    const request: CorrespondenceRequest = { ...model.matching, policy: model.policy };
    const selection = selectDimensionalCorrespondence(left.space, right.space, request, formed.native);
    const obligations: unknown[] = [...sourceObligations, ...selection.obligations];
    const data: Record<string, unknown> = {
      inputKind: "finite-alignment", model, axisDeclarations: formed.declarations,
      correspondence: { status: selection.status, reason: selection.reason, candidates: selection.candidates, pairs: selection.value?.pairs },
      rows: [], membership: [],
    };
    let status: AnalysisStatus = selection.status;
    let summary = selection.reason ?? `Occurrence correspondence is ${selection.status}.`;
    if (selection.status === "established" && selection.value) {
      const coverage = checkDimensionalCoverage(selection.value, formed.native);
      data.coverage = { status: coverage.status, reason: coverage.reason, required: model.policy === "Exact" };
      // A coverage counterexample is recorded under every policy, but only Exact requires equality.
      if (model.policy === "Exact") obligations.push(...coverage.obligations);
      const aligned = alignDimensions(left.values, right.values, selection.value, take(domainPolicy(model.policy)), formed.native);
      obligations.push(...aligned.obligations);
      data.alignment = { status: aligned.status, policy: model.policy, reason: aligned.reason, space: aligned.value?.space.key };
      status = aligned.status;
      summary = aligned.reason ?? `${model.policy} alignment is ${aligned.status}.`;
      if (aligned.status === "established" && aligned.value) {
        const observed = observeDimensionalMembers(aligned.value.space, formed.native);
        obligations.push(...observed.obligations);
        if (observed.status !== "established" || !observed.value) {
          status = observed.status;
          summary = observed.reason ?? "Aligned domain observation is unresolved.";
        } else {
          data.membership = observed.value.members.map(member => ({ coordinate: coordinates(member.coordinate), status: member.status, reason: member.reason }));
          const rows: AlignmentReportRow[] = [];
          const statuses: DimensionalStatus[] = ["established"];
          if (!observed.value.complete) statuses.push("unresolved");
          for (const member of observed.value.members) {
            if (member.status === "refuted") continue; // Exclusion by the selected policy is a valid domain result.
            if (member.status !== "established") {
              statuses.push(member.status);
              obligations.push({ claim: "aligned-coordinate-membership", coordinate: coordinates(member.coordinate), status: member.status, reason: member.reason });
              continue;
            }
            const location = coordinate(aligned.value.space, member.coordinate, formed.native);
            obligations.push(...location.obligations);
            if (location.status !== "established" || !location.value) { statuses.push(location.status); continue; }
            const l = alignedPresence(aligned.value.left, location.value, formed.native), r = alignedPresence(aligned.value.right, location.value, formed.native);
            obligations.push(...l.obligations, ...r.obligations);
            statuses.push(l.status, r.status);
            rows.push({ coordinate: coordinates(member.coordinate), left: presence(l), right: presence(r) });
          }
          status = mostSevere(statuses);
          data.rows = rows;
          summary = `${model.policy}: ${rows.length} established result coordinate${rows.length === 1 ? "" : "s"}; ${status === "established" ? "all required membership and payload observations are established" : "some required membership or payload observations remain " + status}.`;
        }
      }
    }
    if (selection.status !== "established") obligations.push({ claim: "unique-complete-occurrence-correspondence", status: selection.status, reason: selection.reason, candidates: selection.candidates });
    const diagnostics = [...formed.checked.diagnostics, ...outcomeDiagnostic(ALIGNMENT_JSON, input, status, summary, obligations, "E_LAB_ALIGNMENT")];
    return {
      status, summary, mechanism: "selectDimensionalCorrespondence → checkDimensionalCoverage → alignDimensions → observeDimensionalMembers → alignedPresence",
      diagnostics: plain(diagnostics), obligations: plain(obligations), data: plain(data), sourceDocuments,
      scope: "Exact supplied finite carriers, occurrence identities, membership observations and typed payloads. Axis declarations are checked from the displayed source; optional pairing premises remain conditional input.",
      limitations: ["Finite text coordinate carriers and the five J.8.1 scalar payload types; symbolic domains and coordinate conversion functions are outside this input profile.", "An explicit null payload means its value observation is unavailable. It never means Absent() or zero."],
    };
  } catch (error) { return failedInput(input, ALIGNMENT_JSON, error); }
}
