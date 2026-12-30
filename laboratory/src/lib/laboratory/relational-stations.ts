/** Server-only adapters. All judgements come from the native checked-source,
 * dimensional, complete-change and finite-relation mechanisms. */
import {
  processMathematics,
  createCheckedSourceEvaluator,
  type MathematicalResult,
} from "../pollyaxis/mathematics.ts";
import {
  lockInterfaces,
  nativeValueType,
  standardOrigin,
  type NativeValue,
  type NativeReference,
} from "../pollyaxis/interfaces.ts";
import { application, atom, TYPE } from "../pollyaxis/types.ts";
import {
  bindDimensionalObject,
  coordinateComponents,
  enumerateDimensionalSpace,
  identified,
  makeFiniteDomain,
  makeSymbolicDomain,
  positional,
  resolveDimensionalObject,
  type DimensionalAxisReference,
  type DimensionalDomain,
  type DimensionalEnvironment,
} from "../pollyaxis/dimensions.ts";
import { selectDimensionalCorrespondence } from "../pollyaxis/correspondence.ts";
import {
  admitExecutionLaw,
  emptyConfiguration,
  executionDigest,
  executionEstablished,
  executionFailure,
  executionLawStatement,
  executionReferenceKey,
  NativeExecutionMachine,
  type ChangeContribution,
  type CompleteChange,
  type CompleteConfiguration,
  type ExecutionChecker,
  type ExecutionConsumer,
  type ExecutionLaw,
  type ExecutionLawPurpose,
  type ExecutionProof,
} from "../pollyaxis/execution.ts";
import type { ProofContext } from "../pollyaxis/proof-kernel.ts";
import {
  makeRelationDomain,
  type RelationContext,
  type RelationQueryResult,
} from "../pollyaxis/relations.ts";
import {
  inspectSourceRelations,
  solveSourceRelation,
} from "../pollyaxis/source-relations.ts";
import {
  verifyFiniteFactorisation,
  type FiniteObservationRow,
  type FiniteOutcomeRelation,
} from "../pollyaxis/execution-analysis.ts";
import { diagnostic, type Diagnostic } from "../pollyaxis/diagnostics.ts";
import {
  exactObject,
  parseStrictJson,
  WireCodecError,
} from "../pollyaxis/value-codec.ts";
import type { LaboratoryContext } from "./context.ts";
import type { AnalysisStatus, StationAnalysis } from "./types.ts";
import type {
  AxesInput,
  CollectiveInput,
  JointInput,
} from "./relational-examples.ts";

const text = (value: string): NativeValue => ({ tag: "text", value });
const bool = (value: boolean): NativeValue => ({ tag: "boolean", value });
const integer = (value: string | bigint): NativeValue => ({
  tag: "integer",
  value: BigInt(value),
});
const booleanType = nativeValueType(bool(false));
const textType = nativeValueType(text(""));
const mechanism = {
  axes: "checked source axis declarations · native dimensional correspondence",
  collective:
    "admitExecutionLaw · NativeExecutionMachine.prepare/assess/commit",
  joint:
    "checked source relations · solveSourceRelation · verifyFiniteFactorisation",
};
class AnalysisFailure extends Error {
  readonly status: AnalysisStatus;
  readonly obligations: readonly unknown[];
  readonly diagnostics: Diagnostic[];
  constructor(
    status: AnalysisStatus,
    message: string,
    obligations: readonly unknown[] = [],
    diagnostics: Diagnostic[] = [],
  ) {
    super(message);
    this.status = status;
    this.obligations = obligations;
    this.diagnostics = diagnostics;
  }
}
function required<T>(result: {
  status: string;
  value?: T;
  reason?: string;
  obligations?: readonly unknown[];
}): T {
  if (result.status !== "established" || result.value === undefined)
    throw new AnalysisFailure(
      result.status as AnalysisStatus,
      result.reason ?? "The native operation has no established result",
      result.obligations,
    );
  return result.value;
}
function result(
  station: keyof typeof mechanism,
  status: AnalysisStatus,
  summary: string,
  data: Record<string, unknown> = {},
  obligations: readonly unknown[] = [],
  diagnostics: Diagnostic[] = [],
): StationAnalysis {
  return {
    status,
    summary,
    mechanism: mechanism[station],
    diagnostics,
    obligations: [...obligations],
    data,
    scope: `laboratory:${station}`,
    limitations:
      station === "joint"
        ? [
            "Complete claims concern the explicit finite Boolean domains and exact supplied component relations. Strong or universal independence is not established.",
          ]
        : station === "collective"
          ? [
              "This isolated request uses the displayed host fixture law and contains no external effects. Prior displayed observations do not confer authority on a later request.",
            ]
          : [
              "Correspondence concerns these source-declared axes and the supplied coordinate domains.",
            ],
  };
}
function caught(
  station: keyof typeof mechanism,
  error: unknown,
): StationAnalysis {
  if (error instanceof WireCodecError)
    return result(
      station,
      error.category === "unsupported" ? "unresolved" : "invalid",
      error.message,
    );
  return error instanceof AnalysisFailure
    ? result(
        station,
        error.status,
        error.message,
        {},
        error.obligations,
        error.diagnostics,
      )
    : result(
        station,
        "engine-failure",
        error instanceof Error ? error.message : String(error),
      );
}
function object(value: unknown, label: string): Record<string, unknown> {
  if (!value || typeof value !== "object" || Array.isArray(value))
    throw new AnalysisFailure("invalid", `${label} must be a JSON object`);
  return value as Record<string, unknown>;
}
function inputObject(
  input: string,
  keys: readonly string[],
  optional: readonly string[] = [],
): Record<string, unknown> {
  const parsed = object(parseStrictJson(input), "Input");
  return exactObject(parsed, [
    ...keys,
    ...optional.filter((key) => Object.hasOwn(parsed, key)),
  ]);
}
function sourceText(value: unknown): string {
  if (typeof value !== "string" || !value.trim())
    throw new AnalysisFailure(
      "invalid",
      "Source must be nonempty Pollyaxis text",
    );
  if (value.length > 50000)
    throw new AnalysisFailure(
      "unresolved",
      "Source exceeds this station's 50,000-character analysis budget",
    );
  return value;
}
function strings(
  value: unknown,
  label: string,
  limit = 24,
  limitStatus: "invalid" | "unresolved" = "unresolved",
): string[] {
  if (
    !Array.isArray(value) ||
    value.some((item) => typeof item !== "string" || !item)
  )
    throw new AnalysisFailure(
      "invalid",
      `${label} requires nonempty string entries`,
    );
  if (value.length > limit)
    throw new AnalysisFailure(
      limitStatus,
      `${label} exceeds its ${limit}-entry analysis extent`,
    );
  if (value.some((item) => item.length > 200))
    throw new AnalysisFailure(
      "unresolved",
      `${label} exceeds the 200-character entry analysis budget`,
    );
  return value as string[];
}
function checkSource(
  mathematics: MathematicalResult,
): ReturnType<typeof createCheckedSourceEvaluator> & {} {
  if (mathematics.static.status !== "checked")
    throw new AnalysisFailure(
      mathematics.static.status,
      "Source formation or static obligations prevent this analysis",
      mathematics.obligations,
      mathematics.diagnostics,
    );
  if (mathematics.mathematicalAdmission.status !== "admitted")
    throw new AnalysisFailure(
      mathematics.mathematicalAdmission.status,
      "Whole-source mathematical obligations prevent this analysis",
      mathematics.obligations,
      mathematics.diagnostics,
    );
  const evaluator = createCheckedSourceEvaluator(mathematics);
  if (!evaluator)
    throw new AnalysisFailure(
      "invalid",
      "The mathematical result has no authenticated source evaluator",
      [],
      mathematics.diagnostics,
    );
  return evaluator;
}

async function analyseAxesNative(
  input: string,
  context: LaboratoryContext,
): Promise<StationAnalysis> {
  let source: string | undefined;
  try {
    const raw = inputObject(input, [
      "source",
      "left",
      "right",
      "correspondence",
    ]);
    source = sourceText(raw.source);
    if (
      typeof raw.correspondence !== "string" ||
      !["identity", "positional"].includes(raw.correspondence)
    )
      throw new AnalysisFailure(
        "invalid",
        "Choose identity or positional correspondence explicitly",
      );
    const specification: AxesInput = {
      source,
      left: raw.left === null ? null : strings(raw.left, "Left coordinates"),
      right:
        raw.right === null ? null : strings(raw.right, "Right coordinates"),
      correspondence: raw.correspondence as AxesInput["correspondence"],
    };
    const scope = "laboratory:axes",
      sourceScope = "module:AxisCase",
      ref = (origin: string): NativeReference => ({
        origin,
        revision: "1",
        scope,
      });
    const dimensions: DimensionalEnvironment = {
      values: {},
      native: { environment: context.environment, scope },
      maxSteps: 20000,
    };
    const interpretation = ref("laboratory:axes:TextCoordinates");
    const domain = (
      name: string,
      coordinates: string[] | null,
      ordered = false,
    ): DimensionalDomain =>
      required(
        coordinates === null
          ? makeSymbolicDomain(
              ref(name),
              textType,
              ref(`${name}:unavailable-observer`),
              interpretation,
            )
          : makeFiniteDomain(
              ref(name),
              textType,
              coordinates.map((key) => ({ key, value: text(key) })),
              ordered ? coordinates : undefined,
              interpretation,
            ),
      );
    const leftDomain = domain("left-domain", specification.left),
      rightDomain = domain("right-domain", specification.right);
    const domainBinding = context.environment.modules
      .find((module) => module.name === "Dimensions")
      ?.bindings.find((binding) => binding.name === "Domain");
    if (!domainBinding)
      throw new AnalysisFailure(
        "unresolved",
        "The selected interface environment has no Dimensions::Domain descriptor",
      );
    const type = application(
      atom(domainBinding.origin, domainBinding.kind, domainBinding.positive),
      [atom(standardOrigin("Core", "Text"))],
      TYPE,
    );
    const imported = [
      ["leftDomain", leftDomain],
      ["rightDomain", rightDomain],
    ] as const;
    const nativeValues = Object.fromEntries(
      imported.map(([name, value]) => {
        const reference = {
          origin: `laboratory:axes:Input::${name}`,
          revision: "1",
          scope: "laboratory:axes:Input",
        };
        return [
          reference.origin,
          {
            reference,
            value: bindDimensionalObject(value, dimensions, reference, [
              scope,
              sourceScope,
              "unit:axes.pollyaxis",
            ]),
          },
        ];
      }),
    );
    const environment = lockInterfaces({
      ...context.environment,
      modules: [
        ...context.environment.modules,
        {
          name: "Input",
          origin: "laboratory:axes:Input",
          revision: "1",
          bindings: imported.map(([name]) => ({
            name,
            origin: `laboratory:axes:Input::${name}`,
            category: "value" as const,
            type,
          })),
        },
      ],
    });
    dimensions.native.environment = environment;
    const mathematics = await processMathematics(
      [{ id: "axes.pollyaxis", source }],
      context.tables,
      environment,
      { nativeValues, dimensions: { values: dimensions.values } },
    );
    const evaluator = checkSource(mathematics);
    const axis = (entry: string): DimensionalAxisReference => {
      const observation = evaluator.invoke(entry, [], undefined, {
        callerScope: scope,
        dimensions,
      });
      if (observation.category === "invalidity")
        throw new AnalysisFailure(
          "invalid",
          observation.reason ?? "Axis entry is invalid",
          observation.obligations,
        );
      const resolved = required(
        resolveDimensionalObject(required(observation), dimensions),
      );
      if (resolved.tag !== "axis-reference")
        throw new AnalysisFailure(
          "invalid",
          "The selected source entry must return a Dimensions::AxisReference",
        );
      return resolved;
    };
    const left = axis("module:AxisCase::left"),
      right = axis("module:AxisCase::right");
    const leftSpace = required(identified(left, leftDomain)),
      rightSpace = required(identified(right, rightDomain));
    const nominal = selectDimensionalCorrespondence(
      leftSpace,
      rightSpace,
      { kind: "identity-exact", policy: "Outer" },
      dimensions,
    );
    const selectedLeft =
      specification.correspondence === "identity"
        ? leftSpace
        : required(
            positional(domain("left-ordered", specification.left, true)),
          );
    const selectedRight =
      specification.correspondence === "identity"
        ? rightSpace
        : required(
            positional(domain("right-ordered", specification.right, true)),
          );
    const correspondence = selectDimensionalCorrespondence(
      selectedLeft,
      selectedRight,
      {
        kind:
          specification.correspondence === "identity"
            ? "identity-exact"
            : "positional-exact",
      },
      dimensions,
    );
    const pairs: { left: string; right: string }[] = [];
    if (correspondence.status === "established" && correspondence.value) {
      const coordinates = required(
        enumerateDimensionalSpace(selectedLeft, dimensions),
      );
      for (const coordinate of coordinates) {
        const mapped = required(
          correspondence.value.leftToRight(coordinate.data),
        );
        const a = coordinateComponents(coordinate.data),
          b = coordinateComponents(mapped);
        pairs.push({
          left: [...(a?.values() ?? [])]
            .map((component) => component.key)
            .join(", "),
          right: [...(b?.values() ?? [])]
            .map((component) => component.key)
            .join(", "),
        });
      }
    }
    return {
      ...result(
        "axes",
        correspondence.status,
        correspondence.reason ??
          `${specification.correspondence === "identity" ? "Identity" : "Explicit positional"} correspondence is established`,
        {
          left: {
            reference: left.reference,
            key: left.key,
            provenance: left.provenance,
            coordinates: specification.left,
            domain: leftDomain.key,
          },
          right: {
            reference: right.reference,
            key: right.key,
            provenance: right.provenance,
            coordinates: specification.right,
            domain: rightDomain.key,
          },
          nominal: {
            status: nominal.status,
            reason: nominal.reason,
            sameOrigin: left.key === right.key,
          },
          correspondence: {
            kind: specification.correspondence,
            status: correspondence.status,
            reason: correspondence.reason,
            candidates: correspondence.candidates,
            pairs,
          },
          sourceDigests: mathematics.static.sources,
          interfaces: mathematics.static.dependencies,
        },
        correspondence.obligations,
        mathematics.diagnostics,
      ),
      sourceDocuments: [{ id: "axes.pollyaxis", text: source }],
    };
  } catch (error) {
    return {
      ...caught("axes", error),
      ...(source
        ? { sourceDocuments: [{ id: "axes.pollyaxis", text: source }] }
        : {}),
    };
  }
}

function pairInput(value: unknown, label: string): { x: string; y: string } {
  const row = exactObject(value, ["x", "y"], label);
  for (const name of ["x", "y"])
    if (
      typeof row[name] !== "string" ||
      !/^(0|-?[1-9][0-9]*)$/.test(row[name] as string) ||
      (row[name] as string).length > 120
    )
      throw new AnalysisFailure(
        "invalid",
        `${label}.${name} must be a canonical exact Integer string`,
      );
  if (Object.keys(row).some((key) => key !== "x" && key !== "y"))
    throw new AnalysisFailure(
      "invalid",
      `${label} contains an undeclared coordinate`,
    );
  return row as { x: string; y: string };
}
function readPair(configuration: CompleteConfiguration): {
  x: string;
  y: string;
} {
  const x = configuration.data.values.x,
    y = configuration.data.values.y;
  if (x.tag !== "integer" || y.tag !== "integer")
    throw new AnalysisFailure(
      "invalid",
      "Configuration does not contain the exact Integer pair",
    );
  return { x: String(x.value), y: String(y.value) };
}
function pairAuthority() {
  const scope = "laboratory:collective",
    ref = (origin: string): NativeReference => ({
      origin,
      revision: "1",
      scope,
    });
  const allowedRoots = new Set<string>(),
    proof: ProofContext = { scope, assumptions: {}, trusted: {}, allowedRoots };
  const checkers: Record<string, ExecutionChecker> = {},
    laws: Record<string, ExecutionLaw> = {};
  const consumer: ExecutionConsumer = { scope, proof, checkers, laws },
    conditions: NativeReference[] = [];
  const checker: ExecutionChecker["evaluate"] = (change: CompleteChange) => {
    for (const configuration of [change.before.data, change.after]) {
      const x = configuration.values.x,
        y = configuration.values.y;
      if (
        Object.keys(configuration.values).length !== 2 ||
        x?.tag !== "integer" ||
        y?.tag !== "integer"
      )
        return executionFailure(
          "invalid",
          "The fixed pair law requires exactly two Integer coordinates",
        );
      if (x.value + y.value !== 10n)
        return executionFailure(
          "refuted",
          "The complete starting and resulting pairs must both satisfy x + y = 10",
        );
    }
    if (
      executionDigest({
        ...change.before.data,
        values: change.after.values,
      }) !== executionDigest(change.after)
    )
      return executionFailure(
        "refuted",
        "The fixed pair law permits no other configuration change",
      );
    if (
      change.description.length !== 2 ||
      change.description.some((part, index) => {
        const name = index === 0 ? "x" : "y",
          value = part.arguments[0],
          after = change.after.values[name];
        return (
          executionReferenceKey(part.operation) !==
            executionReferenceKey(ref(`laboratory:collective::set-${name}`)) ||
          part.arguments.length !== 1 ||
          value?.tag !== "integer" ||
          after.tag !== "integer" ||
          value.value !== after.value ||
          part.resourceUses.length !== 0 ||
          (part.creates?.length ?? 0) !== 0 ||
          (part.requires?.length ?? 0) !== 0
        );
      })
    )
      return executionFailure(
        "invalid",
        "The complete description does not denote the proposed pair under the fixed host law",
      );
    return executionEstablished(true);
  };
  const sourceDigest = executionDigest([
    "laboratory:collective:complete-pair-law/1",
    "x+y=10",
    checker.toString(),
  ]);
  for (const purpose of [
    "meaning",
    "preservation",
    "continuity",
    "resources",
    "observation",
  ] as ExecutionLawPurpose[]) {
    const description = {
      reference: ref(`laboratory:collective:sum-ten:${purpose}`),
      checker: ref(`laboratory:collective:checker:${purpose}`),
      sourceDigest,
      consumerScopes: [scope],
      purpose,
      statement: {
        tag: "atom" as const,
        origin: `laboratory:collective:complete-pair:${purpose}`,
      },
    };
    checkers[executionReferenceKey(description.checker)] = {
      reference: description.checker,
      sourceDigest,
      evaluate: checker,
    };
    const root = `host-fixture:${purpose}`,
      statement = executionLawStatement(description);
    proof.trusted[root] = statement;
    allowedRoots.add(root);
    const evidence: ExecutionProof = {
      nodes: [
        {
          id: root,
          rule: "trusted",
          root,
          conclusion: statement,
          premises: [],
        },
      ],
      target: root,
    };
    const law = required(admitExecutionLaw(description, evidence, consumer));
    laws[executionReferenceKey(law.reference)] = law;
    conditions.push(law.reference);
  }
  return {
    scope,
    ref,
    consumer,
    conditions,
    sourceDigest,
    roots: [...allowedRoots],
    laws: Object.values(laws).map(
      ({
        reference,
        checker: checkerReference,
        purpose,
        sourceDigest: digest,
      }) => ({
        reference,
        checker: checkerReference,
        purpose,
        sourceDigest: digest,
      }),
    ),
  };
}

async function analyseCollectiveNative(
  input: string,
  _context: LaboratoryContext,
): Promise<StationAnalysis> {
  try {
    const raw = inputObject(input, ["established", "proposal", "authority"]),
      established = pairInput(raw.established, "Established pair"),
      proposal = pairInput(raw.proposal, "Proposal");
    if (
      typeof raw.authority !== "string" ||
      !["sum-ten", "missing", "stale"].includes(raw.authority)
    )
      throw new AnalysisFailure(
        "invalid",
        "The request cannot supply authority; select the fixed sum-ten fixture, missing authority, or stale assessment",
      );
    const specification: CollectiveInput = {
      established,
      proposal,
      authority: raw.authority as CollectiveInput["authority"],
    };
    if (BigInt(established.x) + BigInt(established.y) !== 10n)
      throw new AnalysisFailure(
        "invalid",
        "The supplied starting pair is not an established configuration of the fixed sum-ten fixture",
      );
    const authority = pairAuthority();
    const conditions =
      specification.authority === "missing"
        ? authority.conditions.filter(
            (reference) => !reference.origin.endsWith(":meaning"),
          )
        : authority.conditions;
    const initial = {
      ...emptyConfiguration(),
      values: { x: integer(established.x), y: integer(established.y) },
      conditions,
    };
    const machine = new NativeExecutionMachine(
      initial,
      authority.consumer,
      `laboratory:collective:configuration:${executionDigest(initial)}`,
    );
    const before = machine.current();
    const describe = (
      pair: { x: string; y: string },
      id: string,
    ): { compose: ChangeContribution[] } => ({
      compose: (["x", "y"] as const).map((name) => ({
        occurrence: `${id}:${name}`,
        operation: authority.ref(`laboratory:collective::set-${name}`),
        arguments: [integer(pair[name])],
        resourceUses: [],
      })),
    });
    const prepare = (pair: { x: string; y: string }, id: string) =>
      required(
        machine.prepare(describe(pair, id), {
          ...machine.current().data,
          values: { x: integer(pair.x), y: integer(pair.y) },
        }),
      );
    const isolated = [
      { x: proposal.x, y: established.y },
      { x: established.x, y: proposal.y },
    ].map((pair, index) => {
      const assessment = machine.assess(prepare(pair, `isolated-${index}`));
      return {
        pair,
        status: assessment.status,
        axes: assessment.axes,
        obligations: assessment.obligations,
      };
    });
    const prepared = prepare(proposal, "complete"),
      assessment = machine.assess(prepared);
    let intervening:
      | {
          pair: { x: string; y: string };
          reference: NativeReference;
          digest: string;
        }
      | undefined;
    if (specification.authority === "stale") {
      const pair = {
        x: String(BigInt(established.x) - 1n),
        y: String(BigInt(established.y) + 1n),
      };
      const committed = required(
        machine.commit(machine.assess(prepare(pair, "intervening"))),
      );
      intervening = {
        pair: readPair(committed),
        reference: committed.reference,
        digest: committed.digest,
      };
    }
    const beforeAttempt = machine.current(),
      unchanged =
        prepared.afterDigest === before.digest &&
        specification.authority !== "stale";
    const commit =
      unchanged && assessment.status === "established"
        ? executionEstablished(machine.current())
        : machine.commit(assessment);
    const after = machine.current();
    const data = {
      established,
      proposal,
      before: {
        pair: readPair(before),
        reference: before.reference,
        digest: before.digest,
      },
      beforeAttempt: {
        pair: readPair(beforeAttempt),
        reference: beforeAttempt.reference,
        digest: beforeAttempt.digest,
      },
      after: {
        pair: readPair(after),
        reference: after.reference,
        digest: after.digest,
      },
      assessment: {
        status: assessment.status,
        axes: assessment.axes,
        obligations: assessment.obligations,
        change: assessment.change.id,
      },
      commit: {
        status: commit.status,
        reason: commit.reason,
        unchanged: commit.status === "established" && unchanged,
      },
      isolated,
      intervening,
      transitions: machine.transitions().map((transition) => ({
        before: readPair(transition.before),
        after: readPair(transition.after),
        beforeReference: transition.before.reference,
        afterReference: transition.after.reference,
        beforeDigest: transition.before.digest,
        afterDigest: transition.after.digest,
        contributions: transition.description.map((part) => part.occurrence),
      })),
      authority: {
        profile: "laboratory:collective:complete-pair-law/1",
        sourceDigest: authority.sourceDigest,
        roots: authority.roots,
        laws: authority.laws,
        appliedConditions: conditions,
        missingMeaningAuthority: specification.authority === "missing",
        premise:
          "This host admits the displayed, exact complete-pair checking procedure. Input labels cannot add trusted premises or checking procedures.",
      },
    };
    const summary =
      commit.status !== "established"
        ? (commit.reason ??
          `The complete change is ${commit.status}; its proposed pair was not published`)
        : unchanged
          ? "The proposal is already the established pair; no transition was requested"
          : "The native engine assessed and committed the complete pair as one transition";
    return result("collective", commit.status, summary, data, [
      ...assessment.obligations,
      ...commit.obligations,
    ]);
  } catch (error) {
    return caught("collective", error);
  }
}

const fields = ["x", "y", "z"];
function booleanRows(
  rows: readonly FiniteObservationRow[],
): Record<string, boolean>[] {
  return rows.map((row) =>
    Object.fromEntries(
      Object.entries(row).map(([name, value]) => {
        if (value.tag !== "boolean")
          throw new AnalysisFailure(
            "invalid",
            `Observation ${name} is not Boolean`,
          );
        return [name, value.value];
      }),
    ),
  );
}
function queryFailure(query: RelationQueryResult): void {
  if (query.outcome !== "complete" && query.outcome !== "no-solution")
    throw new AnalysisFailure(
      query.status,
      query.reason ?? `The finite relation query is ${query.outcome}`,
      query.obligations,
    );
}
function membershipSource(
  names: readonly string[],
  rows: readonly FiniteObservationRow[],
): string {
  const values = booleanRows(rows);
  return values.length
    ? values
        .map(
          (row) =>
            `(${names.map((name) => (row[name] ? name : `(not ${name})`)).join(" and ")})`,
        )
        .join(" or ")
    : "false";
}

async function analyseJointNative(
  input: string,
  context: LaboratoryContext,
): Promise<StationAnalysis> {
  let source: string | undefined;
  let generatedSource: string | undefined;
  try {
    const raw = inputObject(
      input,
      ["source", "relation", "domain", "coverage"],
      ["components"],
    );
    source = sourceText(raw.source);
    if (typeof raw.relation !== "string" || !raw.relation)
      throw new AnalysisFailure(
        "invalid",
        "Select the exact source relation origin",
      );
    if (
      !Array.isArray(raw.domain) ||
      raw.domain.length > 2 ||
      raw.domain.some((value) => typeof value !== "boolean")
    )
      throw new AnalysisFailure(
        "invalid",
        "The explicit Boolean domain must contain at most false and true",
      );
    if (raw.coverage !== "complete" && raw.coverage !== "partial")
      throw new AnalysisFailure(
        "invalid",
        "State complete or partial finite-domain coverage",
      );
    let components: JointInput["components"];
    if (raw.components !== undefined) {
      const supplied = exactObject(
        raw.components,
        ["left", "right", "boundary", "leftFields", "rightFields"],
        "$.components",
      );
      if (
        typeof supplied.left !== "string" ||
        !supplied.left ||
        typeof supplied.right !== "string" ||
        !supplied.right
      )
        throw new AnalysisFailure(
          "invalid",
          "Independent components require their exact source origins",
        );
      components = {
        left: supplied.left,
        right: supplied.right,
        boundary: strings(supplied.boundary, "Shared boundary", 3, "invalid"),
        leftFields: strings(supplied.leftFields, "Left fields", 3, "invalid"),
        rightFields: strings(
          supplied.rightFields,
          "Right fields",
          3,
          "invalid",
        ),
      };
      const extent = [
        ...components.boundary,
        ...components.leftFields,
        ...components.rightFields,
      ];
      if (
        extent.length !== 3 ||
        new Set(extent).size !== 3 ||
        extent.some((name) => !fields.includes(name))
      )
        throw new AnalysisFailure(
          "invalid",
          "Boundary and private component fields must partition x, y and z exactly",
        );
    }
    const scope = "laboratory:joint",
      ref = (origin: string): NativeReference => ({
        origin,
        revision: "1",
        scope,
      }),
      configuration = ref(
        `laboratory:joint:configuration:${executionDigest(input)}`,
      );
    const native: RelationContext = {
      native: { environment: context.environment, scope },
      maxAssignments: 1000,
      maxResults: 1000,
    };
    const mathematics = await processMathematics(
      [{ id: "joint.pollyaxis", source }],
      context.tables,
      context.environment,
    );
    const evaluator = checkSource(mathematics),
      report = inspectSourceRelations(evaluator.graph, evaluator.staticResult, {
        evaluate: evaluator.evaluateCheckedExpression,
        consumerScopes: [scope],
      });
    if (report.status !== "established")
      throw new AnalysisFailure(
        report.status,
        "Every declared source relation requires its admitted formation and semantics",
        report.relations
          .filter((item) => item.status !== "established")
          .map((item) => ({
            role: "relationship-formation",
            status: item.status,
            reason: item.reason,
            origin: item.origin,
          })),
        mathematics.diagnostics,
      );
    const domain = required(
      makeRelationDomain(
        ref("laboratory:joint:Boolean"),
        booleanType,
        (raw.domain as boolean[]).map(bool),
        { consumerScopes: [scope], coverage: raw.coverage },
      ),
    );
    const solve = (origin: string, names: string[], observations = names) =>
      solveSourceRelation(
        report,
        origin,
        {
          scope: configuration,
          domains: Object.fromEntries(names.map((name) => [name, domain])),
          observations,
          claim: "complete",
        },
        native,
      );
    const complete = solve(raw.relation, fields);
    const baseData = {
      sourceRelation: raw.relation,
      sourceReport: report,
      query: complete,
      complete: booleanRows(complete.observations),
      sourceDigests: mathematics.static.sources,
    };
    if (!["complete", "no-solution"].includes(complete.outcome))
      return {
        ...result(
          "joint",
          complete.status,
          complete.reason ??
            `The requested joint relation is ${complete.outcome}`,
          baseData,
          complete.obligations,
          mathematics.diagnostics,
        ),
        sourceDocuments: [{ id: "joint.pollyaxis", text: source }],
      };
    const views = [
      ["x", "y"],
      ["x", "z"],
      ["y", "z"],
    ].map((names) => {
      const query = solve(raw.relation as string, fields, names);
      queryFailure(query);
      return { names, query };
    });
    // Reify the computed finite projections as ordinary Pollyaxis conditions.
    // The existing source checker and relation solver perform the join; this
    // adapter supplies no alternative evaluator or JavaScript parity predicate.
    const joinCondition = views
      .map(
        ({ names, query }) =>
          `(${membershipSource(names, query.observations)})`,
      )
      .join(" and ");
    const originalCondition = membershipSource(fields, complete.observations);
    const declaration = (name: string, condition: string) =>
      `relation ${name}(x:Core::Boolean,y:Core::Boolean,z:Core::Boolean) semantics Relations::Classical { condition admitted: ${condition}; }`;
    const joinedSource = `module ProjectionJoin { import Core import Relations ${declaration("Joined", joinCondition)} ${declaration("Extra", `(${joinCondition}) and not (${originalCondition})`)} ${declaration("Missing", `(${originalCondition}) and not (${joinCondition})`)} ${declaration("Candidates", "true")} }`;
    generatedSource = joinedSource;
    const joinedMathematics = await processMathematics(
        [{ id: "projection-join.pollyaxis", source: joinedSource }],
        context.tables,
        context.environment,
      ),
      joinedEvaluator = checkSource(joinedMathematics);
    const joinedReport = inspectSourceRelations(
      joinedEvaluator.graph,
      joinedEvaluator.staticResult,
      {
        evaluate: joinedEvaluator.evaluateCheckedExpression,
        consumerScopes: [scope],
      },
    );
    const projectedQuery = (name: string) => {
      const query = solveSourceRelation(
        joinedReport,
        `module:ProjectionJoin::${name}`,
        {
          scope: configuration,
          domains: Object.fromEntries(fields.map((field) => [field, domain])),
          observations: fields,
          claim: "complete",
        },
        native,
      );
      queryFailure(query);
      return query;
    };
    const joined = projectedQuery("Joined"),
      extra = projectedQuery("Extra"),
      missing = projectedQuery("Missing"),
      candidates = projectedQuery("Candidates");
    // Both set differences are themselves completely evaluated source relations.
    // They compare the projected representation without asserting that its
    // components were independently supplied.
    const projectionComparison = {
      status:
        extra.observations.length || missing.observations.length
          ? ("refuted" as const)
          : ("established" as const),
      extra: booleanRows(extra.observations),
      missing: booleanRows(missing.observations),
      complete: true,
      independentComponentsSupplied: false,
      strongIndependenceProved: false,
    };
    const relation = (
      origin: string,
      names: string[],
      rows: readonly FiniteObservationRow[],
    ): FiniteOutcomeRelation => ({
      reference: ref(origin),
      configuration,
      fields: names,
      rows,
      coverage: "complete",
    });
    const field = (name: string) => ({ name, type: booleanType });
    const factorisation = components
      ? (() => {
          const leftNames = [...components.boundary, ...components.leftFields],
            rightNames = [...components.boundary, ...components.rightFields],
            left = solve(components.left, leftNames),
            right = solve(components.right, rightNames);
          queryFailure(left);
          queryFailure(right);
          return verifyFiniteFactorisation(
            {
              configuration,
              boundary: components.boundary.map(field),
              leftFields: components.leftFields.map(field),
              rightFields: components.rightFields.map(field),
              joint: relation(
                raw.relation as string,
                fields,
                complete.observations,
              ),
              left: relation(components.left, leftNames, left.observations),
              right: relation(components.right, rightNames, right.observations),
            },
            native,
          );
        })()
      : undefined;
    const data = {
      ...baseData,
      projections: views.map(({ names, query }) => ({
        fields: names,
        rows: booleanRows(query.observations),
        search: query.search,
      })),
      joined: booleanRows(joined.observations),
      projectionComparison,
      extra: booleanRows(extra.observations),
      factorisation: factorisation
        ? {
            status: factorisation.status,
            reason: factorisation.reason,
            conclusion: factorisation.value
              ? {
                  ...factorisation.value,
                  jointOnly: booleanRows(factorisation.value.jointOnly),
                  productOnly: booleanRows(factorisation.value.productOnly),
                }
              : undefined,
          }
        : {
            status: "unresolved",
            reason:
              "No independent component relations were supplied. The joint relation's own projections do not establish independence.",
          },
      generatedSource: joinedSource,
      generatedSourceDigests: joinedMathematics.static.sources,
      candidates: booleanRows(candidates.observations),
    };
    const chosen = factorisation ?? {
      status: "unresolved" as const,
      reason:
        "Supply independently declared component relations before requesting factorisation",
      obligations: [
        {
          role: "independent-components",
          status: "unresolved",
          reason: "Projections of the joint relation are insufficient",
        },
      ],
    };
    return {
      ...result(
        "joint",
        chosen.status,
        chosen.reason ??
          "The explicitly supplied finite joint and component relations reconstruct each other",
        data,
        [
          ...complete.obligations,
          ...joined.obligations,
          ...extra.obligations,
          ...missing.obligations,
          ...candidates.obligations,
          ...chosen.obligations,
        ],
        [...mathematics.diagnostics, ...joinedMathematics.diagnostics],
      ),
      sourceDocuments: [
        { id: "joint.pollyaxis", text: source },
        { id: "projection-join.pollyaxis", text: joinedSource },
      ],
    };
  } catch (error) {
    return {
      ...caught("joint", error),
      sourceDocuments: [
        ...(source ? [{ id: "joint.pollyaxis", text: source }] : []),
        ...(generatedSource
          ? [{ id: "projection-join.pollyaxis", text: generatedSource }]
          : []),
      ],
    };
  }
}

function inputDiagnostics(
  station: keyof typeof mechanism,
  input: string,
  analysis: StationAnalysis,
): StationAnalysis {
  const id = `${station}.input.json`;
  const diagnostics = [...analysis.diagnostics];
  if (
    !diagnostics.length &&
    ["invalid", "unresolved", "engine-failure"].includes(analysis.status)
  ) {
    const judgement =
      analysis.status === "invalid"
        ? "established-invalidity"
        : analysis.status === "engine-failure"
          ? "engine-failure"
          : "unresolved";
    const item = diagnostic(
      id,
      {
        start: 0,
        end: new TextEncoder().encode(input).length,
        line: 1,
        column: 0,
      },
      analysis.status === "invalid"
        ? "E_LAB_INPUT"
        : analysis.status === "unresolved"
          ? "E_LAB_UNRESOLVED"
          : "E_ENGINE",
      "execution",
      judgement,
      analysis.summary,
    );
    item.obligations = analysis.obligations;
    if (analysis.status === "unresolved" && /budget|exceeds .*limit|analysis extent|limit (?:exceeded|reached)/i.test(analysis.summary))
      item.capability = {kind:"resource-limit",detail:analysis.summary};
    diagnostics.push(item);
  }
  return {
    ...analysis,
    diagnostics,
    sourceDocuments: [{ id, text: input }, ...(analysis.sourceDocuments ?? [])],
  };
}
export async function analyseAxes(
  input: string,
  context: LaboratoryContext,
): Promise<StationAnalysis> {
  return inputDiagnostics(
    "axes",
    input,
    await analyseAxesNative(input, context),
  );
}
export async function analyseCollective(
  input: string,
  context: LaboratoryContext,
): Promise<StationAnalysis> {
  return inputDiagnostics(
    "collective",
    input,
    await analyseCollectiveNative(input, context),
  );
}
export async function analyseJoint(
  input: string,
  context: LaboratoryContext,
): Promise<StationAnalysis> {
  return inputDiagnostics(
    "joint",
    input,
    await analyseJointNative(input, context),
  );
}
