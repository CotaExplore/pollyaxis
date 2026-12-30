import type { SyntaxNode } from "../pollyaxis/ast.ts";
import type { Diagnostic } from "../pollyaxis/diagnostics.ts";
import type { GroupingTree } from "../pollyaxis/grouping.ts";
import { analyseMathematics, createCheckedSourceEvaluator, type MathematicalResult } from "../pollyaxis/mathematics.ts";
import { prepareSourceExecution, runSourceExecution, type SourceExecutionOutcome } from "../pollyaxis/runner.ts";
import type { SourceSpan } from "../pollyaxis/source.ts";
import type { SourceProcessingResult } from "../pollyaxis/source-pipeline.ts";
import { prepareProgrammeSources } from "../pollyaxis/static-checker.ts";
import { kindKey, termKey } from "../pollyaxis/types.ts";
import type { LaboratoryContext } from "./context.ts";
import type { AnalysisStatus, StationAnalysis } from "./types.ts";

export type SourceTree = {
  kind: string;
  label: string;
  source: string;
  span: SourceSpan;
  text: string;
  children: SourceTree[];
};
export type SourceDeclaration = {
  origin: string;
  name: string;
  category: string;
  source: string;
  span: SourceSpan;
  sourceSpan?: SourceSpan;
  code?: string;
  type: string;
  kind: string;
  dependencies: string[];
};
export type SourceEdge = { from: string; to: string; fromName: string; toName: string };
export type OrderData = {
  declarations: SourceDeclaration[];
  edges: SourceEdge[];
  execution: SourceExecutionOutcome;
  trees: SourceTree[];
};
export type LogicData = {
  sourceStatus: SourceProcessingResult["status"];
  trees: SourceTree[];
  tokens: SourceProcessingResult["tokens"];
  binders: SourceDeclaration[];
  checks: MathematicalResult["checks"];
};
export type CallsData = {
  sourceStatus: SourceProcessingResult["status"];
  trees: SourceTree[];
  declarations: SourceDeclaration[];
  calls: { source: string; span: SourceSpan; target: string; status: string; result: string; resultKind: string; substitution: Record<string, string>; constraints: unknown[]; witnesses?: unknown[] }[];
  contracts: MathematicalResult["checks"];
  recursion: MathematicalResult["recursion"];
};

const summaries: Record<AnalysisStatus, string> = {
  established: "The supplied source satisfies the reported checks.",
  refuted: "A required proposition is refuted by the supplied source.",
  invalid: "The supplied source contains an established error.",
  ambiguous: "Distinct source meanings or generic instantiations remain.",
  contradictory: "Applicable constraints or evidence are contradictory.",
  unresolved: "Required analysis or evidence remains unresolved.",
  "application-failure": "The source entry returned an application error.",
  continuing: "Native execution is continuing under its observation contract.",
  "engine-failure": "The engine could not complete this analysis.",
  cancelled: "The execution was cancelled.",
};

function statusOf(mathematics: MathematicalResult, diagnostics: readonly Diagnostic[] = mathematics.diagnostics): AnalysisStatus {
  if (mathematics.status === "engine-failure" || diagnostics.some(item => item.judgement === "engine-failure")) return "engine-failure";
  if (mathematics.static.diagnostics.some(item => item.judgement === "established-invalidity")) return "invalid";
  if (mathematics.checks.some(item => item.status === "contradictory") || diagnostics.some(item => item.judgement === "established-contradiction")) return "contradictory";
  if (diagnostics.some(item => item.judgement === "established-ambiguity")) return "ambiguous";
  if (mathematics.static.status === "invalid" || mathematics.checks.some(item => item.status === "invalid")) return "invalid";
  if (mathematics.checks.some(item => item.status === "refuted")) return "refuted";
  if (mathematics.status === "invalid") return "invalid";
  if (mathematics.status === "unresolved") return "unresolved";
  return "established";
}

function slice(input: string, span: SourceSpan): string {
  return new TextDecoder().decode(new TextEncoder().encode(input).slice(span.start, span.end));
}

function trees(source: SourceProcessingResult, input: string): SourceTree[] {
  const groupings = new Map(source.groupings.map(group => [group.node, group.result]));
  const ordinary = (node: SyntaxNode): SourceTree => ({
    kind: node.kind,
    label: node.kind + (node.name ? " " + node.name : node.value ? " " + node.value : ""),
    source: source.source,
    span: { ...node.span },
    text: slice(input, node.span),
    children: (node.children ?? []).map(display),
  });
  const grouped = (tree: GroupingTree): SourceTree => tree.kind === "operand" ? display(tree.node) : {
    kind: "grouped-operator",
    label: tree.fixity + " " + tree.operator.value,
    source: source.source,
    span: { ...tree.operator.span },
    text: slice(input, tree.operator.span),
    children: tree.children.map(grouped),
  };
  const display = (node: SyntaxNode): SourceTree => {
    const group = groupings.get(node);
    if (group?.status === "unique" && group.trees.length === 1) {
      const result = grouped(group.trees[0]);
      return { ...result, span: { ...node.span }, text: slice(input, node.span) };
    }
    return ordinary(node);
  };
  return source.items.map(display);
}

function sourceDeclarations(mathematics: MathematicalResult, source: SourceProcessingResult | undefined, input: string): SourceDeclaration[] {
  const evaluator = createCheckedSourceEvaluator(mathematics);
  return mathematics.static.declarations.map(declaration => {
    const symbol = evaluator?.graph.symbols.get(declaration.origin);
    const topLevel = symbol?.node && source?.items.includes(symbol.node);
    return {
      origin: declaration.origin,
      name: declaration.name,
      category: declaration.category,
      source: declaration.source,
      span: { ...declaration.span },
      ...(topLevel && symbol.node ? { sourceSpan: { ...symbol.node.span }, code: slice(input, symbol.node.span) } : {}),
      type: termKey(declaration.type),
      kind: kindKey(declaration.type.kind),
      dependencies: [...declaration.dependencies],
    };
  });
}

function details(mathematics: MathematicalResult, parsed: SourceProcessingResult | undefined, input: string): Record<string, unknown> {
  return {
    sourceStatus: parsed?.status ?? "engine-failure",
    staticStatus: mathematics.static.status,
    mathematicalStatus: mathematics.status,
    mathematicalAdmission: mathematics.mathematicalAdmission,
    semanticAdmission: mathematics.semanticAdmission,
    sourceDigests: mathematics.static.sources,
    dependencies: mathematics.static.dependencies,
    coverage: parsed?.coverage,
    references: mathematics.static.references,
    checks: mathematics.checks,
    sourceEvidence: mathematics.sourceEvidence,
    capabilityGaps: mathematics.capabilityGaps,
    trees: parsed ? trees(parsed, input) : [],
  };
}

export async function analyseOrder(input: string, context: LaboratoryContext): Promise<StationAnalysis> {
  const sourceId = "order.pollyaxis";
  const prepared = await prepareSourceExecution([{ id: sourceId, source: input }], context.tables, context.environment);
  const mathematics = prepared.mathematics;
  const parsed = createCheckedSourceEvaluator(mathematics)?.graph.sources.find(source => source.source === sourceId);
  const execution = await runSourceExecution(prepared, {
    id: "order-observation",
    profile: prepared.profile,
    normativeSpecification: prepared.normativeSpecification,
    sourceDigests: { ...prepared.sourceDigests },
    interfaceDigests: { ...prepared.interfaceDigests },
    arguments: [],
  });
  const declarations = sourceDeclarations(mathematics, parsed, input).filter(declaration => declaration.sourceSpan);
  const names = new Map(declarations.map(declaration => [declaration.origin, declaration.name]));
  const edges = declarations.flatMap(declaration => declaration.dependencies.filter(origin => names.has(origin)).map(origin => ({
    from: origin,
    to: declaration.origin,
    fromName: names.get(origin)!,
    toName: declaration.name,
  })));
  let status = statusOf(mathematics, execution.diagnostics);
  if (status === "established") {
    if (execution.status === "invalid") status = "invalid";
    else if (execution.status === "cancelled") status = "cancelled";
    else if (execution.status === "application-failure") status = "application-failure";
    else if (execution.status === "continuing") status = "continuing";
    else if (execution.status === "engine-failure") status = "engine-failure";
    else if (execution.status !== "completed") status = "unresolved";
  }
  return {
    status,
    summary: execution.status === "completed" ? execution.completion === "library" ? "Source checking completed; this library has no selected entry." : "The selected source entry completed through the native execution engine." : status === "application-failure" || status === "continuing" ? execution.reason ?? summaries[status] : status !== "established" ? summaries[status] : execution.reason ?? summaries[status],
    mechanism: "prepareSourceExecution / source binding graph / runSourceExecution",
    diagnostics: [...execution.diagnostics],
    obligations: [...prepared.admissionObligations, ...execution.obligations],
    data: { ...details(mathematics, parsed, input), declarations, edges, execution },
    sourceDocuments: [{ id: sourceId, text: input }],
    scope: "The complete supplied programme, its resolved source dependencies and its declared entry with no supplied arguments. Values come from native execution; absent entry and unsupported observations retain their actual outcomes.",
    limitations: [...prepared.capabilityGaps],
  };
}

async function analyseSource(input: string, context: LaboratoryContext, sourceId: string) {
  const parsed = await prepareProgrammeSources([{ id: sourceId, source: input }], context.tables, context.environment);
  const mathematics = analyseMathematics(parsed, context.environment);
  return { parsed: parsed[0], mathematics };
}

export async function analyseLogic(input: string, context: LaboratoryContext): Promise<StationAnalysis> {
  const sourceId = "logic.pollyaxis";
  const { parsed, mathematics } = await analyseSource(input, context, sourceId);
  const status = statusOf(mathematics);
  const declarations = sourceDeclarations(mathematics, parsed, input);
  return {
    status,
    summary: summaries[status],
    mechanism: "prepareProgrammeSources / Unicode 18 binding validation / analyseMathematics",
    diagnostics: mathematics.diagnostics,
    obligations: mathematics.obligations,
    data: { ...details(mathematics, parsed, input), tokens: parsed.tokens, binders: declarations.filter(declaration => declaration.category === "quantified"), declarations, groupings: parsed.groupings },
    sourceDocuments: [{ id: sourceId, text: input }],
    scope: "Actual tokens, normalized lexical identities, logical grouping and scoped mathematical checks of the complete supplied source. Syntax validity is reported separately from proposition establishment and semantic admission.",
    limitations: mathematics.capabilityGaps,
  };
}

export async function analyseCalls(input: string, context: LaboratoryContext): Promise<StationAnalysis> {
  const sourceId = "calls.pollyaxis";
  const { parsed, mathematics } = await analyseSource(input, context, sourceId);
  const status = statusOf(mathematics);
  const calls = mathematics.static.calls.map(call => ({
    source: call.source,
    span: { ...call.span },
    target: call.target.origin ?? call.target.name ?? call.target.kind,
    status: call.status,
    result: termKey(call.result),
    resultKind: kindKey(call.result.kind),
    substitution: Object.fromEntries(Object.entries(call.substitution).map(([origin, type]) => [origin, termKey(type)])),
    constraints: call.constraints,
    ...(call.witnesses ? { witnesses: call.witnesses } : {}),
  }));
  return {
    status,
    summary: summaries[status],
    mechanism: "prepareProgrammeSources / source kind and immediate-context inference / analyseMathematics",
    diagnostics: mathematics.diagnostics,
    obligations: mathematics.obligations,
    data: { ...details(mathematics, parsed, input), declarations: sourceDeclarations(mathematics, parsed, input), calls, kindEquations: mathematics.static.kindEquations, contracts: mathematics.checks.filter(check => ["contract", "view", "observation", "interpretation"].includes(check.kind)), retainedInterfaces: mathematics.interfaces, recursion: mathematics.recursion, recursiveObservations: mathematics.recursiveObservations },
    sourceDocuments: [{ id: sourceId, text: input }],
    scope: "Complete source parsing, origins, kinds, immediate-context constraints, callable requirements and recursive interpretation admission. A solved generic substitution does not discharge a separate callable or observation obligation. This station performs checking, not entry execution.",
    limitations: mathematics.capabilityGaps,
  };
}
