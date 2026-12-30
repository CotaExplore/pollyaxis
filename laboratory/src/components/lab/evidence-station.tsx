import {useDraft} from "./draft";
import { useState } from "react";
import { EVIDENCE_EXAMPLES } from "@/lib/laboratory/evidence-examples";
import type { StationProps } from "@/lib/laboratory/types";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import { Cite, Eyebrow, Panel, cn } from "./ui";
import { Workbench } from "./workbench";

const CHECKS = [
  { id: "evidence-holds", label: "check 2 + 2 = 4" },
  { id: "evidence-counter", label: "check 2 + 2 = 5" },
  { id: "evidence-sample", label: "check forall x in D: P(x)" },
  { id: "evidence-stopped", label: "check uniqueness of a correspondence" },
];

type CheckReport = { kind: string; status: string; mechanism: string; source: string; span: { line: number; column: number }; reason?: string };
type InstanceReport = { member: string; decision: { status: string; reason?: string } };

export function EvidenceStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("evidence", initialInput, EVIDENCE_EXAMPLES.find(example => example.id === "evidence-sample")!.input);
  const analysis = useLaboratory("evidence", input);
  const active = EVIDENCE_EXAMPLES.find(example => example.input === input)?.id;
  const data = analysis.result?.data;
  const checks = (data?.checks ?? []) as CheckReport[];
  const instances = (data?.instances ?? []) as InstanceReport[];

  return (
    <div className="grid gap-6">
      <Cite section="§9.2 · §9.4 · §10.1">
        Constraint evidence has three outcomes. Failure to finish a proof does not entail falsity, and an unresolved check is not the false branch of anything.
      </Cite>

      <div className="grid gap-3 md:grid-cols-3">
        <Legend title="Established true" body="Admissible evidence for the proposition, in its scope." />
        <Legend title="Established false" body="Admissible evidence for the negation. A diagnostic, not a silent false." />
        <Legend title="Unresolved" body="Neither outcome. The obligation remains. It is not treated as false." />
      </div>

      <Panel>
        <Eyebrow>Run one check</Eyebrow>
        <div className="mt-4 grid gap-2">
          {CHECKS.map((item) => (
            <button
              key={item.id}
              type="button"
              aria-pressed={active === item.id}
              onClick={() => setInput(EVIDENCE_EXAMPLES.find(example => example.id === item.id)!.input)}
              className={cn(
                "min-h-11 border px-3 text-left font-mono text-sm",
                active === item.id ? "border-gilt text-gilt" : "border-line text-fg hover:border-muted",
              )}
            >
              {item.label}
            </button>
          ))}
        </div>
        <button type="button" onClick={() => void analysis.run()} disabled={analysis.running}
          className="mt-4 min-h-11 border border-gilt bg-gilt px-4 text-sm font-medium text-gilt-ink disabled:opacity-50">
          {analysis.running ? "Searching…" : "Search for evidence"}
        </button>
        {active === "evidence-sample" ? (
          <p className="mt-3 text-sm text-muted">
            This finite input supplies twelve instance propositions and leaves completeness false. Analyse it,
            then change an instance or the explicit coverage premise to inspect what the native checker establishes.
          </p>
        ) : null}
        {active === "evidence-stopped" ? (
          <p className="mt-3 text-sm text-muted">
            This repeated-axis input allows one candidate examination. Increase the actual candidate budget to
            inspect whether another correspondence exists. Reaching a limit does not establish falsity or uniqueness.
          </p>
        ) : null}
      </Panel>

      <Workbench station="evidence" input={input} onInputChange={setInput} format={input.trimStart().startsWith("{") ? "json" : "source"} examples={EVIDENCE_EXAMPLES} analysis={analysis} />

      {checks.length ? <Panel>
        <Eyebrow>Returned source checks</Eyebrow>
        <ol className="mt-4 grid gap-3">
          {checks.map((check, index) => <li className="min-w-0 border border-line p-3" key={`${check.source}-${index}`}>
            <p className="break-words font-mono text-sm">{check.kind} · {check.status} · line {check.span.line}</p>
            <p className="mt-1 break-words text-sm text-muted">{check.reason ?? check.mechanism}</p>
          </li>)}
        </ol>
      </Panel> : null}

      {instances.length ? <Panel>
        <Eyebrow>Checked finite instances</Eyebrow>
        <ul className="mt-4 grid gap-2 sm:grid-cols-2 lg:grid-cols-3">
          {instances.map(instance => <li key={instance.member} className="min-w-0 border border-line p-3">
            <p className="break-words font-mono text-sm">{instance.member}: {instance.decision.status}</p>
            {instance.decision.reason ? <p className="mt-1 break-words text-xs text-muted">{instance.decision.reason}</p> : null}
          </li>)}
        </ul>
        <p className="mt-3 text-sm leading-relaxed text-muted">Each status comes from the submitted instance proposition. A universal conclusion additionally requires the exact domain identity and complete coverage.</p>
      </Panel> : null}
    </div>
  );
}

function Legend({ title, body }: { title: string; body: string }) {
  return (
    <article className="border border-line bg-surface p-4">
      <h3 className="font-display text-xl">{title}</h3>
      <p className="mt-2 text-sm leading-relaxed text-muted">{body}</p>
    </article>
  );
}
