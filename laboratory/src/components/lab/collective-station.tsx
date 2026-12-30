import {useDraft} from "./draft";
import { useEffect, useRef, useState } from "react";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import {
  DEFAULT_COLLECTIVE,
  RELATIONAL_EXAMPLES,
  relationalInput,
  type CollectiveInput,
} from "@/lib/laboratory/relational-examples";
import type { StationProps } from "@/lib/laboratory/types";
import { Button, Cite, Eyebrow, Panel, Verdict } from "./ui";
import { Workbench } from "./workbench";

type Pair = { x: string; y: string };
type ObservedTransition = {
  before: Pair;
  after: Pair;
  afterReference: { revision: string };
  beforeDigest: string;
  afterDigest: string;
};
type CollectiveData = {
  before: { pair: Pair };
  after: { pair: Pair; reference: { revision: string }; digest: string };
  commit: { status: string; reason?: string; unchanged: boolean };
  assessment: { status: string };
  isolated: { pair: Pair; status: string }[];
  transitions: ObservedTransition[];
  authority: { profile: string; sourceDigest: string; premise: string };
  intervening?: { pair: Pair };
};
type HistoryRow = ObservedTransition & { request: string; inputDigest: string };
function readInput(input: string): CollectiveInput | undefined {
  try {
    const value = JSON.parse(input) as CollectiveInput;
    return value?.established &&
      value.proposal &&
      [
        value.established.x,
        value.established.y,
        value.proposal.x,
        value.proposal.y,
      ].every(
        (item) => typeof item === "string" && /^(0|-?[1-9][0-9]*)$/.test(item),
      )
      ? value
      : undefined;
  } catch {
    return undefined;
  }
}
export function CollectiveStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("collective", initialInput, relationalInput(DEFAULT_COLLECTIVE),
  );
  const [history, setHistory] = useState<HistoryRow[]>([]),
    recorded = useRef(new Set<string>());
  const analysis = useLaboratory("collective", input),
    supplied = readInput(input),
    data = analysis.result?.data as Partial<CollectiveData> | undefined;
  useEffect(() => {
    const observed = analysis.result;
    if (!observed || recorded.current.has(observed.id)) return;
    recorded.current.add(observed.id);
    const transitions =
      (observed.data as Partial<CollectiveData>).transitions ?? [];
    if (transitions.length)
      setHistory((previous) => [
        ...previous,
        ...transitions.map((transition) => ({
          ...transition,
          request: observed.id,
          inputDigest: observed.inputDigest,
        })),
      ]);
  }, [analysis.result]);
  function proposal(pair: Pair) {
    if (supplied) setInput(relationalInput({ ...supplied, proposal: pair }));
  }
  const current = data?.after?.pair ?? supplied?.established;
  return (
    <div className="grid gap-6">
      <Cite section="§15.4 · §15.5 · I.6">
        A complete pair change is prepared, assessed under the displayed host
        law, and committed by the native engine. The isolated coordinate
        proposals are assessed separately. Rejected proposals publish no partial
        pair.
      </Cite>
      <div className="grid gap-4 lg:grid-cols-2">
        <Panel>
          <Eyebrow>
            {data?.after
              ? "Observed configuration · revision " +
                data.after.reference.revision
              : "Starting configuration input"}{" "}
            · observed epochs {history.length}
          </Eyebrow>
          {current ? (
            <PairReadout pair={current} live={!!data?.after} />
          ) : (
            <p className="mt-3 text-muted">Enter an exact Integer pair.</p>
          )}
          <p className="mt-3 text-sm text-muted">
            {data?.after
              ? "This pair is the native machine’s published result for the displayed request."
              : "The input pair awaits native assessment; a different proposed pair has not yet become a configuration."}
          </p>
          {data?.after && supplied ? (
            <div className="mt-3">
              <Button
                onClick={() =>
                  setInput(
                    relationalInput({
                      ...supplied,
                      established: data.after!.pair,
                    }),
                  )
                }
              >
                Use observed pair as next starting input
              </Button>
            </div>
          ) : null}
        </Panel>
        <Panel>
          <Eyebrow>Proposed complete pair</Eyebrow>
          <div className="mt-4 grid grid-cols-2 gap-3">
            <Stepper
              label="x"
              value={supplied?.proposal.x}
              onChange={(x) =>
                supplied && proposal({ ...supplied.proposal, x })
              }
            />
            <Stepper
              label="y"
              value={supplied?.proposal.y}
              onChange={(y) =>
                supplied && proposal({ ...supplied.proposal, y })
              }
            />
          </div>
          <p className="mt-3 font-mono text-sm text-muted">
            Fixed admitted condition: x + y = 10
          </p>
          <div className="mt-4 flex flex-wrap gap-2">
            <Button
              disabled={!supplied}
              onClick={() =>
                supplied && proposal({ x: "7", y: supplied.established.y })
              }
            >
              Only x → 7
            </Button>
            <Button
              disabled={!supplied}
              onClick={() =>
                supplied && proposal({ x: supplied.established.x, y: "3" })
              }
            >
              Only y → 3
            </Button>
            <Button
              disabled={!supplied}
              onClick={() => proposal({ x: "7", y: "3" })}
            >
              Both → (7, 3)
            </Button>
            <Button
              kind="gilt"
              disabled={analysis.running}
              onClick={() => void analysis.run()}
            >
              Assess the complete change
            </Button>
          </div>
        </Panel>
      </div>
      {data?.commit ? (
        <Verdict
          tone={
            data.commit.status === "established"
              ? data.commit.unchanged
                ? "hold"
                : "commit"
              : data.commit.status === "unresolved"
                ? "open"
                : "reject"
          }
          kicker={"Native commit · " + data.commit.status}
          title={
            data.commit.status === "established"
              ? data.commit.unchanged
                ? "Already the observed pair"
                : "One atomic transition"
              : "Proposed pair not published"
          }
        >
          {data.commit.reason ??
            (data.commit.unchanged
              ? "The assessed pair equals the starting configuration; no new transition was requested."
              : "The exact assessed result was committed. Its constituent writes did not become separate epochs.")}
          {data.intervening ? (
            <p className="mt-2">
              The stale control first committed the independent pair (
              {data.intervening.pair.x}, {data.intervening.pair.y}); replay of
              the older assessment then failed.
            </p>
          ) : null}
        </Verdict>
      ) : null}
      {data?.isolated && data.assessment ? (
        <Panel>
          <Eyebrow>
            Separate assessments of the isolated and complete proposals
          </Eyebrow>
          <ol className="mt-4 grid gap-3 md:grid-cols-3">
            {data.isolated.map((attempt, index) => (
              <Step
                key={index}
                title={index === 0 ? "Change x alone" : "Change y alone"}
                body={
                  "(" +
                  attempt.pair.x +
                  ", " +
                  attempt.pair.y +
                  ") · " +
                  attempt.status
                }
              />
            ))}
            <Step
              title="Complete relation"
              body={
                "(" +
                supplied?.proposal.x +
                ", " +
                supplied?.proposal.y +
                ") · " +
                data.assessment.status
              }
              gilt={data.assessment.status === "established"}
            />
          </ol>
        </Panel>
      ) : null}
      {data?.authority ? (
        <Panel>
          <Eyebrow>Independent host fixture authority</Eyebrow>
          <p className="mt-3 break-all font-mono text-sm text-gilt">
            {data.authority.profile}
          </p>
          <p className="mt-2 text-sm text-muted">{data.authority.premise}</p>
          <p className="mt-2 break-all font-mono text-xs text-faint">
            Checker digest {data.authority.sourceDigest}
          </p>
        </Panel>
      ) : null}
      <Panel>
        <Eyebrow>Previously observed committed history</Eyebrow>
        <p className="mt-2 text-xs text-muted">
          Each request has an isolated native machine. These retained
          observations identify their original input and do not authorise a
          later request.
        </p>
        {history.length ? (
          <ul className="mt-3 grid gap-3">
            {history.map((row, index) => (
              <li
                key={row.request + ":" + row.afterDigest}
                className="font-mono text-sm text-muted"
              >
                <span>
                  Observed epoch {index + 1}: ({row.before.x}, {row.before.y}) →
                  ({row.after.x}, {row.after.y})
                </span>
                <span className="mt-1 block break-all text-xs text-faint">
                  Input {row.inputDigest} · result {row.afterDigest}
                </span>
              </li>
            ))}
          </ul>
        ) : (
          <p className="mt-3 text-sm text-muted">
            No committed transition has been observed.
          </p>
        )}
      </Panel>
      <Workbench
        station="collective"
        input={input}
        onInputChange={setInput}
        format="json"
        examples={RELATIONAL_EXAMPLES.filter(
          (example) => example.station === "collective",
        )}
        analysis={analysis}
      />
    </div>
  );
}
function PairReadout({ pair, live }: { pair: Pair; live?: boolean }) {
  return (
    <p className="mt-3 break-words font-display text-5xl tabular-nums tracking-tight">
      <span className={live ? "text-gilt" : undefined}>{pair.x}</span>
      <span className="px-3 text-faint">,</span>
      <span className={live ? "text-gilt" : undefined}>{pair.y}</span>
    </p>
  );
}
function Stepper({
  label,
  value,
  onChange,
}: {
  label: string;
  value?: string;
  onChange: (next: string) => void;
}) {
  return (
    <div className="border border-line bg-bg p-3">
      <p className="font-mono text-xs tracking-widest text-muted uppercase">
        {label}
      </p>
      <div className="mt-2 flex items-center justify-between gap-2">
        <button
          type="button"
          aria-label={"Decrease " + label}
          disabled={value === undefined}
          onClick={() =>
            value !== undefined && onChange(String(BigInt(value) - 1n))
          }
          className="flex size-11 shrink-0 items-center justify-center border border-line text-lg hover:border-gilt disabled:opacity-40"
        >
          −
        </button>
        <span className="break-all font-display text-3xl tabular-nums">
          {value ?? "?"}
        </span>
        <button
          type="button"
          aria-label={"Increase " + label}
          disabled={value === undefined}
          onClick={() =>
            value !== undefined && onChange(String(BigInt(value) + 1n))
          }
          className="flex size-11 shrink-0 items-center justify-center border border-line text-lg hover:border-gilt disabled:opacity-40"
        >
          +
        </button>
      </div>
    </div>
  );
}
function Step({
  title,
  body,
  gilt,
}: {
  title: string;
  body: string;
  gilt?: boolean;
}) {
  return (
    <li
      className={
        gilt ? "border border-gilt bg-gilt-dim p-3" : "border border-line p-3"
      }
    >
      <p className="font-mono text-xs tracking-widest text-gilt uppercase">
        {title}
      </p>
      <p className="mt-2 text-sm leading-relaxed text-muted">{body}</p>
    </li>
  );
}
