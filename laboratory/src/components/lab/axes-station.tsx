import {useDraft} from "./draft";
import { useState } from "react";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import {
  DEFAULT_AXES,
  RELATIONAL_EXAMPLES,
  relationalInput,
  type AxesInput,
} from "@/lib/laboratory/relational-examples";
import type { StationProps } from "@/lib/laboratory/types";
import { Button, Cite, Eyebrow, Panel } from "./ui";
import { Workbench } from "./workbench";

type AxisObservation = {
  reference: { origin: string; revision: string; scope: string };
  coordinates: string[] | null;
  provenance: string;
};
type AxesData = {
  left: AxisObservation;
  right: AxisObservation;
  nominal: { sameOrigin: boolean; status: string };
  correspondence: {
    kind: string;
    status: string;
    reason?: string;
    pairs: { left: string; right: string }[];
  };
};
function readInput(input: string): AxesInput | undefined {
  try {
    const value = JSON.parse(input) as AxesInput;
    return typeof value.source === "string" &&
      (value.left === null || Array.isArray(value.left)) &&
      (value.right === null || Array.isArray(value.right))
      ? value
      : undefined;
  } catch {
    return undefined;
  }
}
export function AxesStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("axes", initialInput, relationalInput(DEFAULT_AXES),
  );
  const analysis = useLaboratory("axes", input),
    supplied = readInput(input),
    data = analysis.result?.data as Partial<AxesData> | undefined;
  const paired = supplied?.correspondence === "positional",
    extent = supplied?.left?.length;
  function setExtent(next: number) {
    if (!supplied) return;
    const coordinates = Array.from({ length: next }, (_, index) =>
      String(index),
    );
    setInput(
      relationalInput({ ...supplied, left: coordinates, right: coordinates }),
    );
  }
  return (
    <div className="grid gap-6">
      <Cite section="§6.1 · §6.7.1 · J.5">
        The checker resolves each axis declaration to its nominal source origin.
        Equal coordinate domains preserve independent origins; an alias retains
        the original one. A positional contract is a separate correspondence.
      </Cite>
      <Panel>
        <div className="flex flex-wrap items-end justify-between gap-4">
          <div>
            <Eyebrow>Source declarations and coordinate input</Eyebrow>
            <h2 className="mt-1 font-display text-2xl">east and west</h2>
          </div>
          <label className="grid min-w-48 gap-2 text-sm text-muted">
            <span className="font-mono text-xs tracking-widest uppercase">
              Shared domain extent {extent ?? "unavailable"}
            </span>
            <input
              aria-label="Shared domain extent"
              type="range"
              min={0}
              max={12}
              value={extent ?? 0}
              disabled={!supplied}
              onChange={(event) => setExtent(Number(event.target.value))}
              className="accent-gilt"
            />
          </label>
        </div>
        <div className="mt-6 grid gap-4 md:grid-cols-2">
          <AxisCard name="Left source axis" observation={data?.left} />
          <AxisCard name="Right source axis" observation={data?.right} />
        </div>
        {data?.correspondence?.pairs.length ? (
          <ol
            className="mt-4 grid gap-1 font-mono text-xs text-muted"
            aria-label="Observed coordinate correspondence"
          >
            {data.correspondence.pairs.map((pair, index) => (
              <li key={index}>
                {pair.left} ↔ {pair.right}
                <span className="text-faint">
                  {" "}
                  · {data.correspondence?.kind} contract
                </span>
              </li>
            ))}
          </ol>
        ) : null}
      </Panel>
      <div className="grid gap-3 md:grid-cols-3">
        <Judgement
          name="Nominal identity"
          value={
            data?.nominal
              ? data.nominal.sameOrigin
                ? "Same source origin"
                : "Distinct source origins"
              : "Not yet observed"
          }
          detail="Reported from the actual resolved axis references."
        />
        <Judgement
          name="Coordinate domains"
          value={
            data?.left && data.right
              ? String(data.left.coordinates?.length ?? "unknown") +
                " left · " +
                String(data.right.coordinates?.length ?? "unknown") +
                " right"
              : "Awaiting analysis"
          }
          detail="An equal extent alone supplies no nominal identity or correspondence."
        />
        <Judgement
          name="Correspondence"
          value={data?.correspondence?.status ?? "Awaiting analysis"}
          detail={
            data?.correspondence?.reason ??
            "Run the selected contract against the actual source and domain inputs."
          }
        />
      </div>
      <div className="flex flex-wrap gap-2">
        <Button
          kind={paired ? "quiet" : "gilt"}
          pressed={paired}
          disabled={!supplied}
          onClick={() =>
            supplied &&
            setInput(
              relationalInput({
                ...supplied,
                correspondence: paired ? "identity" : "positional",
              }),
            )
          }
        >
          {paired
            ? "Return to identity correspondence"
            : "Supply a positional pairing"}
        </Button>
      </div>
      {supplied ? (
        <Panel>
          <label className="grid gap-3">
            <Eyebrow>Editable Pollyaxis axis source</Eyebrow>
            <textarea
              aria-label="Axis declaration source"
              value={supplied.source}
              onChange={(event) =>
                setInput(
                  relationalInput({ ...supplied, source: event.target.value }),
                )
              }
              rows={12}
              spellCheck={false}
              className="w-full resize-y rounded border border-line bg-bg p-3 font-mono text-sm text-fg focus:border-gilt focus:outline-none"
            />
          </label>
        </Panel>
      ) : null}
      <Workbench
        station="axes"
        input={input}
        onInputChange={setInput}
        format="json"
        examples={RELATIONAL_EXAMPLES.filter(
          (example) => example.station === "axes",
        )}
        analysis={analysis}
      />
    </div>
  );
}
function AxisCard({
  name,
  observation,
}: {
  name: string;
  observation?: AxisObservation;
}) {
  return (
    <article className="border border-line bg-bg p-4">
      <h3 className="font-display text-2xl">{name}</h3>
      <code className="mt-2 block break-all font-mono text-xs text-gilt">
        {observation?.reference.origin ?? "No current engine result"}
      </code>
      {observation ? (
        <>
          <p className="mt-2 break-all font-mono text-xs text-faint">
            {observation.reference.scope} · revision{" "}
            {observation.reference.revision}
          </p>
          <div
            className="mt-4 flex min-h-12 flex-wrap items-center gap-1"
            aria-label={name + " coordinates"}
          >
            {observation.coordinates?.map((coordinate, index) => (
              <span
                key={index}
                className="border border-gilt bg-gilt-dim px-2 py-1 font-mono text-xs"
              >
                {coordinate}
              </span>
            )) ?? (
              <span className="text-sm text-muted">
                Symbolic domain; membership evidence unavailable
              </span>
            )}
          </div>
          <p className="mt-3 font-mono text-xs text-faint">
            {observation.provenance}
          </p>
        </>
      ) : (
        <p className="mt-4 text-sm text-muted">
          Analyse the source to observe its origin and coordinate domain.
        </p>
      )}
    </article>
  );
}
function Judgement({
  name,
  value,
  detail,
}: {
  name: string;
  value: string;
  detail: string;
}) {
  return (
    <article className="border border-line bg-surface p-4">
      <Eyebrow>{name}</Eyebrow>
      <p className="mt-2 font-display text-xl text-gilt">{value}</p>
      <p className="mt-2 text-sm leading-relaxed text-muted">{detail}</p>
    </article>
  );
}
