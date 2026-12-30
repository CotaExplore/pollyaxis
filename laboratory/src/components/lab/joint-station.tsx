import {useDraft} from "./draft";
import { useState } from "react";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import {
  DEFAULT_JOINT,
  RELATIONAL_EXAMPLES,
  relationalInput,
  type JointInput,
} from "@/lib/laboratory/relational-examples";
import type { StationProps } from "@/lib/laboratory/types";
import { Cite, Eyebrow, Panel, Verdict, cn } from "./ui";
import { Workbench } from "./workbench";

type Row = { x: boolean; y: boolean; z: boolean };
type JointData = {
  complete: Row[];
  candidates: Row[];
  joined: Row[];
  extra: Row[];
  projections: { fields: string[]; rows: Record<string, boolean>[] }[];
  projectionComparison: { status: string };
  factorisation: {
    status: string;
    reason?: string;
    conclusion?: {
      counts: {
        jointRepresentations: number;
        leftRepresentations: number;
        rightRepresentations: number;
        compatiblePairs: number;
      };
      jointNonempty: boolean;
      jointToComponents: string;
      componentsToJoint: string;
    };
  };
};
const bits = (row: Row) =>
  [row.x, row.y, row.z].map((value) => (value ? "1" : "0")).join("");
function readInput(input: string): JointInput | undefined {
  try {
    const value = JSON.parse(input) as JointInput;
    return typeof value.source === "string" ? value : undefined;
  } catch {
    return undefined;
  }
}
export function JointStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("joint", initialInput, relationalInput(DEFAULT_JOINT),
    ),
    [mode, setMode] = useState<"complete" | "pairwise">("complete"),
    [selected, setSelected] = useState("001");
  const analysis = useLaboratory("joint", input),
    supplied = readInput(input),
    data = analysis.result?.data as Partial<JointData> | undefined;
  const current = data?.candidates?.find((row) => bits(row) === selected),
    permitted =
      !!current && !!data?.complete?.some((row) => bits(row) === selected),
    reconstructed =
      !!current && !!data?.joined?.some((row) => bits(row) === selected);
  return (
    <div className="grid gap-6">
      <Cite section="§2.1 · I.2 · I.4 · I.7">
        The native solver evaluates the edited joint relation, computes its
        three pairwise projections, and evaluates their reconstruction.
        Factorisation is checked separately against the independently declared
        component relations.
      </Cite>
      <div className="flex flex-wrap gap-2">
        <ModeButton
          pressed={mode === "complete"}
          onClick={() => setMode("complete")}
          label="Complete condition"
        />
        <ModeButton
          pressed={mode === "pairwise"}
          onClick={() => setMode("pairwise")}
          label="Pairwise projections only"
        />
      </div>
      <Panel>
        <div className="mb-4 flex items-end justify-between gap-3">
          <div>
            <Eyebrow>
              {mode === "complete"
                ? "Observed complete joint relation"
                : "Observed projection reconstruction"}
            </Eyebrow>
            <h2 className="mt-1 font-display text-2xl">
              {data?.candidates
                ? data.candidates.length + " finite candidate triples"
                : "Awaiting a complete finite analysis"}
            </h2>
          </div>
          <p className="font-mono text-xs text-muted">xyz</p>
        </div>
        {data?.candidates ? (
          <div className="grid grid-cols-2 gap-2 sm:grid-cols-4">
            {data.candidates.map((row) => {
              const key = bits(row),
                complete = data.complete?.some((value) => bits(value) === key),
                joined = data.joined?.some((value) => bits(value) === key),
                shown = mode === "complete" ? complete : joined;
              return (
                <button
                  key={key}
                  type="button"
                  aria-pressed={selected === key}
                  onClick={() => setSelected(key)}
                  className={cn(
                    "min-h-16 border px-3 py-3 text-left font-mono transition-colors focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-gilt",
                    selected === key && "outline outline-1 outline-gilt",
                    shown && complete && "border-gilt bg-gilt-dim text-fg",
                    shown && !complete && "border-dashed border-muted text-fg",
                    !shown && "border-line text-faint",
                  )}
                >
                  <span className="block text-lg tabular-nums">{key}</span>
                  <span className="mt-1 block text-xs tracking-widest uppercase">
                    {shown
                      ? complete
                        ? "admitted"
                        : "extra in join"
                      : "excluded"}
                  </span>
                </button>
              );
            })}
          </div>
        ) : (
          <p className="text-sm text-muted">
            {data?.complete
              ? data.complete.length +
                " justified observations are available; complete projection reconstruction is not established."
              : "Run the actual relation source and explicit finite domain to obtain candidate and outcome rows."}
          </p>
        )}
      </Panel>
      {current ? (
        <Verdict
          tone={permitted ? "commit" : "reject"}
          kicker={
            mode === "complete"
              ? "Complete source relation"
              : "Computed projection join"
          }
          title={
            selected +
            (permitted
              ? " is permitted by the joint relation"
              : " is excluded by the joint relation")
          }
        >
          {mode === "pairwise"
            ? reconstructed
              ? permitted
                ? "The actual projection join retains this permitted outcome."
                : "This tuple satisfies each computed pairwise projection, but is absent from the complete joint outcomes. The source-derived reconstruction is strictly weaker here."
              : "The computed projection join also excludes this tuple."
            : permitted
              ? "The native complete query returned this exact tuple."
              : "The exhaustive native query did not admit this tuple within the declared finite domain."}
        </Verdict>
      ) : null}
      {data?.projections ? (
        <Panel>
          <Eyebrow>Computed pairwise projections</Eyebrow>
          <div className="mt-4 grid gap-3 md:grid-cols-3">
            {data.projections.map((projection) => (
              <div
                key={projection.fields.join("")}
                className="border border-line bg-bg p-3"
              >
                <p className="font-mono text-sm text-gilt">
                  {projection.fields.join(", ")}
                </p>
                <p className="mt-2 break-words font-mono text-sm text-muted">
                  {projection.rows
                    .map(
                      (row) =>
                        "(" +
                        projection.fields
                          .map((field) => (row[field] ? "1" : "0"))
                          .join(", ") +
                        ")",
                    )
                    .join(" · ") || "Empty projection"}
                </p>
              </div>
            ))}
          </div>
          <p className="mt-3 text-sm text-muted">
            Complete outcomes {data.complete?.length}; reconstructed outcomes{" "}
            {data.joined?.length}; extra tuples {data.extra?.length}. Equality
            of these representations: {data.projectionComparison?.status}.
          </p>
        </Panel>
      ) : null}
      {data?.factorisation ? (
        <Panel>
          <Eyebrow>
            Independent component factorisation · {data.factorisation.status}
          </Eyebrow>
          <p className="mt-3 text-sm text-muted">
            {data.factorisation.reason ??
              "The exact supplied finite component and joint relations reconstruct each other in both directions."}
          </p>
          {data.factorisation.conclusion ? (
            <p className="mt-3 font-mono text-xs text-muted">
              Joint → components:{" "}
              {data.factorisation.conclusion.jointToComponents} · components →
              joint: {data.factorisation.conclusion.componentsToJoint} ·
              compatible pairs:{" "}
              {data.factorisation.conclusion.counts.compatiblePairs} · joint
              nonempty: {String(data.factorisation.conclusion.jointNonempty)}
            </p>
          ) : null}
          <p className="mt-3 text-xs text-faint">
            These are finite, explicitly scoped observations. Strong or
            universal independence is not claimed.
          </p>
        </Panel>
      ) : null}
      {supplied ? (
        <Panel>
          <label className="grid gap-3">
            <Eyebrow>Editable Pollyaxis relation source</Eyebrow>
            <textarea
              aria-label="Joint relation source"
              value={supplied.source}
              onChange={(event) =>
                setInput(
                  relationalInput({ ...supplied, source: event.target.value }),
                )
              }
              rows={16}
              spellCheck={false}
              className="w-full resize-y rounded border border-line bg-bg p-3 font-mono text-sm text-fg focus:border-gilt focus:outline-none"
            />
          </label>
        </Panel>
      ) : null}
      <Workbench
        station="joint"
        input={input}
        onInputChange={setInput}
        format="json"
        examples={RELATIONAL_EXAMPLES.filter(
          (example) => example.station === "joint",
        )}
        analysis={analysis}
      />
    </div>
  );
}
function ModeButton({
  pressed,
  onClick,
  label,
}: {
  pressed: boolean;
  onClick: () => void;
  label: string;
}) {
  return (
    <button
      type="button"
      aria-pressed={pressed}
      onClick={onClick}
      className={cn(
        "min-h-11 border px-3 text-sm",
        pressed
          ? "border-gilt bg-gilt text-gilt-ink"
          : "border-line text-fg hover:border-gilt",
      )}
    >
      {label}
    </button>
  );
}
