import {useDraft} from "./draft";
import { useRef, useState } from "react";
import {
  ALIGN_EXAMPLES, coverageInput, formatFiniteInput, repeatedInput, uniqueInput,
  type AlignmentCell, type AlignmentInput, type AlignmentPolicy, type AlignmentPresenceReport, type AlignmentReportRow, type AlignmentSideInput,
} from "@/lib/laboratory/evidence-examples";
import type { StationProps } from "@/lib/laboratory/types";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import { Cite, Eyebrow, Panel, cn } from "./ui";
import { Workbench } from "./workbench";

const POLICIES: { id: AlignmentPolicy; detail: string }[] = [
  { id: "Exact", detail: "Require equal complete domains." },
  { id: "Inner", detail: "The intersection." },
  { id: "Outer", detail: "The union." },
  { id: "Left", detail: "The left domain." },
  { id: "Right", detail: "The right domain." },
];
type Scene = "coverage" | "repeat" | "unique";
type Pairing = "none" | "straight" | "exchanged";
type CorrespondenceReport = { status: string; candidates: { key: string; status: string; reason?: string; pairs: { left: string; right: string }[] }[] };
type MembershipReport = { coordinate: Record<string, string>; status: string; reason?: string };

/** A preview of editable controls only; the native adapter validates and decides. */
function controls(input: string): AlignmentInput | undefined {
  try {
    const model = JSON.parse(input) as AlignmentInput;
    if (model.schema !== "pollyaxis.alignment-case/1" || !Array.isArray(model.axes) || !model.axes.every(axis => typeof axis.name === "string" && Array.isArray(axis.coordinates) && axis.coordinates.every(value => typeof value === "string"))) return;
    if (!model.matching || !["identity-exact", "explicit"].includes(model.matching.kind) || !POLICIES.some(policy => policy.id === model.policy)) return;
    if (![model.left, model.right].every(side => side && typeof side.elementType === "string" && ["absent", "unknown"].includes(side.outside) && Array.isArray(side.slots) && side.slots.every(slot => typeof slot.role === "string" && typeof slot.axis === "string") && Array.isArray(side.cells) && side.cells.every(cell => cell && Array.isArray(cell.at) && cell.at.every(value => typeof value === "string") && ["present", "absent", "unknown"].includes(cell.state)))) return;
    return model;
  } catch { return; }
}

function coordinateLabel(coordinate: Record<string, string>): string {
  const entries = Object.entries(coordinate);
  return entries.length ? entries.map(([role, value]) => role + ": " + value).join(" · ") : "()";
}

function valueLabel(value: unknown): string {
  if (!value || typeof value !== "object") return "unavailable";
  const item = value as Record<string, unknown>;
  if (item.type === "Integer" && typeof item.decimal === "string") return item.decimal;
  if (item.type === "Rational" && typeof item.numerator === "string" && typeof item.denominator === "string") return item.numerator + "/" + item.denominator;
  if (item.type === "Bytes" && typeof item.hex === "string") return "0x" + item.hex;
  if (item.type === "Text" && typeof item.value === "string") return JSON.stringify(item.value);
  if (item.type === "Boolean" && typeof item.value === "boolean") return String(item.value);
  return "Malformed typed payload";
}

export function AlignStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("align", initialInput, formatFiniteInput(coverageInput()));
  const priorThursday = useRef<{ context: string; cell: AlignmentCell } | undefined>(undefined);
  const model = controls(input);
  const repeated = model?.left.slots.length === 2 && model.right.slots.length === 2 && model.left.slots.every(slot => slot.axis === model.left.slots[0].axis) && model.right.slots.every(slot => slot.axis === model.left.slots[0].axis);
  const scene: Scene = repeated ? "repeat" : model?.axes.some(axis => axis.name === "east") ? "unique" : "coverage";
  const analysis = useLaboratory("align", input);
  const correspondence = analysis.result?.data.correspondence as CorrespondenceReport | undefined;
  const rows = (analysis.result?.data.rows ?? []) as AlignmentReportRow[];
  const memberships = (analysis.result?.data.membership ?? []) as MembershipReport[];
  const reportedModel = analysis.result?.data.model as AlignmentInput | undefined;
  const unresolved = model?.right.cells.some(cell => cell.at.length === 1 && cell.at[0] === "Thu" && cell.state === "unknown") ?? false;
  const pairs = model?.matching.pairs;
  const pairing: Pairing = model?.matching.kind !== "explicit" ? "none" : pairs?.[0]?.left === pairs?.[0]?.right ? "straight" : "exchanged";

  function change(next: (copy: AlignmentInput) => void): void {
    if (!model) return;
    const copy = structuredClone(model);
    next(copy);
    setInput(formatFiniteInput(copy));
  }
  function selectScene(next: Scene): void {
    setInput(formatFiniteInput(next === "repeat" ? repeatedInput() : next === "unique" ? uniqueInput() : coverageInput()));
  }
  function setPairing(value: Pairing): void {
    change(copy => {
      if (value === "none") { copy.matching = { kind: "identity-exact", maxCandidates: copy.matching.maxCandidates }; return; }
      const left = copy.left.slots, right = copy.right.slots;
      if (left.length !== 2 || right.length !== 2) return;
      copy.matching = { kind: "explicit", maxCandidates: copy.matching.maxCandidates, pairs: left.map((slot, index) => ({ left: slot.role, right: right[value === "straight" ? index : 1 - index].role, mode: "identity" })) };
    });
  }

  return (
    <div className="grid min-w-0 gap-6">
      <Cite section="§6.7 · §16.13">
        One unambiguous mapping may be used automatically. A second distinct correspondence, even an unresolved one,
        blocks that claim. Absence is a tag, not a zero.
      </Cite>

      <div className="flex flex-wrap gap-2">
        <SceneButton pressed={scene === "coverage"} onClick={() => selectScene("coverage")} label="Unequal coverage" />
        <SceneButton pressed={scene === "repeat"} onClick={() => selectScene("repeat")} label="Axis used twice" />
        <SceneButton pressed={scene === "unique"} onClick={() => selectScene("unique")} label="One identity each" />
      </div>

      {scene === "coverage" && model ? <CoverageControls model={model} unresolved={unresolved}
        setPolicy={policy => change(copy => { copy.policy = policy; })}
        setUnresolved={value => change(copy => {
          const index = copy.right.cells.findIndex(cell => cell.at.length === 1 && cell.at[0] === "Thu");
          if (index < 0) return;
          const context = JSON.stringify([copy.axes, copy.right.slots, copy.right.elementType]);
          if (value) {
            priorThursday.current = { context, cell: structuredClone(copy.right.cells[index]) };
            copy.right.cells[index] = { at: ["Thu"], state: "unknown" };
          } else {
            copy.right.cells[index] = priorThursday.current?.context === context ? structuredClone(priorThursday.current.cell) : { at: ["Thu"], state: "present", value: null };
          }
        })} /> : null}
      {scene === "repeat" ? <Repeated pairing={pairing} setPairing={setPairing} /> : null}
      {scene === "unique" ? <Panel>
        <Eyebrow>One identity each</Eyebrow>
        <p className="mt-3 text-sm leading-relaxed text-muted">
          A single occurrence of east on each side still requires a checked correspondence. Analyse the actual domains and occurrence
          identities to establish whether the correspondence is unique. A second axis with the same extent has a
          different nominal identity. Presentation of the aligned result does not establish an execution order.
        </p>
      </Panel> : null}
      {!model ? <p className="text-sm text-muted">The source editor retains your input. Load a scene or a finite-input example to use its associated controls.</p> : null}

      <Workbench station="align" input={input} onInputChange={setInput} format="json" examples={ALIGN_EXAMPLES} analysis={analysis} />

      {correspondence ? <Panel>
        <Eyebrow>Examined complete correspondences · {correspondence.status}</Eyebrow>
        {correspondence.candidates.length ? <ol className="mt-4 grid gap-3">
          {correspondence.candidates.map((candidate, index) => <li key={candidate.key} className="min-w-0 border border-line p-3">
            <p className="font-mono text-sm">Candidate {index + 1} · {candidate.status}</p>
            <p className="mt-2 break-words font-mono text-xs text-muted">{candidate.pairs.map(pair => pair.left + " ↔ " + pair.right).join("; ") || "Empty occurrence map"}</p>
            {candidate.reason ? <p className="mt-2 break-words text-sm text-muted">{candidate.reason}</p> : null}
          </li>)}
        </ol> : <p className="mt-3 text-sm text-muted">The native checker established no complete candidate.</p>}
      </Panel> : null}

      {analysis.result && (rows.length || memberships.length) ? <Panel>
        <Eyebrow>Aligned view · {reportedModel?.policy}</Eyebrow>
        <div className="mt-4 grid grid-cols-3 gap-2 px-3 text-xs uppercase tracking-widest text-faint"><span>Coordinate</span><span>Left</span><span>Right</span></div>
        <ul className="mt-2 grid gap-2">
          {rows.map(row => <li key={JSON.stringify(row.coordinate)} className="grid min-w-0 grid-cols-3 items-baseline gap-2 border border-line px-3 py-3 font-mono text-sm">
            <span className="break-words text-fg">{coordinateLabel(row.coordinate)}</span><Tag result={row.left} /><Tag result={row.right} />
          </li>)}
        </ul>
        {memberships.some(member => member.status !== "established" && member.status !== "refuted") ? <ul className="mt-3 grid gap-2">
          {memberships.filter(member => member.status !== "established" && member.status !== "refuted").map(member => <li key={JSON.stringify(member.coordinate)} className="break-words border-l border-gilt pl-3 text-sm text-muted">
            {coordinateLabel(member.coordinate)} · {member.status}: {member.reason}
          </li>)}
        </ul> : null}
        <p className="mt-3 text-sm text-muted">
          Present carries the actual typed source value. Absent() requires established non-membership.
          Unresolved membership and unavailable payload observations remain visible; no value is filled.
        </p>
      </Panel> : null}
    </div>
  );
}

function CoverageControls({ model, unresolved, setPolicy, setUnresolved }: {
  model: AlignmentInput; unresolved: boolean; setPolicy: (policy: AlignmentPolicy) => void; setUnresolved: (value: boolean) => void;
}) {
  const canToggle = model.right.slots.length === 1 && model.right.elementType === "Integer" && model.right.cells.some(cell => cell.at.length === 1 && cell.at[0] === "Thu");
  return <Panel>
    <Eyebrow>Source domains and coverage</Eyebrow>
    <div className="mt-4 grid gap-4 md:grid-cols-2"><Source title="left" side={model.left} /><Source title="right" side={model.right} /></div>
    <div className="mt-4 flex flex-wrap gap-2">
      {POLICIES.map(item => <button key={item.id} type="button" aria-pressed={model.policy === item.id} onClick={() => setPolicy(item.id)}
        className={cn("min-h-11 border px-3 text-left text-sm", model.policy === item.id ? "border-gilt bg-gilt text-gilt-ink" : "border-line hover:border-gilt")}>
        <span className="block">{item.id}</span><span className={cn("block text-xs", model.policy === item.id ? "text-gilt-ink" : "text-faint")}>{item.detail}</span>
      </button>)}
    </div>
    <button type="button" aria-pressed={unresolved} disabled={!canToggle} onClick={() => setUnresolved(!unresolved)}
      className={cn("mt-3 min-h-11 border px-3 text-sm disabled:opacity-40", unresolved ? "border-gilt text-gilt" : "border-line text-muted")}>
      Leave Thu unresolved on the right
    </button>
    <p className="mt-3 text-sm text-muted">These controls edit the mathematical input below. Analyse it to check the selected policy. A known coverage mismatch is still a counterexample to Exact when another membership is unknown.</p>
  </Panel>;
}

function Repeated({ pairing, setPairing }: { pairing: Pairing; setPairing: (value: Pairing) => void }) {
  return <Panel>
    <Eyebrow>One axis occurs twice on each side</Eyebrow>
    <p className="mt-3 text-sm leading-relaxed text-muted">
      A straight pairing and an exchanged pairing are distinct candidate correspondences. Sharing the axis
      does not choose between them. Equal values do not make two occurrence mappings the same mapping.
      The result below shows which candidates the native checker actually establishes.
    </p>
    <div className="mt-4 grid gap-3 md:grid-cols-2">
      <Wire title="Straight" left={["occurrence 1", "occurrence 2"]} right={["occurrence 1", "occurrence 2"]} />
      <Wire title="Exchanged" left={["occurrence 1", "occurrence 2"]} right={["occurrence 2", "occurrence 1"]} />
    </div>
    <div className="mt-4 flex flex-wrap gap-2">
      <Pick pressed={pairing === "straight"} onClick={() => setPairing("straight")} label="Explicit straight map" />
      <Pick pressed={pairing === "exchanged"} onClick={() => setPairing("exchanged")} label="Explicit exchanged map" />
      <Pick pressed={pairing === "none"} onClick={() => setPairing("none")} label="Leave it implicit" />
    </div>
  </Panel>;
}

function Source({ title, side }: { title: string; side: AlignmentSideInput }) {
  return <article className="min-w-0 border border-line bg-bg p-3">
    <h3 className="font-mono text-xs uppercase tracking-widest text-muted">{title} input · {side.elementType}</h3>
    <ul className="mt-2 grid gap-1 font-mono text-sm">
      {side.cells.map((cell, index) => <li key={index} className="flex min-w-0 justify-between gap-3">
        <span className="break-words">{cell.at.join(" · ") || "()"}</span>
        <span className="break-all text-gilt">{cell.state === "present" ? cell.value === null ? "payload unavailable" : valueLabel(cell.value) : cell.state}</span>
      </li>)}
    </ul>
    <p className="mt-2 text-xs text-muted">Unlisted coordinates within the declared carrier: {side.outside}.</p>
  </article>;
}

function Tag({ result }: { result: AlignmentPresenceReport }) {
  if (result.tag === "Absent") return <span className="break-words text-muted">Absent()</span>;
  if (result.tag === "Present") return <span className="break-all text-fg">Present({valueLabel(result.value)})</span>;
  return <span className="break-words text-gilt" title={result.reason}>{result.status}{result.reason ? <span className="mt-1 block font-sans text-xs text-muted">{result.reason}</span> : null}</span>;
}

function Wire({ title, left, right }: { title: string; left: string[]; right: string[] }) {
  return <article className="border border-line p-3">
    <h3 className="font-display text-xl">{title}</h3>
    <ul className="mt-2 grid gap-1 font-mono text-xs text-muted">
      {left.map((item, index) => <li key={item}>{item} <span className="text-gilt">↔</span> {right[index]}</li>)}
    </ul>
  </article>;
}

function SceneButton({ pressed, onClick, label }: { pressed: boolean; onClick: () => void; label: string }) {
  return <button type="button" aria-pressed={pressed} onClick={onClick}
    className={cn("min-h-11 border px-3 text-sm", pressed ? "border-gilt bg-gilt text-gilt-ink" : "border-line hover:border-gilt")}>{label}</button>;
}

function Pick({ pressed, onClick, label }: { pressed: boolean; onClick: () => void; label: string }) {
  return <button type="button" aria-pressed={pressed} onClick={onClick}
    className={cn("min-h-11 border px-3 text-sm", pressed ? "border-gilt text-gilt" : "border-line hover:border-gilt")}>{label}</button>;
}
