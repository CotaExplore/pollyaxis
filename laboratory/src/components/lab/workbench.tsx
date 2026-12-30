import {DraftFiles,allowExample} from "./draft";
import { useRef } from "react";
import type { Diagnostic } from "@/lib/pollyaxis/diagnostics";
import type { AnalysisStation, AnalysisStatus, StationExample } from "@/lib/laboratory/types";
import type { LaboratoryAnalysis } from "@/lib/laboratory/use-laboratory";
import { sourceTextOffset } from "@/lib/laboratory/source-offset";
import { Button, Eyebrow, Panel, Verdict, type VerdictTone } from "./ui";

const labels: Record<AnalysisStatus, string> = { established: "Established", refuted: "Refuted", invalid: "Invalid input", ambiguous: "Ambiguous", contradictory: "Contradictory", unresolved: "Unresolved", "application-failure": "Application result: Error", continuing: "Continuing", "engine-failure": "Engine failure", cancelled: "Cancelled" };
const tones: Record<AnalysisStatus, VerdictTone> = { established: "commit", refuted: "reject", invalid: "reject", ambiguous: "hold", contradictory: "reject", unresolved: "open", "application-failure": "hold", continuing: "hold", "engine-failure": "reject", cancelled: "hold" };

export function Workbench({ station, input, onInputChange, format, examples, analysis }: {
  station: AnalysisStation; input: string; onInputChange: (value: string) => void;
  format: "source" | "json"; examples: StationExample[]; analysis: LaboratoryAnalysis;
}) {
  const editor = useRef<HTMLTextAreaElement>(null);
  const sourceEditors = useRef(new Map<string, HTMLTextAreaElement>());
  const result = analysis.result;
  const title = station[0].toUpperCase() + station.slice(1);
  const documents = result?.sourceDocuments?.filter((item) => item.text !== input) ?? [];

  function navigate(item: Diagnostic): void {
    const document = result?.sourceDocuments?.find((source) => source.id === item.primary.source);
    const target = document && document.text !== input ? sourceEditors.current.get(document.id) : editor.current;
    if (!target) return;
    const source = document?.text ?? input;
    target.focus();
    target.setSelectionRange(sourceTextOffset(source, item.primary.span.start), sourceTextOffset(source, item.primary.span.end));
    target.scrollIntoView({ block: "center", behavior: "auto" });
  }

  return (
    <div className="grid min-w-0 gap-4" data-workbench={station}>
      <Panel className="min-w-0">
        <div className="flex flex-wrap items-center justify-between gap-3">
          <Eyebrow>{format === "source" ? "Pollyaxis source" : "Explicit mathematical input"}</Eyebrow>
          <label className="flex max-w-full items-center gap-2 text-sm text-muted">
            <span>Load example</span>
            <select aria-label={`${title} example`} value="" onChange={(event) => {
              const example = examples.find((candidate) => candidate.id === event.target.value);
              if (example && allowExample(station,example.input)) onInputChange(example.input);
            }} className="min-h-11 min-w-0 max-w-64 border border-line bg-bg px-2 text-fg focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">
              <option value="">Choose an input</option>
              {examples.map((example) => <option key={example.id} value={example.id}>{example.title}</option>)}
            </select>
          </label>
        </div>
        <DraftFiles station={station} input={input} format={format} change={onInputChange} result={result} />
        <label className="mt-4 grid gap-2">
          <span className="text-sm text-muted">{title} {format === "source" ? "source" : "mathematical input"}</span>
          <textarea ref={editor} id={`lab-input-${station}`} data-station-input={station} value={input}
            onChange={(event) => onInputChange(event.target.value)} spellCheck={false} autoCapitalize="off"
            rows={Math.min(18, Math.max(7, input.split("\n").length))}
            className="w-full min-w-0 resize-y rounded border border-line bg-bg p-3 font-mono text-sm leading-relaxed text-fg focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-2 focus-visible:outline-gilt" />
        </label>
        <div className="mt-3 flex flex-wrap items-center gap-3">
          <Button kind="gilt" onClick={() => void analysis.run()}>Analyse input</Button>
          <Button disabled={!analysis.running || analysis.cancelling} onClick={() => void analysis.cancel()}>Cancel analysis</Button>
          <p role="status" aria-live="polite" className="text-sm text-muted">
            {analysis.cancelling ? "Cancellation requested." : analysis.running ? "Analysing this input…" : result ? "Analysis returned for this input." : "No result for this input. Select Analyse input."}
          </p>
        </div>
        {analysis.error ? <p role="alert" className="mt-3 break-words text-sm text-fg">No verified result was returned. {analysis.error}</p> : null}
      </Panel>

      {result ? <div className="grid min-w-0 gap-4" data-testid="analysis-report" data-status={result.status} data-input-digest={result.inputDigest}>
        <Verdict tone={tones[result.status]} kicker={labels[result.status]} title={result.summary}>
          <p>{result.scope}</p>
          <dl className="mt-3 grid min-w-0 grid-cols-1 gap-2 font-mono text-xs">
            <div><dt className="text-faint">Checking mechanism</dt><dd className="break-all text-fg">{result.mechanism}</dd></div>
            <div><dt className="text-faint">Input SHA256</dt><dd className="break-all text-fg">{result.inputDigest}</dd></div>
            <div><dt className="text-faint">Reference</dt><dd>Specification {result.specification}; source profile {result.sourceProfile}; Unicode {result.unicode}</dd></div>
          </dl>
          {result.limitations?.length ? <ul className="mt-3 list-disc space-y-1 pl-4">{result.limitations.map((limit) => <li key={limit}>{limit}</li>)}</ul> : null}
        </Verdict>
        {documents.length ? <Panel className="min-w-0"><Eyebrow>Source associated with this result</Eyebrow>
          {documents.map((document) => <label className="mt-3 grid gap-2" key={document.id}>
            <span className="break-words font-mono text-xs text-muted">{document.id}</span>
            <textarea readOnly aria-label={`Analysed source ${document.id}`} value={document.text} rows={Math.min(12, Math.max(3, document.text.split("\n").length))}
              ref={(element) => { if (element) sourceEditors.current.set(document.id, element); else sourceEditors.current.delete(document.id); }}
              className="w-full min-w-0 border border-line bg-bg p-3 font-mono text-xs text-fg focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt" />
          </label>)}
        </Panel> : null}
        {result.diagnostics.length ? <Panel className="min-w-0"><Eyebrow>Diagnostics</Eyebrow><ol className="mt-3 grid gap-3">
          {result.diagnostics.map((item, index) => <li key={`${item.code}-${index}`} className="min-w-0 border-l border-line pl-3">
            <button type="button" onClick={() => navigate(item)} className="min-h-11 break-words text-left font-mono text-sm text-gilt underline decoration-line underline-offset-4 focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">
              {item.code} · {item.primary.source}:{item.primary.span.line}:{item.primary.span.column + 1}
            </button>
            <p className="break-words text-sm text-fg">{item.message}</p>
            <p className="mt-1 text-xs text-muted">{item.phase} · {item.judgement}</p>
            {item.related.map((cause, causeIndex) => <p key={causeIndex} className="mt-1 break-words text-xs text-muted">{cause.role}: {cause.source}:{cause.span.line}:{cause.span.column + 1}</p>)}
          </li>)}
        </ol></Panel> : null}
        {result.obligations.length ? <Panel className="min-w-0"><Eyebrow>Obligations and conditions</Eyebrow>
          <pre className="mt-3 max-h-96 overflow-auto whitespace-pre-wrap break-all font-mono text-xs text-muted">{JSON.stringify(result.obligations, null, 2)}</pre>
        </Panel> : null}
        <details className="min-w-0 rounded border border-line bg-surface p-4">
          <summary className="min-h-11 cursor-pointer text-sm text-fg focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">Complete structured result</summary>
          <pre data-testid="structured-result" className="max-h-[36rem] overflow-auto whitespace-pre-wrap break-all font-mono text-xs text-muted">{JSON.stringify(result, null, 2)}</pre>
        </details>
      </div> : null}
    </div>
  );
}
