import {useDraft} from "./draft";
import { useState } from "react";
import { ArrowDown, ArrowUp } from "lucide-react";
import { ORDER_SOURCE, SOURCE_EXAMPLES } from "@/lib/laboratory/source-examples";
import type { OrderData } from "@/lib/laboratory/source-stations";
import type { StationProps } from "@/lib/laboratory/types";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import { Button, Cite, Eyebrow, Panel, Verdict } from "./ui";
import { Workbench } from "./workbench";

const DUPLICATE = "\n\n// Added duplicate seed\nlet seed = 0\n";

export function OrderStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("order", initialInput, ORDER_SOURCE);
  const analysis = useLaboratory("order", input);
  const data = analysis.result?.data as Partial<OrderData> | undefined;
  const items = [...(data?.declarations ?? [])].filter(item => item.sourceSpan).sort((a, b) => a.sourceSpan!.start - b.sourceSpan!.start);
  const duplicate = input.endsWith(DUPLICATE);

  function move(index: number, dir: -1 | 1) {
    const next = index + dir;
    if (next < 0 || next >= items.length) return;
    const a = items[Math.min(index, next)].sourceSpan!;
    const b = items[Math.max(index, next)].sourceSpan!;
    const bytes = new TextEncoder().encode(input);
    const decoder = new TextDecoder("utf-8", { ignoreBOM: true });
    setInput([
      bytes.slice(0, a.start), bytes.slice(b.start, b.end), bytes.slice(a.end, b.start),
      bytes.slice(a.start, a.end), bytes.slice(b.end),
    ].map(part => decoder.decode(part)).join(""));
  }

  const execution = data?.execution;
  const value = execution?.value;
  const renderedValue = value && "decimal" in value ? value.decimal : value ? JSON.stringify(value) : undefined;

  return (
    <div className="grid gap-6">
      <Cite section="§2.3 · §4.1 · §16.2">
        Rearranging these declarations preserves their references and the value of answer. Source position is not an order.
      </Cite>

      <Workbench station="order" input={input} onInputChange={setInput} format="source" examples={SOURCE_EXAMPLES.filter(example => example.station === "order")} analysis={analysis} />

      <div className="grid gap-4 lg:grid-cols-5">
        <Panel className="min-w-0 lg:col-span-3">
          <div className="mb-4 flex flex-wrap items-end justify-between gap-3">
            <div>
              <Eyebrow>Declarations from the analysed source</Eyebrow>
              <h2 className="mt-1 font-display text-2xl">Pure declarations</h2>
            </div>
            <Button pressed={duplicate} onClick={() => setInput(duplicate ? input.slice(0, -DUPLICATE.length) : input + DUPLICATE)}>
              {duplicate ? "Withdraw the second seed" : "Declare seed again"}
            </Button>
          </div>
          <ol className="grid gap-2">
            {items.map((item, index) => (
              <li
                key={item.origin}
                className="flex min-w-0 items-stretch gap-2 border border-line bg-bg"
              >
                <span className="flex w-10 items-center justify-center font-mono text-xs text-faint">
                  {index + 1}
                </span>
                <code className="min-w-0 flex-1 self-center py-3 font-mono text-sm break-words whitespace-pre-wrap text-fg">
                  {item.code}
                </code>
                <div className="flex flex-col border-l border-line">
                  <button
                    type="button"
                    aria-label={`Move ${item.name} earlier`}
                    disabled={index === 0}
                    onClick={() => move(index, -1)}
                    className="flex h-11 w-11 items-center justify-center text-muted hover:text-gilt disabled:opacity-30"
                  >
                    <ArrowUp className="size-4" strokeWidth={1.5} />
                  </button>
                  <button
                    type="button"
                    aria-label={`Move ${item.name} later`}
                    disabled={index === items.length - 1}
                    onClick={() => move(index, 1)}
                    className="flex h-11 w-11 items-center justify-center border-t border-line text-muted hover:text-gilt disabled:opacity-30"
                  >
                    <ArrowDown className="size-4" strokeWidth={1.5} />
                  </button>
                </div>
              </li>
            ))}
          </ol>
          <p className="mt-3 text-xs text-faint">
            {items.length ? "Moving a row edits the exact source. Run the changed programme to obtain its new graph and result." : "Run the source to populate its parsed declarations and rearrangement controls."}
          </p>
        </Panel>

        <Panel className="lg:col-span-2">
          <Eyebrow>Resolved source dependencies</Eyebrow>
          <ul className="mt-4 grid gap-3">
            {(data?.edges ?? []).map((edge) => (
              <li key={edge.from + edge.to} className="text-sm break-words">
                <p className="font-mono break-all text-fg">
                  {edge.fromName}
                  <span className="px-2 text-gilt">→</span>
                  {edge.toName}
                </p>
                <p className="text-muted">{edge.toName} depends on the resolved origin of {edge.fromName}.</p>
              </li>
            ))}
          </ul>
          {!data ? <p className="mt-3 text-sm text-muted">No current analysis is displayed.</p> : null}
        </Panel>
      </div>

      {execution && ["completed", "application-failure"].includes(execution.status) && renderedValue !== undefined ? (
        <Verdict tone={execution.status === "application-failure" ? "reject" : "commit"} kicker="Native execution result" title={execution.status === "application-failure" ? "Application error returned" : String(renderedValue)}>
          {execution.status === "application-failure" ? <p className="mb-2 break-all font-mono text-xs">{renderedValue}</p> : null}
          <p>Returned by {execution.provenance.entry}. The exact value, source identities, interface identities and observations are retained in this run.</p>
        </Verdict>
      ) : null}
    </div>
  );
}
