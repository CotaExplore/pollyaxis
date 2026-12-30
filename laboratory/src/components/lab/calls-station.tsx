import {useDraft} from "./draft";
import { useState } from "react";
import { SOURCE_EXAMPLES } from "@/lib/laboratory/source-examples";
import type { CallsData, SourceTree } from "@/lib/laboratory/source-stations";
import type { StationProps } from "@/lib/laboratory/types";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import { Cite, Eyebrow, Panel } from "./ui";
import { cn } from "./ui";
import { Workbench } from "./workbench";

const CALL_EXAMPLES = SOURCE_EXAMPLES.filter(example => example.station === "calls");
const SYNTAX_IDS = ["calls-generic", "calls-index-result", "calls-call-index"];
const SYNTAX_EXAMPLES = CALL_EXAMPLES.filter(example => SYNTAX_IDS.includes(example.id));

export function CallsStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("calls", initialInput, CALL_EXAMPLES.find(example => example.id === "calls-remote")!.input);
  const analysis = useLaboratory("calls", input);
  const data = analysis.result?.data as Partial<CallsData> | undefined;

  return (
    <div className="grid gap-6">
      <Cite section="§11.2 · §13 · §16.6 · §16.7">
        Explicit generic application, indexing and calls attach in the order they are written. Generic inference looks only at the immediate expression.
      </Cite>

      <Workbench station="calls" input={input} onInputChange={setInput} format="source" examples={CALL_EXAMPLES} analysis={analysis} />

      <div className="grid gap-3 lg:grid-cols-3">
        {SYNTAX_EXAMPLES.map((example) => (
          <Panel key={example.id} className="min-w-0">
            <Eyebrow>Editable postfix example</Eyebrow>
            <h2 className="mt-3 font-display text-xl text-gilt">{example.title}</h2>
            <button type="button" aria-pressed={input === example.input} onClick={() => setInput(example.input)} className="mt-4 min-h-11 border border-line px-3 text-left text-sm hover:border-gilt">Load source</button>
            <p className="mt-3 text-sm leading-relaxed text-muted">The tree below is generated when this complete source is analysed.</p>
          </Panel>
        ))}
      </div>

      <Panel className="min-w-0">
        <Eyebrow>Generated source trees</Eyebrow>
        {data?.trees?.length ? <ul className="mt-4 grid gap-3">{data.trees.filter(tree => !["import", "entry"].includes(tree.kind)).map((tree, index) => <CallTree key={tree.span.start + ":" + index} tree={tree} />)}</ul> : <p className="mt-3 text-sm text-muted">Run the source to see its parsed call, generic application and index structure.</p>}
      </Panel>

      <Panel>
        <Eyebrow>What the checker is allowed to see</Eyebrow>
        <div className="mt-4 grid gap-2">
          {CALL_EXAMPLES.filter(example => !SYNTAX_IDS.includes(example.id)).map((item) => (
            <button
              key={item.id}
              type="button"
              aria-pressed={input === item.input}
              onClick={() => setInput(item.input)}
              className={cn(
                "min-h-11 border px-3 text-left font-mono text-sm",
                input === item.input ? "border-gilt text-gilt" : "border-line text-fg hover:border-muted",
              )}
            >
              {item.title}
            </button>
          ))}
        </div>
      </Panel>

      <div className="grid gap-4 lg:grid-cols-2">
        <article className="min-w-0 border border-line bg-surface p-4">
          <Eyebrow>Actual local constraints and substitutions</Eyebrow>
          {data?.calls?.length ? <ul className="mt-3 grid gap-4">{data.calls.map((call, index) => <li key={call.span.start + ":" + index} className="min-w-0 border-l border-gilt pl-3">
            <p className="font-mono text-xs break-all text-gilt">{call.target} · {call.status}</p>
            <p className="mt-1 font-mono text-xs break-all text-fg">Result {call.result} · kind {call.resultKind}</p>
            {Object.entries(call.substitution).map(([origin, type]) => <p key={origin} className="mt-1 font-mono text-xs break-all text-muted">{origin} = {type}</p>)}
            <details className="mt-2"><summary className="min-h-11 cursor-pointer text-xs text-muted">Constraint evidence</summary><pre className="text-xs break-all whitespace-pre-wrap text-muted">{JSON.stringify({ constraints: call.constraints, witnesses: call.witnesses }, null, 2)}</pre></details>
          </li>)}</ul> : <p className="mt-2 text-sm leading-relaxed text-muted">No analysed call is available for the current input.</p>}
        </article>
        <article className="border border-dashed border-line bg-bg p-4">
          <Eyebrow>Inference boundary</Eyebrow>
          <p className="mt-2 text-sm leading-relaxed text-muted">Immediate argument and declared result information can constrain this call. A remote consumer cannot revise an earlier binding, and a caller’s rigid generic parameter is not a variable for the callee to choose.</p>
        </article>
      </div>

      {data?.declarations && data.contracts && data.recursion ? <div className="grid gap-4 lg:grid-cols-2">
        <Panel className="min-w-0">
          <Eyebrow>Checked declaration kinds</Eyebrow>
          <ul className="mt-3 grid gap-3">{data.declarations.map(declaration => <li key={declaration.origin} className="font-mono text-xs break-all text-muted"><span className="text-gilt">{declaration.name} · {declaration.kind}</span><p className="mt-1">{declaration.type}</p></li>)}</ul>
        </Panel>
        <Panel className="min-w-0">
          <Eyebrow>Callable and recursion conditions</Eyebrow>
          <ul className="mt-3 grid gap-3">{data.contracts.map((contract, index) => <li key={contract.kind + ":" + contract.span.start + ":" + index} className="text-sm break-words text-muted"><span className="font-mono text-xs break-all text-gilt">{contract.kind} · {contract.status}</span><p>{contract.reason ?? contract.origin ?? contract.mechanism}</p></li>)}</ul>
          <p className="mt-3 text-sm text-muted">Recursive interpretation report: {data.recursion.status}. Resolving a generic argument leaves separate correspondence, invocation and observation conditions intact.</p>
        </Panel>
      </div> : null}
    </div>
  );
}

function CallTree({ tree }: { tree: SourceTree }) {
  return <li className="min-w-0 border-l border-line pl-3">
    <span className="font-mono text-xs break-all text-fg">{tree.label}</span>
    {tree.children.length ? <ul className="mt-2 grid gap-2">{tree.children.map((child, index) => <CallTree key={child.span.start + ":" + index} tree={child} />)}</ul> : null}
  </li>;
}
