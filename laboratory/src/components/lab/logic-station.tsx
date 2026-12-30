import {useDraft} from "./draft";
import { useState } from "react";
import { logicBinderSource, SOURCE_EXAMPLES } from "@/lib/laboratory/source-examples";
import type { LogicData, SourceTree } from "@/lib/laboratory/source-stations";
import type { StationProps } from "@/lib/laboratory/types";
import { useLaboratory } from "@/lib/laboratory/use-laboratory";
import { Cite, Eyebrow, Panel, Verdict } from "./ui";
import { cn } from "./ui";
import { Workbench } from "./workbench";

const LOGIC_EXAMPLES = SOURCE_EXAMPLES.filter(example => example.station === "logic");

export function LogicStation({ initialInput }: StationProps = {}) {
  const [input, setInput] = useDraft("logic", initialInput, LOGIC_EXAMPLES.find(example => example.id === "logic-mixed")!.input);
  const [inner, setInner] = useState("x");
  const analysis = useLaboratory("logic", input);
  const data = analysis.result?.data as Partial<LogicData> | undefined;
  const logicalTrees = data?.trees?.filter(tree => ["check", "predicate", "proof"].includes(tree.kind)) ?? [];

  return (
    <div className="grid gap-6">
      <Cite section="§10.3 · §10.4 · §16.5">
        Parentheses decide whether a connective sits inside a quantifier or beside it. Missing grouping is an error, not a house style.
      </Cite>

      <Workbench station="logic" input={input} onInputChange={setInput} format="source" examples={LOGIC_EXAMPLES} analysis={analysis} />

      <div className="grid gap-4 lg:grid-cols-2">
        <Panel className="min-w-0">
          <Eyebrow>Editable source examples</Eyebrow>
          <ul className="mt-4 grid gap-2">
            {LOGIC_EXAMPLES.map((item) => (
              <li key={item.id}>
                <button
                  type="button"
                  aria-pressed={input === item.input}
                  onClick={() => setInput(item.input)}
                  className={cn(
                    "min-h-11 w-full border px-3 text-left font-mono text-sm break-words",
                    input === item.input ? "border-gilt text-gilt" : "border-line text-fg hover:border-muted",
                  )}
                >
                  {item.title}
                </button>
              </li>
            ))}
          </ul>
        </Panel>
        <div className="grid min-w-0 content-start gap-4">
          <Panel>
            <Eyebrow>Parsed logical structure</Eyebrow>
            {logicalTrees.length ? <ul className="mt-3 grid gap-3">{logicalTrees.map((tree, index) => <LogicTree key={tree.span.start + ":" + index} tree={tree} />)}</ul> : <p className="mt-3 text-sm text-muted">Run the source to inspect its actual logical syntax and grouping.</p>}
          </Panel>
          <Panel>
            <Eyebrow>Nested binder input</Eyebrow>
            <p className="mt-3 font-mono text-sm text-fg">
              forall x in domain(): exists{" "}
              <input
                aria-label="Inner binder name"
                value={inner}
                onChange={(event) => {
                  setInner(event.target.value);
                  setInput(logicBinderSource(event.target.value));
                }}
                className="w-16 border border-line bg-bg px-2 py-1 text-gilt outline-none focus:border-gilt"
              />{" "}
              in domain(): true
            </p>
            <p className="mt-3 text-sm text-muted">
              Changing the binder loads a complete quantified programme in the source editor. Run it to check normalized names and active scopes. The external domain in this example has no supplied coverage evidence.
            </p>
            {data?.binders?.length ? <ul className="mt-3 grid gap-2 font-mono text-xs break-all text-fg">{data.binders.map(binder => <li key={binder.origin}>{binder.name}: {binder.origin}</li>)}</ul> : null}
          </Panel>
        </div>
      </div>

      {data?.sourceStatus ? (
        <Verdict tone={data.sourceStatus === "valid-source" ? "commit" : data.sourceStatus === "invalid-source" ? "reject" : "open"} kicker="Source formation" title={data.sourceStatus === "valid-source" ? "Lexical and grouping checks passed" : "Source formation is not established"}>
          The source processor returned {data.sourceStatus}. Proposition evidence and mathematical admission are reported separately in the analysis above.
        </Verdict>
      ) : null}
      {data?.tokens ? <Panel>
        <details>
          <summary className="min-h-11 cursor-pointer font-mono text-sm text-gilt">Actual tokens and normalized names</summary>
          <ul className="mt-3 grid gap-1 font-mono text-xs break-all text-muted">{data.tokens.filter(token => token.kind !== "EOF").map((token, index) => <li key={token.span.start + ":" + index}>{token.kind} · {JSON.stringify(token.spelling)} → {JSON.stringify(token.value)} · line {token.span.line}</li>)}</ul>
        </details>
      </Panel> : null}
    </div>
  );
}

function LogicTree({ tree }: { tree: SourceTree }) {
  return <li className="min-w-0 border-l border-line pl-3">
    <span className="font-mono text-xs break-all text-fg">{tree.label}</span>
    {tree.children.length ? <ul className="mt-2 grid gap-2">{tree.children.map((child, index) => <LogicTree key={child.span.start + ":" + index} tree={child} />)}</ul> : null}
  </li>;
}
