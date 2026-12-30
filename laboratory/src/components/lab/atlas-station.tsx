import { useEffect, useMemo, useRef, useState } from "react";
import { STATION_REFERENCE } from "@/lib/atlas";
import { LABORATORY_EXAMPLES } from "@/lib/laboratory/examples";
import { inReferenceSection, isIndexItem, REFERENCE_KINDS, searchReference, type ReferenceKind } from "@/lib/laboratory/reference";
import type { StationReferenceEntry } from "@/lib/laboratory/reference-types";
import type { StationExample } from "@/lib/laboratory/types";
import { Button, Eyebrow, Panel } from "./ui";

const kindNames: Record<ReferenceKind, string> = { all: "All reference", glossary: "Glossary definitions", syntax: "Syntax and grammar", interfaces: "Library interfaces", diagnostics: "Diagnostics", clauses: "Specification clauses" };
const sectionIds = Array.from({ length: 16 }, (_, index) => String(index + 1)).concat(["B", "C", "D", "E", "F", "G", "H", "I", "J", "K"]);

function ClauseBody({ clause }: { clause: StationReferenceEntry }) {
  return <>
    <p className="mt-2 font-mono text-xs text-gilt">{clause.status} · {clause.category}</p>
    {clause.text ? <pre className="mt-3 max-h-[32rem] overflow-auto whitespace-pre-wrap break-words font-mono text-xs leading-relaxed text-muted">{clause.text}</pre> : <p className="mt-3 text-sm text-muted">The definitions are in this section’s numbered clauses.</p>}
  </>;
}

export function AtlasStation({ onOpenExample }: { onOpenExample: (example: StationExample) => void }) {
  const [query, setQuery] = useState("");
  const [sectionFilter, setSectionFilter] = useState("");
  const [kind, setKind] = useState<ReferenceKind>("all");
  const [visible, setVisible] = useState(20);
  const [selectedClause, setSelectedClause] = useState<string>();
  const clauseHeading = useRef<HTMLHeadingElement>(null);
  const clauseOrigin = useRef<HTMLButtonElement>(null);
  const needle = query.trim().toLocaleLowerCase("en");
  const matches = useMemo(() => searchReference(STATION_REFERENCE, {query, section: sectionFilter, kind}), [query, sectionFilter, kind]);
  const clause = STATION_REFERENCE.entries.find(entry => entry.id === selectedClause);
  useEffect(() => { if (selectedClause) clauseHeading.current?.focus(); }, [selectedClause]);
  const cards = useMemo(() => LABORATORY_EXAMPLES.filter(card =>
    (!sectionFilter || card.clauses.some(id => inReferenceSection(id.replace(/^§/, ""), sectionFilter))) &&
    `${card.id} ${card.title} ${card.station} ${card.input} ${card.clauses.join(" ")}`.toLocaleLowerCase("en").includes(needle)), [needle, sectionFilter]);

  return <div className="grid min-w-0 gap-6">
    <div>
      <Eyebrow>Specification {STATION_REFERENCE.specification}</Eyebrow>
      <h2 className="mt-2 font-display text-3xl text-balance">Glossary, controlled reference and runnable cases</h2>
      <p className="mt-2 max-w-2xl text-sm leading-relaxed text-pretty text-muted">Search definitions, grammar, interfaces and diagnostics. Read their controlling clauses or open an editable case in its station.</p>
      <p className="mt-2 text-xs leading-relaxed text-muted">Language specification {STATION_REFERENCE.specification} · source implementation {STATION_REFERENCE.sourceProfile} · {STATION_REFERENCE.executionProfile} · Unicode {STATION_REFERENCE.unicode}</p>
    </div>
    <label className="grid min-w-0 gap-2">
      <span className="font-mono text-xs tracking-widest text-muted uppercase">Search the atlas</span>
      <input value={query} onChange={event => { setQuery(event.target.value); setVisible(20); }} placeholder="Axis, Dimensions::align, forall, E_BINDER_SHADOW…" className="min-h-11 min-w-0 border border-line bg-surface px-3 text-sm text-fg outline-none placeholder:text-faint focus:border-gilt" />
    </label>
    <div className="flex min-w-0 flex-wrap gap-4">
      <label className="grid min-w-0 gap-2 text-sm text-muted">
        <span>Reference content</span>
        <select value={kind} onChange={event => { setKind(event.target.value as ReferenceKind); setVisible(20); }} className="min-h-11 max-w-full border border-line bg-surface px-3 text-fg focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">
          {REFERENCE_KINDS.map(value => <option value={value} key={value}>{kindNames[value]}</option>)}
        </select>
      </label>
      <label className="grid min-w-0 gap-2 text-sm text-muted">
        <span>Reference section</span>
        <select value={sectionFilter} onChange={event => { setSectionFilter(event.target.value); setVisible(20); }} className="min-h-11 max-w-full border border-line bg-surface px-3 text-fg focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">
          <option value="">All sections</option>
          {sectionIds.map(id => <option value={id} key={id}>{/^[A-Z]$/.test(id) ? "Appendix " : "Section "}{id}</option>)}
        </select>
      </label>
    </div>
    <p role="status" aria-live="polite" className="text-sm text-muted">{matches.length} matching entries; showing {Math.min(visible, matches.length)}.</p>
    {clause ? <Panel className="min-w-0" data-selected-clause={clause.id}>
      <h3 ref={clauseHeading} tabIndex={-1} className="break-words font-display text-2xl focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">Clause {clause.id}: {clause.title}</h3>
      <ClauseBody clause={clause} />
      <div className="mt-3 flex flex-wrap gap-2" aria-label={`Numbered clauses within ${clause.id}`}>
        {STATION_REFERENCE.entries.filter(entry => entry.id.startsWith(clause.id + ".") && !entry.id.slice(clause.id.length + 1).includes(".")).map(entry => <Button key={entry.id} onClick={() => setSelectedClause(entry.id)}>Read clause {entry.id}</Button>)}
      </div>
      <Button className="mt-4" onClick={() => { setSelectedClause(undefined); clauseOrigin.current?.focus(); }}>Return to reference entry</Button>
    </Panel> : null}
    <div className="grid min-w-0 gap-3">
      {matches.slice(0, visible).map(item => <Panel key={item.id} className="min-w-0" data-reference-id={item.id}>
        <h3 className="break-words font-display text-2xl">{isIndexItem(item) ? item.title : `${item.id} ${item.title}`}</h3>
        <p className="mt-2 font-mono text-xs text-gilt">{item.status} · {item.category}{item.status === "controlled reference" ? " · controlling clauses: normative (adopted)" : ""}</p>
        {isIndexItem(item) ? <>
          {item.implementation ? <>
            <p className="mt-3 break-words text-xs text-muted">{item.implementation.profile} · module revision {item.implementation.moduleRevision} · {item.implementation.visibility}</p>
            <p className="mt-2 break-all font-mono text-xs text-muted">Origin: {item.implementation.origin}</p>
            <details className="mt-3 min-w-0">
              <summary className="min-h-11 cursor-pointer text-sm text-gilt focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">Read complete interface {item.title}</summary>
              <pre className="max-h-[32rem] overflow-auto whitespace-pre-wrap break-words font-mono text-xs leading-relaxed text-muted">{item.text}</pre>
            </details>
          </> : <p className="mt-3 whitespace-pre-wrap break-words text-sm leading-relaxed text-fg">{item.text}</p>}
          {item.sourceClause ? <p className="mt-3 text-xs text-muted">Reference source: {item.sourceClause}, line {item.sourceStartLine}. {item.sourceClause === "C.3" ? "D is an explicitly imported alias for Dimensions." : ""}</p> : null}
          <div className="mt-3 flex flex-wrap gap-2" aria-label={`Controlling clauses for ${item.title}`}>
            {item.clauses.map(id => <Button key={id} onClick={event => { clauseOrigin.current = event.currentTarget; setSelectedClause(id); if (id === selectedClause) clauseHeading.current?.focus(); }}>Read clause {id}</Button>)}
          </div>
          {item.locations?.length ? <details className="mt-3 min-w-0">
            <summary className="min-h-11 cursor-pointer text-sm text-gilt focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">Read implementation references for {item.title}</summary>
            <ul className="grid min-w-0 gap-3">{item.locations.map(location => <li key={`${location.path}:${location.line}`} className="min-w-0"><p className="break-all text-xs text-muted">{location.path}:{location.line}</p><pre className="overflow-auto whitespace-pre-wrap break-all font-mono text-xs text-muted">{location.text}</pre></li>)}</ul>
          </details> : null}
        </> : item.text ? <>
          <p className="mt-3 whitespace-pre-wrap break-words text-sm leading-relaxed text-fg">{item.text.split("\n\n")[0]}</p>
          <details className="mt-3 min-w-0"><summary className="min-h-11 cursor-pointer text-sm text-gilt focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">Read complete clause {item.id}</summary><ClauseBody clause={item} /></details>
        </> : <p className="mt-3 text-sm text-muted">The definitions are in this section’s numbered clauses.</p>}
      </Panel>)}
      {!matches.length ? <p className="text-sm text-muted">No reference entry matches that search.</p> : null}
    </div>
    {visible < matches.length ? <Button onClick={() => setVisible(count => count + 20)}>Show more entries</Button> : null}
    <div>
      <Eyebrow>Runnable inputs</Eyebrow>
      <p className="mt-2 text-sm text-muted">Opening a case loads its input. Analyse it to obtain a new engine result.</p>
      <div className="mt-3 grid gap-3 md:grid-cols-2">{cards.map(card => <article key={card.id} className="min-w-0 border border-line bg-bg p-4">
        <h3 className="break-words font-mono text-sm text-gilt">{card.id}</h3><p className="mt-2 text-sm leading-relaxed text-fg">{card.title}</p><p className="my-2 text-xs text-muted">{card.clauses.join(" · ")}</p><Button onClick={() => onOpenExample(card)}>Open in {card.station[0].toUpperCase() + card.station.slice(1)}</Button>
      </article>)}</div>
      {!cards.length ? <p className="mt-3 text-sm text-muted">No runnable input matches.</p> : null}
    </div>
    <details className="min-w-0 border-t border-line pt-4 text-xs text-muted">
      <summary className="min-h-11 cursor-pointer focus-visible:outline focus-visible:outline-2 focus-visible:outline-gilt">Reference source and coverage</summary>
      <p className="break-words">{STATION_REFERENCE.sourceFile}</p><p className="mt-2 break-all font-mono">SHA256 {STATION_REFERENCE.sourceSha256}</p>
      <p className="mt-2">{STATION_REFERENCE.counts.glossary} glossary entries; {STATION_REFERENCE.counts.grammar} grammar productions; {STATION_REFERENCE.counts.engineInterfaces} engine interface declarations; {STATION_REFERENCE.counts.diagnostics} diagnostic codes; {STATION_REFERENCE.counts.clauses} clauses and appendix headings.</p>
      <p className="mt-2">{STATION_REFERENCE.coverage}</p>
    </details>
  </div>;
}
