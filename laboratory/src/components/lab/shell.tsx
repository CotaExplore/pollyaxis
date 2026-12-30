import {allowExample} from "./draft";
import { useEffect, useRef, useState } from "react";
import { STATIONS, STATION_REFERENCE, type StationId } from "@/lib/atlas";
import type { StationExample } from "@/lib/laboratory/types";
import { AlignStation } from "./align-station";
import { AtlasStation } from "./atlas-station";
import { AxesStation } from "./axes-station";
import { CallsStation } from "./calls-station";
import { CollectiveStation } from "./collective-station";
import { EvidenceStation } from "./evidence-station";
import { JointStation } from "./joint-station";
import { LogicStation } from "./logic-station";
import { OrderStation } from "./order-station";
import { cn } from "./ui";

export function Lab() {
  const [station, setStation] = useState<StationId>("order");
  const [example, setExample] = useState<StationExample | undefined>();
  const main = useRef<HTMLElement>(null);
  useEffect(() => { main.current?.focus(); }, [station]);
  function openExample(selected: StationExample) { if(!allowExample(selected.station,selected.input))return; setExample(selected); setStation(selected.station); }

  return (
    <div className="min-h-dvh">
      <header className="border-b border-line">
        <div className="mx-auto flex max-w-6xl flex-wrap items-end justify-between gap-4 px-4 py-6 md:px-8">
          <div>
            <p className="font-mono text-xs tracking-widest text-gilt uppercase">Specification {STATION_REFERENCE.specification}</p>
            <h1 className="font-display text-4xl leading-none tracking-tight text-fg md:text-5xl">
              Pollyaxis
            </h1>
            <p className="mt-2 max-w-xl font-display text-lg text-pretty text-muted italic">
              Relationships create the order that arises.
            </p>
          </div>
          <p className="max-w-xs text-sm leading-relaxed text-muted">
            A laboratory for checking source, mathematical conditions and complete changes with the Pollyaxis engine.
          </p>
        </div>
        <nav aria-label="Instruments" className="border-t border-line">
          <ul className="mx-auto flex max-w-6xl gap-0 overflow-x-auto px-4 md:px-8">
            {STATIONS.map((item) => (
              <li key={item.id} className="shrink-0">
                <button
                  type="button"
                  aria-current={station === item.id ? "page" : undefined}
                  onClick={() => { setExample(undefined); setStation(item.id); }}
                  className={cn(
                    "flex min-h-12 flex-col justify-center border-b-2 px-3 py-2 text-left focus-visible:outline focus-visible:outline-2 focus-visible:outline-offset-[-2px] focus-visible:outline-gilt",
                    station === item.id ? "border-gilt text-fg" : "border-transparent text-muted hover:text-fg",
                  )}
                >
                  <span className="text-sm">{item.label}</span>
                  <span className="font-mono text-xs tracking-wide text-faint">{item.section}</span>
                </button>
              </li>
            ))}
          </ul>
        </nav>
      </header>

      <main ref={main} tabIndex={-1} aria-label={`${station} station`} className="mx-auto max-w-6xl px-4 py-6 outline-none md:px-8 md:py-8">
        {station === "order" ? <OrderStation initialInput={example?.input} /> : null}
        {station === "axes" ? <AxesStation initialInput={example?.input} /> : null}
        {station === "collective" ? <CollectiveStation initialInput={example?.input} /> : null}
        {station === "joint" ? <JointStation initialInput={example?.input} /> : null}
        {station === "evidence" ? <EvidenceStation initialInput={example?.input} /> : null}
        {station === "logic" ? <LogicStation initialInput={example?.input} /> : null}
        {station === "align" ? <AlignStation initialInput={example?.input} /> : null}
        {station === "calls" ? <CallsStation initialInput={example?.input} /> : null}
        {station === "atlas" ? <AtlasStation onOpenExample={openExample} /> : null}
      </main>

      <footer className="border-t border-line">
        <div className="mx-auto flex max-w-6xl flex-wrap items-baseline justify-between gap-3 px-4 py-6 md:px-8">
          <p className="font-mono text-xs tracking-widest text-faint uppercase">
            Pollyaxis · Source profile 0.32.1 · Unicode 18.0.0
          </p>
          <p className="text-xs text-faint">Normative text lives in the specification. Each result records its input and checking scope.</p>
        </div>
      </footer>
    </div>
  );
}
