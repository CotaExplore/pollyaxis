import type { ReferenceIndexItem, StationReference, StationReferenceEntry } from "./reference-types.ts";

export const REFERENCE_KINDS = ["all", "glossary", "syntax", "interfaces", "diagnostics", "clauses"] as const;
export type ReferenceKind = typeof REFERENCE_KINDS[number];
export type ReferenceFilters = { query: string; section: string; kind: ReferenceKind };
export type ReferenceMatch = ReferenceIndexItem | StationReferenceEntry;

export function isIndexItem(item: ReferenceMatch): item is ReferenceIndexItem {
  return "clauses" in item;
}

export function inReferenceSection(id: string, section: string): boolean {
  return !section || id === section || id.startsWith(section + ".");
}

export function searchReference(reference: StationReference, filters: ReferenceFilters): ReferenceMatch[] {
  const needle = filters.query.trim().toLocaleLowerCase("en");
  const items: ReferenceMatch[] = filters.kind === "clauses" ? reference.entries : filters.kind === "all" ? [...reference.index, ...reference.entries] : reference.index;
  return items.filter(item => {
    const indexed = isIndexItem(item);
    if (filters.kind === "glossary" && (!indexed || !item.sourceClause?.startsWith("C."))) return false;
    if (filters.kind === "syntax" && item.category !== "syntax") return false;
    if (filters.kind === "interfaces" && !["interface", "engine interface"].includes(item.category)) return false;
    if (filters.kind === "diagnostics" && item.category !== "diagnostic") return false;
    const targets = indexed ? [...item.clauses, ...(item.sourceClause ? [item.sourceClause] : [])] : [item.id];
    if (filters.section && !targets.some(id => inReferenceSection(id, filters.section))) return false;
    const extra = indexed ? `${item.aliases.join(" ")} ${item.implementation?.profile ?? ""} ${item.implementation?.origin ?? ""} ${(item.locations ?? []).map(location => `${location.path} ${location.text}`).join(" ")}` : "";
    return `${item.id} ${item.title} ${item.text} ${item.category} ${item.status} ${item.diagnosticCodes.join(" ")} ${targets.join(" ")} ${extra}`.toLocaleLowerCase("en").includes(needle);
  });
}
