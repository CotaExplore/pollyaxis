/** Canonical normalisation using only the supplied UCD (UAX #15, §§1.3, 3, 15). */
export type CanonicalData = {
  combiningClass: ReadonlyMap<number, number>;
  decomposition: ReadonlyMap<number, readonly number[]>;
  composition: ReadonlyMap<string, number>;
};
const SBase = 0xac00, LBase = 0x1100, VBase = 0x1161, TBase = 0x11a7;
const LCount = 19, VCount = 21, TCount = 28, NCount = VCount * TCount;
const SCount = LCount * NCount;

export function canonicalNormalizer(data: CanonicalData) {
  const ccc = (cp: number) => data.combiningClass.get(cp) ?? 0;
  function decompose(cp: number, out: number[], active: Set<number>): void {
    if (cp >= 0xd800 && cp <= 0xdfff) throw new RangeError('Non-scalar normalization input');
    const s = cp - SBase;
    if (s >= 0 && s < SCount) {
      out.push(LBase + Math.floor(s / NCount), VBase + Math.floor((s % NCount) / TCount));
      if (s % TCount) out.push(TBase + s % TCount);
      return;
    }
    const parts = data.decomposition.get(cp);
    if (!parts) { out.push(cp); return; }
    if (active.has(cp)) throw new Error('Cyclic canonical decomposition in supplied UCD');
    active.add(cp);
    for (const part of parts) decompose(part, out, active);
    active.delete(cp);
  }
  function ordered(input: string): number[] {
    const decomposed: number[] = [];
    for (const ch of input) decompose(ch.codePointAt(0)!, decomposed, new Set());
    // Sort each non-starter run stably; starters cannot cross that boundary.
    const out: number[] = [], run: {cp: number; cls: number; index: number}[] = [];
    const flush = () => {
      run.sort((a, b) => a.cls - b.cls || a.index - b.index);
      for (const v of run) out.push(v.cp);
      run.length = 0;
    };
    for (const cp of decomposed) {
      const cls = ccc(cp);
      if (cls === 0) { flush(); out.push(cp); }
      else run.push({cp, cls, index: run.length});
    }
    flush(); return out;
  }
  function composePair(a: number, b: number): number | undefined {
    const l = a - LBase, v = b - VBase;
    if (l >= 0 && l < LCount && v >= 0 && v < VCount) return SBase + (l * VCount + v) * TCount;
    const s = a - SBase, t = b - TBase;
    if (s >= 0 && s < SCount && s % TCount === 0 && t > 0 && t < TCount) return a + t;
    return data.composition.get(`${a},${b}`);
  }
  const text = (points: number[]) => points.map(cp => String.fromCodePoint(cp)).join('');
  return {
    nfd(input: string): string { return text(ordered(input)); },
    nfc(input: string): string {
      const out: number[] = []; let starter = -1, lastClass = 0;
      for (const cp of ordered(input)) {
        const cls = ccc(cp);
        const composite = starter >= 0 && (lastClass < cls || lastClass === 0)
          ? composePair(out[starter], cp) : undefined;
        if (composite !== undefined) out[starter] = composite;
        else {
          if (cls === 0) starter = out.length;
          out.push(cp); lastClass = cls;
        }
      }
      return text(out);
    },
  };
}
