/** Source spans are UTF-8 bytes; textarea selections are UTF-16 code units. Preserve an original BOM. */
export function sourceTextOffset(source: string, byteOffset: number): number {
  return new TextDecoder("utf-8", { ignoreBOM: true })
    .decode(new TextEncoder().encode(source).slice(0, Math.max(0, byteOffset))).length;
}
