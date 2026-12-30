/** Original UTF-8 source; locations never refer to normalised or rewritten text. */
export const POLLYAXIS_PROFILE = '0.32.1' as const;
export type SourceSpan = { start: number; end: number; line: number; column: number };
export class SourceError extends Error {
  readonly span: SourceSpan;
  constructor(message: string, span: SourceSpan) { super(message); this.span=span; this.name = 'SourceError'; }
}
export class PollyaxisSource {
  readonly bytes: Uint8Array;
  readonly text: string;
  readonly byteOffsets: number[] = [0];
  readonly positions: {line:number;column:number}[] = [];
  readonly id: string;
  constructor(id: string, input: Uint8Array | string) {
    this.id=id;
    this.bytes = typeof input === 'string' ? new TextEncoder().encode(input) : new Uint8Array(input);
    validateUtf8(this.bytes);
    // ignoreBOM=true retains the initial scalar so original byte offsets remain exact.
    this.text = new TextDecoder('utf-8', {fatal:true, ignoreBOM:true}).decode(this.bytes);
    // JavaScript strings may contain unpaired UTF-16 surrogates; do not silently replace them.
    if (typeof input === 'string' && /[\uD800-\uDBFF](?![\uDC00-\uDFFF])|(?<![\uD800-\uDBFF])[\uDC00-\uDFFF]/u.test(input)) {
      throw new SourceError('Non-scalar source string', {start:0,end:this.bytes.length,line:1,column:0});
    }
    let line = 1, column = 0, offset = 0, previousCR = false;
    for (const scalar of this.text) {
      this.positions.push({line,column}); offset += new TextEncoder().encode(scalar).length;
      this.byteOffsets.push(offset);
      if (scalar === '\r') { line++; column=0; previousCR=true; }
      else if (scalar === '\n') { if (!previousCR) line++; column=0; previousCR=false; }
      else { if(!(scalar==='\ufeff'&&this.positions.length===1))column++; previousCR=false; }
    }
    this.positions.push({line,column});
  }
  byteSpan(start: number, end: number): SourceSpan {
    if(start<0||end<start||end>this.bytes.length)throw new RangeError('Invalid byte span');
    let lo=0,hi=this.byteOffsets.length-1;
    while(lo<hi){const mid=Math.ceil((lo+hi)/2);if(this.byteOffsets[mid]<=start)lo=mid;else hi=mid-1;}
    return {start,end,...this.positions[lo]};
  }
  span(startScalar: number, endScalar: number): SourceSpan {
    const p = this.positions[startScalar];
    if (!p || endScalar < startScalar || endScalar >= this.byteOffsets.length) throw new RangeError('Invalid scalar span');
    return {start:this.byteOffsets[startScalar],end:this.byteOffsets[endScalar],...p};
  }
}

/** Reject the first malformed byte sequence, without replacement characters (K.2). */
export function validateUtf8(bytes: Uint8Array): void {
  let i = 0, line = 1, column = 0, previousCR = false;
  while (i < bytes.length) {
    const start = i, first = bytes[i];
    const length = first < 0x80 ? 1 : first >= 0xc2 && first <= 0xdf ? 2
      : first >= 0xe0 && first <= 0xef ? 3 : first >= 0xf0 && first <= 0xf4 ? 4 : 0;
    const fail = (end: number): never => {
      throw new SourceError('Invalid UTF-8', {start, end, line, column});
    };
    if (!length) fail(i + 1);
    if (i + length > bytes.length) fail(bytes.length);
    for (let k = 1; k < length; k++) {
      const next = bytes[i + k];
      if (next < 0x80 || next > 0xbf) fail(i + k + 1);
    }
    const second = bytes[i + 1];
    if ((first === 0xe0 && second < 0xa0) || (first === 0xed && second > 0x9f)
      || (first === 0xf0 && second < 0x90) || (first === 0xf4 && second > 0x8f)) fail(i + length);
    i += length;
    if (first === 13) { line++; column = 0; previousCR = true; }
    else if (first === 10) { if (!previousCR) line++; column = 0; previousCR = false; }
    else { if (!(start === 0 && first === 0xef && second === 0xbb && bytes[start+2] === 0xbf)) column++; previousCR = false; }
  }
}
