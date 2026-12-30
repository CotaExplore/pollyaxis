/** Pinned Unicode 17 tables must be explicitly installed and verified. */
export type Unicode17Tables = {
  version: '17.0.0';
  start: (codePoint: number) => boolean;
  continue: (codePoint: number) => boolean;
  ignorable: (codePoint: number) => boolean;
  category: (codePoint: number) => string;
  nfc: (input: string) => string;
  manifest: Readonly<Record<string, string>>;
};
export class MissingUnicode17Data extends Error {
  constructor() { super('Pinned Unicode 17.0.0 release tables and validated manifest are required'); this.name='MissingUnicode17Data'; }
}
export function requireUnicode17(tables?: Unicode17Tables): Unicode17Tables {
  if (!tables || tables.version !== '17.0.0' || !tables.manifest['UnicodeData.txt'] ||
      !tables.manifest['DerivedCoreProperties.txt'] || !tables.manifest['DerivedNormalizationProps.txt']) {
    throw new MissingUnicode17Data();
  }
  return tables;
}
