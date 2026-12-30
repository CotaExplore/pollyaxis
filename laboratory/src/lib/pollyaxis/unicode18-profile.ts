/** Admitted Unicode table interface. No host normalisation or filesystem dependency. */
export type Unicode18Tables = {
  version:'18.0.0'; start:(cp:number)=>boolean; continue:(cp:number)=>boolean;
  ignorable:(cp:number)=>boolean; category:(cp:number)=>string; nfc:(s:string)=>string;
  manifest:Readonly<Record<string,string>>;
  normalization?: {vectors:number; assertions:number};
  nfd?: (s:string)=>string;
};
export class MissingUnicode18Data extends Error {
  constructor(message='Pinned Unicode 18.0.0 release tables and validated manifest are required') {super(message);this.name='MissingUnicode18Data';}
}
export function requireUnicode18(t?:Unicode18Tables):Unicode18Tables {
 if(!t||t.version!=='18.0.0'||!t.manifest['UnicodeData.txt']||!t.manifest['DerivedCoreProperties.txt']||!t.manifest['DerivedNormalizationProps.txt']||!t.manifest['NormalizationTest.txt'])throw new MissingUnicode18Data();
 return t;
}
