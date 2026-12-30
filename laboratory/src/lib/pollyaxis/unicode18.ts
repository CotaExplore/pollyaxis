import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { join } from 'node:path';
import { canonicalNormalizer } from './normalization.ts';
import { MissingUnicode18Data, type Unicode18Tables } from './unicode18-profile.ts';
export { MissingUnicode18Data, requireUnicode18 } from './unicode18-profile.ts';
export type { Unicode18Tables } from './unicode18-profile.ts';
function parseProperty(text:string,name:string):[number,number][] {
 const out:[number,number][]=[];
 for(const line of text.split(/\r?\n/)){
  const m=/^([0-9A-F]+)(?:\.\.([0-9A-F]+))?\s*;\s*([A-Za-z_]+)/.exec(line);
  if(m&&m[3]===name)out.push([parseInt(m[1],16),parseInt(m[2]||m[1],16)]);
 }
 return out.sort((a,b)=>a[0]-b[0]);
}
function contains(ranges:[number,number][],cp:number):boolean{
 let lo=0,hi=ranges.length-1;
 while(lo<=hi){const m=(lo+hi)>>1;const [a,b]=ranges[m];if(cp<a)hi=m-1;else if(cp>b)lo=m+1;else return true;}return false;
}
export function loadUnicode18(directory:string):Unicode18Tables & {nfd:(s:string)=>string} {
 const read=(name:string)=>{try{return readFileSync(join(directory,name));}catch(error){throw new MissingUnicode18Data('Pinned Unicode input unavailable: '+name+' ('+(error as Error).message+')');}};
 let manifest:{version:string;files:Record<string,{sha256:string;bytes:number}>};
 try{manifest=JSON.parse(read('manifest.json').toString('utf8'));}catch(error){if(error instanceof MissingUnicode18Data)throw error;throw new MissingUnicode18Data('Invalid pinned Unicode manifest');}
 if(!manifest||typeof manifest.files!=='object'||manifest.files===null)throw new MissingUnicode18Data('Invalid pinned Unicode manifest');
 if(manifest.version!=='18.0.0')throw new MissingUnicode18Data('Wrong Unicode release');
 const contents:Record<string,string>={},hashes:Record<string,string>={};
 for(const name of ['UnicodeData.txt','DerivedCoreProperties.txt','DerivedNormalizationProps.txt','NormalizationTest.txt','ReadMe.txt']){
  const b=read(name);const h=createHash('sha256').update(b).digest('hex');
  if(manifest.files[name]?.sha256!==h||manifest.files[name]?.bytes!==b.length)throw new MissingUnicode18Data('Unicode integrity failure: '+name);
  hashes[name]=h;contents[name]=b.toString('utf8');
 }
 if(!contents['ReadMe.txt'].includes('version 18.0.0')||!contents['DerivedCoreProperties.txt'].includes('DerivedCoreProperties-18.0.0')||!contents['DerivedNormalizationProps.txt'].includes('DerivedNormalizationProps-18.0.0'))throw new MissingUnicode18Data('Unicode release mismatch');
 const starts=parseProperty(contents['DerivedCoreProperties.txt'],'XID_Start');
 const continues=parseProperty(contents['DerivedCoreProperties.txt'],'XID_Continue');
 const ignorables=parseProperty(contents['DerivedCoreProperties.txt'],'Default_Ignorable_Code_Point');
 const categories=new Map<number,string>();let first=-1,firstCategory='';
 const combiningClass=new Map<number,number>(), decomposition=new Map<number,number[]>();
 const excluded=parseProperty(contents['DerivedNormalizationProps.txt'],'Full_Composition_Exclusion');
 const composition=new Map<string,number>();
 for(const line of contents['UnicodeData.txt'].split(/\r?\n/)){
  if(!line)continue;const f=line.split(';');
  if(f.length!==15)throw new MissingUnicode18Data('Malformed UnicodeData row');
  const cp=parseInt(f[0],16);
  if(f[1].endsWith(', First>')){first=cp;firstCategory=f[2];continue;}
  if(f[1].endsWith(', Last>')&&first>=0){for(let x=first;x<=cp;x++)categories.set(x,firstCategory);first=-1;continue;}
  categories.set(cp,f[2]);
  if(Number(f[3]))combiningClass.set(cp,Number(f[3]));
  if(f[5]&&!f[5].startsWith('<'))decomposition.set(cp,f[5].split(' ').map(x=>parseInt(x,16)));
 }
 if(first!==-1)throw new MissingUnicode18Data('Unclosed UnicodeData range');
 for(const [cp,parts] of decomposition)if(parts.length===2&&!contains(excluded,cp))composition.set(parts.join(','),cp);
 const normalizer=canonicalNormalizer({combiningClass,decomposition,composition});
 // Validate the canonical forms against all five columns, not only c1 -> c2.
 const normalization=verifyCanonicalNormalization(contents['NormalizationTest.txt'],normalizer);
 return {version:'18.0.0',start:cp=>contains(starts,cp),continue:cp=>contains(continues,cp),ignorable:cp=>contains(ignorables,cp),category:cp=>categories.get(cp)||'Cn',nfc:normalizer.nfc,nfd:normalizer.nfd,manifest:Object.freeze(hashes),normalization};
}

export function verifyCanonicalNormalization(vectors:string, normalizer:{nfc:(s:string)=>string;nfd:(s:string)=>string}):{vectors:number;assertions:number} {
 if(!vectors.includes('NormalizationTest-18.0.0'))throw new MissingUnicode18Data('Wrong normalization test release');
 let checked=0, assertions=0;
 const decode=(s:string)=>s.trim().split(/\s+/).filter(Boolean).map(h=>String.fromCodePoint(parseInt(h,16))).join('');
 for(const line of vectors.split(/\r?\n/)){
  const content=line.split('#')[0].trim();if(!content||content.startsWith('@'))continue;
  const fields=content.split(';');if(fields.length<5)throw new MissingUnicode18Data('Malformed normalization vector');
  const c=fields.slice(0,5).map(decode);checked++;
  for(let i=0;i<5;i++){
   if(normalizer.nfc(c[i])!==c[i<3?1:3])throw new MissingUnicode18Data(`Pinned NFC mismatch at vector ${checked}, column ${i+1}`);
   if(normalizer.nfd(c[i])!==c[i<3?2:4])throw new MissingUnicode18Data(`Pinned NFD mismatch at vector ${checked}, column ${i+1}`);
   assertions+=2;
  }
 }
 if(checked<1000)throw new MissingUnicode18Data('Insufficient normalization vectors');
 return {vectors:checked,assertions};
}
