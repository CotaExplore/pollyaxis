import {useEffect, useRef, useState} from 'react';
import type {AnalysisStation, LaboratoryResult} from '@/lib/laboratory/types';
import {Button} from './ui';

// In-memory editor state only, discarded when the page is unloaded.
const inputs=new Map<AnalysisStation,string>();
export function allowExample(station:AnalysisStation, next:string) {
  const current=inputs.get(station);
  return current===undefined || current===next || window.confirm('Replace the current '+station+' input with this example?');
}
export function useDraft(station:AnalysisStation, selected:string|undefined, initial:string):[string,(s:string)=>void] {
  const [input,setValue]=useState(()=>selected ?? inputs.get(station) ?? initial);
  useEffect(()=>{if(selected!==undefined) inputs.set(station,selected)},[station,selected]);
  return [input,(next:string)=>{inputs.set(station,next);setValue(next)}];
}
function download(name:string, text:string) {
  const url=URL.createObjectURL(new Blob([text],{type:'text/plain;charset=utf-8'}));
  const a=document.createElement('a');
  a.download=name; a.href=url; document.body.append(a); a.click(); a.remove();
  setTimeout(()=>URL.revokeObjectURL(url),30000);
}
type Props={station:AnalysisStation,input:string,format:'json'|'source',change:(s:string)=>void,result?:LaboratoryResult};
export function DraftFiles({station,input,format,change,result}:Props) {
  const picker=useRef<HTMLInputElement>(null);
  const [message,setMessage]=useState('');
  const latest=useRef(input); latest.current=input;
  const extension=format==='json'?'.json':'.plyx';
  const accept=station==='evidence'?'.json,.plyx,.pollyaxis':format==='json'?'.json':'.plyx,.pollyaxis';
  useEffect(()=>{setMessage('')},[input]);
  async function open(file:File) {
    if(!accept.split(',').some(s=>file.name.toLowerCase().endsWith(s))) {setMessage('Choose a file ending in '+accept+'.');return;}
    if(file.size>4000000) {setMessage('This file exceeds the editor limit.');return;}
    try {
      const text=new TextDecoder('utf-8',{fatal:true,ignoreBOM:true}).decode(await file.arrayBuffer());
      if(!picker.current || latest.current!==input) return;
      if(text.length>1000000 || text.includes('\u0000')) {setMessage('Choose a text file within the one million character limit.');return;}
      if(text!==input && !window.confirm('Replace the current '+station+' input with '+file.name+'?'))return;
      change(text);
    } catch {setMessage('Unable to read this file as UTF-8. The current input is unchanged.');}
  }

  return <div className="mt-3 grid gap-2">
    <div className="flex flex-wrap gap-2">
      <Button onClick={()=>download(station+extension,input)}>Save file</Button>
      <Button onClick={()=>picker.current?.click()}>Open file</Button>
      <input type="file" ref={picker} hidden accept={accept} onChange={e=>{const file=e.target.files?.[0]; e.target.value='';if(file)void open(file)}} />
      {result && <Button onClick={()=>download(station+'-result.json',JSON.stringify(result,null,2))}>Save result</Button>}
    </div>
    <p className="text-sm text-muted" role="status">{message}</p>
    <p className="text-sm text-muted">Use Save file to keep your work before reloading or closing this page. The laboratory does not save edits automatically.</p>
  </div>
}
