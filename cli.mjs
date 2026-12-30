#!/usr/bin/env node
// Pollyaxis command-line front end. Run all source through the original
// engine and the standard execution interfaces. No network or shell used.
import { readFileSync, writeFileSync, statSync, realpathSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { extname, resolve } from 'node:path';
const version = 'Pollyaxis 0.32.4  |  engine build 42  |  source profile 0.32.1';
const suffix = '.plyx';
const help = `${version}

Get started
  pollyaxis new hello${suffix}
  pollyaxis check hello${suffix}
  pollyaxis run hello${suffix}

Commands
  new FILE            Create a short example without overwriting an existing file
  check FILE...       Prepare and check the complete programme without running its entry
  run FILE...         Execute the declared entry and print its returned value
  request FILE        Read a native execution request in JSON form
  session             Read the native session protocol on standard input
  --version           Show the language specification and engine build
  --help              Show this guide

Options for check and run
  --json              Print a machine-readable report
  --                  Treat remaining arguments as file paths
  -                   Read source bytes from standard input

Options for run
  --entry NAME        Select a specific admitted entry
  --args FILE         Read a JSON array of typed Pollyaxis arguments

Use any editor. Save UTF-8 source as ${suffix} or .pollyaxis. Quote paths with spaces.
Give all source files for one programme together. No file is run on opening.`;
const example = new URL('./examples/hello.plyx', import.meta.url);
let json = false;
class Usage extends Error {}
function reject(message) { throw new Usage(message); }
function safe(s) { return String(s).replace(/[\u0000-\u0008\u000b-\u001f\u007f-\u009f\u202a-\u202e\u2066-\u2069]/gu,c=>'\\u'+c.codePointAt(0).toString(16).padStart(4,'0')); }
function reportDiagnostic(d) {
  const where=d.primary, span=where?.span;
  const location=span ? `${where.source}:${span.line}:${span.column+1}: ` : '';
  console.error(safe(`${location}${d.code}  ${d.message}`));
}
function showValue(v) {
  switch(v.type) {
    case 'Integer': return v.decimal;
    case 'Rational': return v.numerator+'/'+v.denominator;
    case 'Text': case 'Boolean': return safe(v.value);
    case 'Bytes': return '0x'+v.hex;
    default: return JSON.stringify(v,null,2);
  }
}
function ensureName(name) {
  const ext=extname(name).toLowerCase();
  if (![suffix,'.pollyaxis'].includes(ext))
    reject(`Save ${name} as a ${suffix} or .pollyaxis file, or use - to pass UTF-8 source on standard input.`);
}
function read(name) {
  if (name==='-') return readFileSync(0);
  if (!statSync(name).isFile()) reject(`Expected a regular file at ${name}.`);
  return readFileSync(name);
}
async function main([cmd,...args]) {
  if (!cmd || ['--help','-h','help'].includes(cmd)) { console.log(help); return 0; }
  if (cmd==='--version'||cmd==='-v') {console.log(version);return 0;}
  if (cmd==='new') {
    if (args.length!==1 || !args[0] || args[0]==='-') reject(`Usage: pollyaxis new hello${suffix}`);
    const name=extname(args[0])?args[0]:args[0]+suffix;
    ensureName(name);
    writeFileSync(name,readFileSync(example),{flag:'wx'});
    console.log(safe(`Created ${name}`)); return 0;
  }
  if (cmd==='request'||cmd==='session') {
    if ((cmd==='request'&&(args.length!==1||args[0].startsWith('--')))||(cmd==='session'&&args.length))
      reject('Use pollyaxis request FILE.json or pollyaxis session.');
    process.argv=[process.execPath,process.argv[1],cmd==='session'?'--session':args[0]];
    const {runSourceCli}=await import('./tools/run-source.ts');
    await runSourceCli();return process.exitCode??0;
  }
  if (!['run','check'].includes(cmd)) reject('Unknown command. Type pollyaxis --help.');
  const names=[]; let entry, argsFile, positional=false;
  for (let i=0;i<args.length;i++) {
    const a=args[i];
    if (positional) names.push(a);
    else if (a==='--') positional=true;
    else if (a==='--json'&&!json) json=true;
    else if (a==='--entry' && cmd==='run' && entry===undefined) {
      entry=args[++i]; if(!entry) reject('Supply an entry name after --entry.');
    } else if (a==='--args' && cmd==='run' && argsFile===undefined) {
      argsFile=args[++i]; if(!argsFile) reject('Supply an argument file after --args.');
    } else if (a.startsWith('-')&&a!=='-') reject('Unknown or repeated option '+a+'. Type pollyaxis --help.');
    else names.push(a);
  }
  if (!names.length) reject(`Usage: pollyaxis ${cmd} hello${suffix}`);
  if (argsFile==='-'&&names.includes('-')) reject('Use standard input only once.');
  const seen=new Set();
  const inputs=names.map(name=>{
    if (name!=='-') ensureName(name);
    const real=name==='-'?'-':realpathSync(resolve(name));
    if (seen.has(real)) reject('Duplicate source file '+name+'.');
    seen.add(real);
    return {id:name==='-'?'<stdin>':name,source:read(name)};
  });
  const {parseStrictJson}=await import('./src/lib/pollyaxis/value-codec.ts');
  let callArgs=[];
  if(argsFile!==undefined){
    const bytes=read(argsFile);
    try { callArgs=parseStrictJson(new TextDecoder('utf-8',{fatal:true}).decode(bytes)); }
    catch(e) { reject('Invalid argument file. '+e.message); }
    if(!Array.isArray(callArgs)) reject('Expected an array of typed Pollyaxis arguments.');
  }
  const {prepareSourceExecution,createSourceExecutionSession,parseSourceExecutionRequest}=await import('./src/lib/pollyaxis/runner.ts');
  const {loadUnicode18}=await import('./src/lib/pollyaxis/unicode18.ts');
  const tables=loadUnicode18(fileURLToPath(new URL('./src/lib/pollyaxis/unicode18-data/',import.meta.url)));
  const p=await prepareSourceExecution(inputs,tables);
  const {profile,normativeSpecification,sourceDigests,interfaceDigests}=p;
  if(cmd==='check') {
    const exitCode={prepared:0,invalid:2,unresolved:3,'engine-failure':4}[p.status]??4;
    if(json) console.log(JSON.stringify({command:'check',status:p.status,exitCode,profile,normativeSpecification,sourceDigests,interfaceDigests,entries:p.entries.map(e=>e.name),diagnostics:p.diagnostics,capabilityGaps:p.capabilityGaps}));
    else {
      p.diagnostics.forEach(reportDiagnostic);
      for(const gap of p.capabilityGaps) console.error(safe(gap));
      if(!exitCode) console.log('Checked '+inputs.length+' source file'+(inputs.length>1?'s':'')+'.');
      else console.error('Check result: '+p.status);
    }
    return exitCode;
  }
  const request=parseSourceExecutionRequest({id:'pollyaxis-run',profile,normativeSpecification,sourceDigests,interfaceDigests,arguments:callArgs,...(entry?{entry}:{})});
  const session=createSourceExecutionSession(p);
  try {
    const outcome=await session.run(request);
    if(json) console.log(JSON.stringify(outcome));
    else {
      const reported=new Set();
      for(const d of [...p.diagnostics,...outcome.diagnostics]) {
        const key=JSON.stringify([d.primary,d.code,d.message]);
        if(!reported.has(key)){ reportDiagnostic(d); reported.add(key); }
      }
      if(outcome.status==='completed') {
        if(outcome.value!==undefined) console.log(showValue(outcome.value));
        else if(outcome.completion==='library') console.log('Checked as a library. No entry declared.');
        else console.log('Completed.');
      } else {
        console.error(safe(outcome.status+(outcome.reason?' — '+outcome.reason:'')));
        if(outcome.status==='continuing') console.error('This observation requires an ongoing interaction. Use pollyaxis session.');
      }
    }
    return outcome.status==='continuing'?3:(outcome.exitCode??4);
  } finally { session.close(); }
}
try {process.exitCode=await main(process.argv.slice(2));}
catch(err) {
  const expected=err instanceof Usage||['EEXIST','EISDIR','EACCES','ENOTDIR','ENOENT','EPERM','ENAMETOOLONG','ELOOP','EROFS'].includes(err?.code)||['SourceError','WireCodecError'].includes(err?.constructor?.name);
  const exitCode=expected?2:4;
  const message=err.code==='EEXIST'?'File already exists. Choose another name.':String(err.message||err);
  if(json) console.log(JSON.stringify({status:expected?'invalid':'engine-failure',reason:message,exitCode}));
  else console.error('Pollyaxis: '+safe(message));
  process.exitCode=exitCode;
}
