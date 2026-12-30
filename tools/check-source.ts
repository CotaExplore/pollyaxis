#!/usr/bin/env node
/** Source and optional static checking. This command does not execute a Pollyaxis entry. */
import {readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {loadUnicode18} from '../src/lib/pollyaxis/unicode18.ts';
import {processProgramme} from '../src/lib/pollyaxis/static-checker.ts';
import {processMathematics} from '../src/lib/pollyaxis/mathematics.ts';
import {standardInterfaces} from '../src/lib/pollyaxis/interfaces.ts';
import {POLLYAXIS_PROFILE} from '../src/lib/pollyaxis/source.ts';
import {processSource} from '../src/lib/pollyaxis/source-pipeline.ts';
const args=process.argv.slice(2);
const paths=args.filter(x=>!x.startsWith('--'));
const path=paths[0];
const staticMode=args.includes('--static');const mathMode=args.includes('--math');
if(!paths.length||(!staticMode&&!mathMode&&paths.length!==1)|| (staticMode&&mathMode)||paths.filter(p=>p==='-').length>1||args.includes('--standard-interfaces')&&!staticMode&&!mathMode||args.some(x=>x.startsWith('--')&&!['--pretty','--no-recover','--static','--math','--standard-interfaces'].includes(x))){console.error('Usage: node --experimental-strip-types tools/check-source.ts SOURCE_FILE... [--static|--math --standard-interfaces] [--pretty] [--no-recover]');process.exit(2);}
try{
 const inputs=paths.map(path=>({id:path,source:path==='-'?readFileSync(0):readFileSync(resolve(path))}));
 const bytes=inputs[0].source;
 const tables=loadUnicode18(fileURLToPath(new URL('../src/lib/pollyaxis/unicode18-data/',import.meta.url)));
 const options={recover:!args.includes('--no-recover'),confusablesDirectory:fileURLToPath(new URL('../src/lib/pollyaxis/unicode18-data/',import.meta.url))};
 if(mathMode){const result=await processMathematics(inputs,tables,args.includes('--standard-interfaces')?standardInterfaces():{modules:[]},options);console.log(JSON.stringify(result,null,args.includes('--pretty')?2:undefined));process.exitCode=({checked:0,invalid:2,unresolved:3,'engine-failure':4} as const)[result.status];}
 else if(staticMode){const result=await processProgramme(inputs,tables,args.includes('--standard-interfaces')?standardInterfaces():{modules:[]},options);console.log(JSON.stringify(result,null,args.includes('--pretty')?2:undefined));process.exitCode=({checked:0,invalid:2,unresolved:3,'engine-failure':4} as const)[result.status];}
 else {const result=await processSource(path,bytes,tables,{recover:!args.includes('--no-recover'),confusablesDirectory:fileURLToPath(new URL('../src/lib/pollyaxis/unicode18-data/',import.meta.url))});
 console.log(JSON.stringify(result,null,args.includes('--pretty')?2:undefined));
 process.exitCode=({'valid-source':0,'invalid-source':2,'unresolved':3,'engine-failure':4} as const)[result.status];
 }
}catch(error){console.error(JSON.stringify({profile:POLLYAXIS_PROFILE,status:'engine-failure',message:(error as Error).message}));process.exitCode=4;}
