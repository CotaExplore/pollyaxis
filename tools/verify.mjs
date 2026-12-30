import {spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {fileURLToPath} from 'node:url'
import {resolve} from 'node:path'
const root=fileURLToPath(new URL('../',import.meta.url))
function check(args,expected,exit=0,cwd=root) {
  const r=spawnSync(process.execPath,args,{cwd,encoding:'utf8'})
  assert.equal(r.status,exit,r.error?.message || r.stderr || r.stdout)
  const output=(r.stdout+r.stderr).trim()
  if(typeof expected==='string') assert.equal(output,expected)
  else assert.match(output,expected)
  console.log('OK',args.join(' '))
}
check(['tools/generate-grammar.mjs','--check'],/0\.32\.4/)
check(['cli.mjs','--version'],/0\.32\.4.*42.*0\.32\.1/)
check(['cli.mjs','run','examples/hello.plyx'],'Hello, Pollyaxis!')
check(['cli.mjs','run','examples/twice.plyx'],'42')
check(['cli.mjs','check','examples/exchange.plyx'],/Checked 1 source file/)
check(['cli.mjs','check','examples/partial.plyx'],/E_MATH_REFUTED/,2)
const rows=['a=0  b=2  c=2  d=0  diagonal=0','a=1  b=1  c=1  d=1  diagonal=2','a=2  b=0  c=0  d=2  diagonal=4']
for(const [name,answers] of [['rows',rows],['four',[rows[2]]],['odd',[]]]) {
  check(['query.mjs','scan-'+name+'.json'],['complete',...answers].join('\n'),0,resolve(root,'examples'))
}
