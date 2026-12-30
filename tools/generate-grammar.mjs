#!/usr/bin/env node
/** Extract and lower the exact controlling EBNF in specification K.4. */
import { readFileSync, writeFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
const root = new URL('../', import.meta.url);
// K.4 is identical in the processing profile and language specification.
// The metadata identifies the two original documents used for Build 42.
// Check the extracted grammar against its own digest before generating.
const ebnf = readFileSync(new URL('specification/source-profile.ebnf',root),'utf8');
const tokens = ebnf.match(/"[^"\n]*"|::=|[A-Za-z][A-Za-z0-9-]*|[,;|[\]{}()]/g) ?? [];
if (tokens.join('').replace(/\s/g, '') !== ebnf.replace(/\s/g, '')) throw new Error('Unrecognised EBNF source');
let i = 0, serial = 0;
const rules = [], productions = [], lexical = new Set(['IDENT','NUMBER','TEXT','SCALAR','SYMBOL','EOF']);
const take = t => { if (tokens[i++] !== t) throw new Error(`Expected EBNF ${t} at ${i}`); };
const terminal = value => ({terminal: value});
function alternatives(stop) {
  const out = [sequence(stop)];
  while (tokens[i] === '|') { i++; out.push(sequence(stop)); }
  return out;
}
function sequence(stop) {
  const seq = [];
  while (i < tokens.length && tokens[i] !== stop && tokens[i] !== '|') {
    if (tokens[i] === ',') { i++; continue; }
    const token = tokens[i++];
    if (['[','{','('].includes(token)) {
      const end = {'[':']','{':'}','(':')'}[token];
      const inner = alternatives(end); take(end);
      const name = `$${++serial}`;
      if (token === '[' || token === '{') rules.push({name, symbols: []});
      for (const symbols of inner) {
        if (!symbols.length && token === '{') throw new Error('Nullable repeat');
        rules.push({name, symbols: token === '{' ? [...symbols, name] : symbols});
      }
      seq.push(name);
    } else if (token.startsWith('"')) seq.push(terminal(JSON.parse(token)));
    else if (lexical.has(token)) seq.push({category: token});
    else if (/^[A-Za-z][A-Za-z0-9-]*$/.test(token)) seq.push(token);
    else throw new Error('Unexpected EBNF token ' + token);
  }
  return seq;
}
while (i < tokens.length) {
  const name = tokens[i++]; take('::=');
  if (productions.includes(name)) throw new Error('Duplicate production ' + name);
  productions.push(name);
  for (const symbols of alternatives(';')) rules.push({name, symbols});
  take(';');
}
const defined = new Set(rules.map(r => r.name));
for (const r of rules) for (const symbol of r.symbols) if (typeof symbol === 'string' && !defined.has(symbol)) throw new Error('Undefined ' + symbol);
const hash = b => createHash('sha256').update(b).digest('hex');
if(hash(ebnf)!=='2bc06d33ac9103fee24ab8ce1bd62c2fddd43bc4e68a23d359769815ed3ed868') throw new Error('Grammar differs from the Build 42 profile');
const metadata = {profile:'0.32.1', clause:'K.4', specificationSha256:'63bdc0b202d475c1b4d31f2b1952107de85ac6363d17cf6ef32fbaceb9bc5c3f', authority:'0.32.4', authoritySha256:'b0f8dfff52ee45b5c0b5dfa441eadf65b20c31e54324b34a0d14a96cd0d7f6e0', grammarSha256:hash(ebnf), productions};
const result = `// Generated from the unmodified controlling specification by tools/generate-grammar.mjs.\nexport const GRAMMAR_METADATA = ${JSON.stringify(metadata,null,2)} as const;\nexport const GRAMMAR = ${JSON.stringify(rules)} as const;\n`;
const path = new URL('src/lib/pollyaxis/grammar-data.ts', root);
if (process.argv.includes('--check')) {
  if (readFileSync(path,'utf8') !== result) throw new Error('Generated grammar is stale');
} else writeFileSync(path,result);
console.log(JSON.stringify({productions:productions.length, rules:rules.length, path:fileURLToPath(path), ...metadata},null,2));
