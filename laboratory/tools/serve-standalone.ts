#!/usr/bin/env node
import { createServer } from 'node:http';
import { readFileSync } from 'node:fs';
import { parseStrictJson } from '../src/lib/pollyaxis/value-codec.ts';
import { requestEncodingError, validateCancellation, validateLaboratoryRequest } from '../src/lib/laboratory/request.ts';
import { cancelLaboratoryWorker, runLaboratoryWorker } from '../src/lib/laboratory/worker-host.server.ts';

const port = Number(process.env.POLLYAXIS_PORT ?? '8765');
if (!Number.isInteger(port) || port < 1024 || port > 65535) throw new Error('Invalid local laboratory port');
const host = `127.0.0.1:${port}`;
const origin = `http://${host}`;
const page = readFileSync(new URL('../Laboratory.html', import.meta.url));
const server = createServer(async (req, res) => {
  res.setHeader('Cache-Control', 'no-store');
  res.setHeader('X-Content-Type-Options', 'nosniff');
  res.setHeader('Content-Security-Policy', "default-src 'self'; script-src 'self' 'unsafe-inline'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; font-src 'self' data:; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'");
  if (req.headers.host !== host) { res.writeHead(403); res.end('Invalid local host'); return; }
  if (req.method === 'GET' && req.url === '/') { res.writeHead(200, {'Content-Type': 'text/html; charset=utf-8'}); res.end(page); return; }
  if (req.method !== 'POST' || !['/api/laboratory/run','/api/laboratory/cancel'].includes(req.url ?? '')) { res.writeHead(404); res.end('Unknown laboratory endpoint'); return; }
  if (req.headers.origin !== origin || req.headers['content-type'] !== 'application/json') { res.writeHead(403); res.end('Invalid local request origin or content type'); return; }
  try {
    const chunks: Buffer[] = []; let size = 0;
    for await (const chunk of req) {
      const bytes = Buffer.from(chunk); size += bytes.length;
      if (size > 8_000_000) { res.writeHead(413); res.end('Request too large'); return; }
      chunks.push(bytes);
    }
    const bytes = Buffer.concat(chunks);
    const encodingError = requestEncodingError(bytes);
    if (encodingError) {
      res.writeHead(400, {'Content-Type': 'application/json; charset=utf-8'});
      res.end(JSON.stringify(encodingError));
      return;
    }
    const data = parseStrictJson(new TextDecoder('utf-8', {fatal: true}).decode(bytes), {
      allowNonScalarValues: req.url === '/api/laboratory/run',
    });
    const report = req.url === '/api/laboratory/run' ? await runLaboratoryWorker(validateLaboratoryRequest(data)) : cancelLaboratoryWorker(validateCancellation(data).id);
    res.writeHead(200, {'Content-Type': 'application/json; charset=utf-8'}); res.end(report);
  } catch (error) { res.writeHead(400, {'Content-Type': 'text/plain; charset=utf-8'}); res.end(error instanceof Error ? error.message : 'Invalid request'); }
});
server.listen(port, '127.0.0.1', () => console.log(`Pollyaxis laboratory: ${origin}/`));
