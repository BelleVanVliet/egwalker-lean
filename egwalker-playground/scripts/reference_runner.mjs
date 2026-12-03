#!/usr/bin/env node
/** Run the authors' actual TypeScript reference code against normalized events.
 *
 * The source repository must first be cloned and compiled into JS. This runner
 * does not contain a reimplementation of Eg-walker: it calls pushOp and
 * checkoutSimpleString from the reference implementation itself.
 */
import fs from 'node:fs';
import path from 'node:path';
import {pathToFileURL} from 'node:url';

const [inputPath, outputPath, checkoutDir] = process.argv.slice(2);
if (!inputPath || !outputPath || !checkoutDir) {
  console.error('Usage: node validation/reference_runner.mjs normalized.json reference.txt path/to/eg-walker-reference');
  process.exit(2);
}
const candidates = [
  'dist/index.js', 'dist/src/index.js', 'src/index.js', 'lib/index.js', 'index.js'
];
let api = null;
for (const rel of candidates) {
  const target = path.resolve(checkoutDir, rel);
  if (!fs.existsSync(target)) continue;
  try {
    api = await import(pathToFileURL(target).href);
    if (api.createOpLog && api.pushOp && api.checkoutSimpleString) break;
    api = null;
  } catch (e) {
    console.error(`Cannot load ${target}: ${e.message}`);
  }
}
if (!api) {
  console.error('Reference JS entrypoint not found. Clone and compile the official repository first.');
  process.exit(2);
}
const data = JSON.parse(fs.readFileSync(inputPath, 'utf8'));
if (data.format !== 'egwalker-lean-v1' || !Array.isArray(data.events)) {
  throw new Error('Normalized input is missing its schema marker/events');
}
const oplog = api.createOpLog();
const id = e => [`replica-${String(e.replica).padStart(8,'0')}`, e.seq];
for (const event of data.events) {
  const type = event.type === 'insert' ? 'ins' : 'del';
  if (type === 'ins') {
    api.pushOp(oplog, id(event.id), event.parents.map(id), type, event.position, event.value);
  } else if (type === 'del') {
    api.pushOp(oplog, id(event.id), event.parents.map(id), type, event.position);
  } else {
    throw new Error(`Unknown event type ${event.type}`);
  }
}
const result = api.checkoutSimpleString(oplog);
if (typeof result !== 'string') throw new Error('Reference did not return a string');
fs.mkdirSync(path.dirname(outputPath), {recursive:true});
fs.writeFileSync(outputPath, result, 'utf8');
console.log(`Reference replay: ${data.events.length} operations, ${Array.from(result).length} characters written to ${outputPath}`);
