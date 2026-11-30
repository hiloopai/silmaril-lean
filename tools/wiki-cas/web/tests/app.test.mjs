// node --test for www/app.js: discovery budgets, the upgrade assertion and the checker worker.
//
// app.js is loaded into a vm context with a mocked fetch (and, for the worker, a mocked Worker);
// block authentication runs in the real wiki_web.wasm: `$WIKI_WEB_WASM`, or the release build
// web/build-wasm.sh writes under `$CARGO_TARGET_DIR` (default tools/wiki-cas/target). web/test.sh
// builds it and runs this file.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import vm from 'node:vm';
import { fileURLToPath } from 'node:url';

const here = path.dirname(fileURLToPath(import.meta.url));
const ws = path.resolve(here, '../..');
const source = fs.readFileSync(path.join(here, '../www/app.js'), 'utf8');
const wasmPath = process.env.WIKI_WEB_WASM
  || path.join(process.env.CARGO_TARGET_DIR || path.join(ws, 'target'), 'wasm32-unknown-unknown/release/wiki_web.wasm');

// A raw block and a DRISL block {"child": <its CID>}; tests/native.rs checks these vectors.
const CHILD = 'bafkr4iglvowchmk3mqjfeefofoerumhlti5rqjeb7dadjswwlslznclkjm';
const CHILD_BYTES = Buffer.from('7031302077656220646973636f76657279206368696c64', 'hex');
const PARENT = 'bafyr4idcytkd7x3pqp3evl76tijzkeuuk4rla3qieh63kx3znrqn4dql2e';
const PARENT_BYTES = Buffer.from('a1656368696c64d82a58250001551e20cbabac23b15b64125210ae2b891a30eb9a3b182481f8c034cad65c9796896a4b', 'hex');
// A well-formed DRISL CID that does not name PARENT_BYTES.
const IMPOSTOR = 'bafyr4ifa5izkuzyu5wcmtncern3rzhquaceg6kngjul7fjkibvxsqw7t7i';

// Raw CIDs for blocks discovery never decodes (only DRISL blocks link).
const rawCid = (i) => `bafkr4i${'a'.repeat(52 - String(i).length)}${String(i).replace(/[0-9]/g, (d) => 'abcdefghij'[d])}`;

// app.js in a fresh context. `route(url, init)` answers its fetches; the page's own startup
// fetch (wiki_web.wasm) never resolves, so nothing else runs.
function load(route, extra = {}) {
  const requests = [];
  const fetch = (url, init) => {
    if (url === 'wiki_web.wasm') return new Promise(() => {});
    requests.push(String(url));
    return Promise.resolve(route(String(url), init));
  };
  const context = vm.createContext({
    window: {}, fetch, console, TextEncoder, TextDecoder, WebAssembly, performance, atob,
    setTimeout, clearTimeout, AbortController, Response, ReadableStream, Blob, URL,
    URLSearchParams, location: { search: '' }, ...extra,
  });
  vm.runInContext(source, context, { filename: 'app.js' });
  const app = vm.runInContext('({ WikiWeb, fetchAll, seeds, summarize, ANCHORS,'
    + ' reexecute: typeof reexecute === "function" ? reexecute : undefined,'
    + ' capMemory: typeof capMemory === "function" ? capMemory : undefined })', context);
  return { app, requests };
}

let webExports;
async function web(app) {
  if (!webExports) {
    assert.ok(fs.existsSync(wasmPath), `no ${wasmPath}: run web/build-wasm.sh or set WIKI_WEB_WASM`);
    webExports = (await WebAssembly.instantiate(fs.readFileSync(wasmPath), {})).instance.exports;
  }
  return new app.WikiWeb(webExports);
}

const blockPath = (cid) => `blocks/${cid}`;
const served = (map) => (url) => {
  for (const [cid, bytes] of Object.entries(map)) if (url === blockPath(cid)) return new Response(bytes);
  return new Response('missing', { status: 404 });
};
// Arrays built in the vm context have its prototypes; rebuild them here for deepEqual.
const faults = (result) => Array.from(result.failures || [], (f) => f.fault);

test('discovery follows the links of an authenticated block (control)', async () => {
  const { app, requests } = load(served({ [PARENT]: PARENT_BYTES, [CHILD]: CHILD_BYTES }));
  const result = await app.fetchAll(await web(app), [PARENT]);
  assert.deepEqual(requests, [blockPath(PARENT), blockPath(CHILD)]);
  assert.equal(result.blocks.size, 2);
});

test('discovery does not request a child from a parent whose bytes do not authenticate', async () => {
  const { app, requests } = load(served({ [IMPOSTOR]: PARENT_BYTES, [CHILD]: CHILD_BYTES }));
  const result = await app.fetchAll(await web(app), [IMPOSTOR]);
  assert.deepEqual(requests, [blockPath(IMPOSTOR)], 'only the unauthenticated parent is requested');
  // Its bytes still go to wiki_web.wasm, which reports them as a typed `corrupt` block.
  assert.ok(result.blocks.has(IMPOSTOR));
  assert.ok(faults(result).includes('unauthenticated'), JSON.stringify(result.failures));
});

// A body of `total` bytes in `chunk`-byte pieces that counts what was pulled and cancelled.
function streamed(total, chunk, headers = {}) {
  const stats = { pulled: 0, cancelled: false };
  const body = new ReadableStream({
    pull(controller) {
      if (stats.pulled >= total) { controller.close(); return; }
      const n = Math.min(chunk, total - stats.pulled);
      stats.pulled += n;
      controller.enqueue(new Uint8Array(n));
    },
    cancel() { stats.cancelled = true; },
  }, { highWaterMark: 0 });
  return { response: new Response(body, { headers }), stats };
}

test('a block over the per-block limit is aborted with a typed failure, not buffered', async () => {
  const big = streamed(8 << 20, 64 << 10);
  const { app } = load((url) => (url === blockPath(rawCid(1)) ? big.response : new Response('', { status: 404 })));
  const result = await app.fetchAll(await web(app), [rawCid(1)], { maxBlockBytes: 1 << 20 });
  assert.ok(!result.blocks.has(rawCid(1)));
  assert.deepEqual(Array.from(result.failures, (f) => [f.cid, f.fault]), [[rawCid(1), 'blockTooLarge']]);
  assert.ok(big.stats.pulled <= (1 << 20) + (128 << 10), `pulled ${big.stats.pulled} bytes`);
  assert.ok(big.stats.cancelled, 'the read is cancelled');
});

test('a declared Content-Length over the per-block limit is refused before reading', async () => {
  const big = streamed(8 << 20, 64 << 10, { 'content-length': String(8 << 20) });
  const { app } = load(() => big.response);
  const result = await app.fetchAll(await web(app), [rawCid(1)], { maxBlockBytes: 1 << 20 });
  assert.deepEqual(faults(result), ['blockTooLarge']);
  assert.ok(big.stats.pulled <= 64 << 10, `pulled ${big.stats.pulled} bytes`);
});

test('discovery stops at the aggregate byte limit', async () => {
  const cids = [1, 2, 3, 4, 5].map(rawCid);
  const { app } = load(() => new Response(new Uint8Array(300 << 10)));
  const result = await app.fetchAll(await web(app), cids, { maxTotalBytes: 1 << 20, maxConcurrent: 1 });
  let kept = 0;
  for (const bytes of result.blocks.values()) kept += bytes.length;
  assert.ok(kept <= 1 << 20, `kept ${kept} bytes`);
  assert.equal(result.blocks.size, 3);
  assert.ok(faults(result).includes('aggregateBytes'), JSON.stringify(result.failures));
});

test('discovery stops at the object limit', async () => {
  const cids = Array.from({ length: 50 }, (_, i) => rawCid(i));
  const { app, requests } = load(() => new Response(new Uint8Array(1)));
  const result = await app.fetchAll(await web(app), cids, { maxObjects: 10 });
  assert.equal(requests.length, 10);
  assert.ok(faults(result).includes('objectLimit'), JSON.stringify(result.failures));
});

test('evidence.json is a bounded hint set', async () => {
  const hints = Array.from({ length: 5000 }, (_, i) => rawCid(i));
  const { app } = load((url) => (url === 'evidence.json'
    ? new Response(JSON.stringify({ hints })) : new Response('', { status: 404 })));
  const seeded = await app.seeds({ maxHints: 100 });
  assert.equal(seeded.hinted, 100);
  const huge = streamed(64 << 20, 64 << 10);
  const second = load((url) => (url === 'evidence.json' ? huge.response : new Response('', { status: 404 })));
  const capped = await second.app.seeds({ maxEvidenceBytes: 1 << 20 });
  assert.equal(capped.hinted, 0);
  assert.ok(huge.stats.pulled <= (1 << 20) + (128 << 10), `pulled ${huge.stats.pulled} bytes`);
});

test('discovery keeps at most maxConcurrent fetches in flight', async () => {
  let inFlight = 0, peak = 0;
  const cids = Array.from({ length: 20 }, (_, i) => rawCid(i));
  const { app, requests } = load(() => {
    inFlight++; peak = Math.max(peak, inFlight);
    return new Promise((resolve) => setTimeout(() => { inFlight--; resolve(new Response(new Uint8Array(4))); }, 5));
  });
  const result = await app.fetchAll(await web(app), cids, { maxConcurrent: 3 });
  assert.equal(requests.length, 20);
  assert.equal(result.blocks.size, 20);
  assert.ok(peak <= 3, `peak ${peak} concurrent fetches`);
});

// A verified report with one signed rejected check and one upgrade case for it.
function upgradeCase(candidateRun, currentOutcome = 'rejected') {
  const report = {
    verified: true, failures: [], blocks: { supplied: 3, verified: 3, failures: [] },
    roots: [{ label: 'r', walk: { complete: true, blocks: 3 }, replay: { ok: true, admitted: [], rejected: [1], notAdmitted: [] } }],
    requests: [{ index: 0, kind: 'signed' }, { index: 1, kind: 'upgrade', role: 'current' }, { index: 2, kind: 'upgrade', role: 'candidate' }],
    upgrades: [{ upgrade: 'u', cases: [{ witness: 'w', recorded: 0, inCorpus: true, current: 1, candidate: 2 }] }],
    transitions: [{ decision: 'd', upgrade: 'installed', generation: 0, outcome: 'accepted', successorRoots: ['r'], authorized: true }],
  };
  const runs = [
    { index: 0, kind: 'signed', compare: { agrees: true, outcome: 'rejected', unsigned: false, signed: { check: 'c', judgment: 'j' } } },
    { index: 1, kind: 'upgrade', role: 'current', compare: { agrees: null, outcome: currentOutcome } },
    { index: 2, kind: 'upgrade', role: 'candidate', ...candidateRun },
  ];
  return [report, runs];
}

test('the refused upgrade is demonstrated only by recorded/current rejected and candidate accepted', () => {
  const { app } = load(() => new Response('', { status: 404 }));
  const ok = app.summarize(...upgradeCase({ compare: { agrees: null, outcome: 'accepted' } }));
  assert.equal(ok.upgrade.status, 'demonstrated');
  assert.equal(ok.verified, true);
  const same = app.summarize(...upgradeCase({ compare: { agrees: null, outcome: 'accepted' } }, 'accepted'));
  assert.equal(same.upgrade.status, 'not-demonstrated');
  assert.equal(same.verified, false);
});

test('signed checks agreeing but the candidate returning no verdict is NOT verified', () => {
  const { app } = load(() => new Response('', { status: 404 }));
  for (const candidate of [{ error: { kind: 'timeout', display: 'no verdict' } },
    { compare: { agrees: false, error: { kind: 'response', display: 'bad' } } }, {}]) {
    const summary = app.summarize(...upgradeCase(candidate));
    assert.equal(summary.reexecutionsAgreeing, summary.reexecutions);
    assert.equal(summary.verified, false, JSON.stringify(candidate));
    assert.ok(summary.upgrade, 'the summary has an upgrade status');
    assert.equal(summary.upgrade.status, 'not-demonstrated');
    assert.equal(summary.upgrade.cases[0].refused, false);
  }
  const [report, runs] = upgradeCase({ compare: { agrees: null, outcome: 'accepted' } });
  report.upgrades = [];
  const none = app.summarize(report, runs);
  assert.equal(none.upgrade.status, 'not-demonstrated');
  assert.equal(none.verified, false);
});

test('a re-execution that outlives its time limit is terminated and has no verdict', async () => {
  const workers = [];
  class Worker {
    constructor(url) { this.url = url; this.terminated = false; workers.push(this); }
    postMessage() { /* never answers */ }
    terminate() { this.terminated = true; }
  }
  const { app } = load(() => new Response('', { status: 404 }), { Worker });
  assert.equal(typeof app.reexecute, 'function');
  const module = new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0]);
  await assert.rejects(app.reexecute(module, '', { timeLimitMs: 50 }), (error) => error.kind === 'timeout');
  assert.equal(workers.length, 1);
  assert.ok(workers[0].terminated);
});

test('capMemory bounds a module memory that declares no maximum', async () => {
  const { app } = load(() => new Response('', { status: 404 }));
  assert.equal(typeof app.capMemory, 'function');
  // (module (memory 1) (export "memory" (memory 0)))
  const module = new Uint8Array([0, 97, 115, 109, 1, 0, 0, 0, 5, 3, 1, 0, 1,
    7, 10, 1, 6, 109, 101, 109, 111, 114, 121, 2, 0]);
  const capped = app.capMemory(module, 2);
  const { instance } = await WebAssembly.instantiate(capped, {});
  instance.exports.memory.grow(1);
  assert.throws(() => instance.exports.memory.grow(1));
  assert.throws(() => app.capMemory(module, 0), (error) => error.kind === 'memory');
});

test('the overall verdict needs every pinned transition backed by a verified signed decision', () => {
  const { app } = load(() => new Response('', { status: 404 }));
  const [report, runs] = upgradeCase({ compare: { agrees: null, outcome: 'accepted' } });
  const ok = app.summarize(report, runs);
  assert.equal(ok.transition.status, 'authorized');
  assert.deepEqual(Array.from(ok.transition.backs), ['r']);
  for (const transitions of [[], undefined, [{ ...report.transitions[0], authorized: false, error: { kind: 'transitionSignature', display: 'bad' } }]]) {
    const summary = app.summarize({ ...report, transitions }, runs);
    assert.equal(summary.transition.status, 'not-authorized', JSON.stringify(transitions));
    assert.equal(summary.verified, false);
  }
  // A refused upgrade that a verified decision nonetheless authorizes is no refusal.
  const authorized = app.summarize({ ...report, transitions: [...report.transitions, { decision: 'd2', upgrade: 'u', authorized: true, successorRoots: [] }] }, runs);
  assert.equal(authorized.upgrade.cases[0].authorizedBySignedDecision, true);
  assert.equal(authorized.upgrade.status, 'not-demonstrated');
  assert.equal(authorized.verified, false);
});

test('an exact replay counts as signed only with a verified judgment for that record', () => {
  const { app } = load(() => new Response('', { status: 404 }));
  const [report, runs] = upgradeCase({ compare: { agrees: null, outcome: 'accepted' } });
  assert.equal(app.summarize(report, runs).verified, true, 'control: a verified judgment signs it');
  // wiki_web.wasm found no verified judgment: the request is unsigned and its replay rebuilds the
  // recorded check without being a signed match.
  const unsigned = structuredClone(runs);
  unsigned[0] = { index: 0, kind: 'unsigned',
    compare: { agrees: false, outcome: 'rejected', unsigned: true, signed: null, recorded: { check: 'c', checkAgrees: true, outcomeAgrees: true } } };
  const reportUnsigned = structuredClone(report);
  reportUnsigned.requests[0].kind = 'unsigned';
  const summary = app.summarize(reportUnsigned, unsigned);
  assert.equal(summary.unsignedReplays, 1);
  assert.equal(summary.reexecutions, 0);
  assert.equal(summary.upgrade.status, 'not-demonstrated', 'an unsigned recorded check demonstrates no refusal');
  assert.equal(summary.verified, false);
  // A "signed" run whose comparison names no verified judgment is not a signed match either.
  for (const compare of [{ agrees: true, outcome: 'rejected' }, { agrees: true, outcome: 'rejected', unsigned: false, signed: null },
    { agrees: true, outcome: 'rejected', unsigned: true, signed: { judgment: 'j' } }]) {
    const forged = structuredClone(runs);
    forged[0] = { index: 0, kind: 'signed', compare };
    const result = app.summarize(report, forged);
    assert.equal(result.reexecutionsAgreeing, 0, JSON.stringify(compare));
    assert.equal(result.verified, false, JSON.stringify(compare));
  }
});
