// P10 wiki evidence, verified in the browser.
//
// Trust: the anchors below, this script and wiki_web.wasm. Blocks come from blocks/ on an
// untrusted server; evidence.json, if served, is only a bounded set of hints: CIDs to fetch after
// the anchors. Discovery is bounded (LIMITS): each body is streamed and its read cancelled past
// the per-block or aggregate byte limit, the number of blocks requested and the fetches in flight
// are capped, and a block's links are followed only after wiki_web.wasm authenticates its bytes
// against the CID it was fetched as. wiki_web.wasm then authenticates every block, walks and
// replays the pinned snapshots under the pinned policies and builds each check's exact
// checkRequestV1. This script runs each request in a Web Worker with the checker module its epoch
// manifest names (a block wiki_web.wasm verified), its linear memory capped as wiki-host caps it,
// and terminates the worker after a wall-clock limit (no verdict). It hands the response back to
// wiki_web.wasm, which rebuilds the check record and compares it with the signed one. The pinned
// transition decision (epoch 1 -> 2) is verified in wiki_web.wasm: signature, trusted issuer and
// bindings; the conformance corpus itself is not rerun here.
// `?corrupt=<cid>` flips one byte of that block before verification.
'use strict';

// Read by web/tests/native.rs, so keep this a JSON object between the markers.
const ANCHORS = /*anchors*/{
  "roots": [
    {"label": "v2-epoch2", "snapshot": "bafyr4ia5m26irxz53nqjvwshska5ovaxfhrxh5nmxaym2semtme777ezgq",
     "policy": "bafyr4ifjbleffz2myswiktgirayvmvjov4vjswpcbvt5xvccqaiwki76pq"},
    {"label": "v2", "snapshot": "bafyr4iheb2ifkaviojn3zo75oxt2doo7caw5nq2d7c7yxuqvvwbbqhw5ea",
     "policy": "bafyr4ih3no6zzswvqboraqm4zq6jy2mwi2szkx2ldoqc5rrcpqiunvboyi"}
  ],
  "issuer": "bafyr4ihlob2dtxlrhicxzucotpjs7yjx5fx3zjk3ineilji3cipbvxbtqu",
  "upgrades": ["bafyr4iclhyypimphz46lpypseocmhdi5mr5ou56lmj5xk2eslqnv6uozha"],
  "transitions": ["bafyr4ia6jtlbh4qf67npxyp4rlyq6dzsad3xzokcg4dqne7n7owbe5tvcy"]
}/*end anchors*/;

// Discovery and re-execution budgets. The fixture store is 106 blocks, about 3 MiB; its largest
// block, a checker module, is about 1.3 MiB.
const LIMITS = Object.freeze({
  maxBlockBytes: 8 << 20, // one block
  maxTotalBytes: 64 << 20, // every block read, kept or not
  maxObjects: 2048, // blocks requested
  maxConcurrent: 6, // fetches in flight
  maxHints: 1024, // CIDs taken from evidence.json
  maxEvidenceBytes: 1 << 20, // evidence.json
  timeLimitMs: 10000, // one re-execution, wall clock; the worker is then terminated
  maxMemoryBytes: 1 << 30, // one checker's linear memory (wiki-host's MAX_MEMORY_BYTES)
});

const utf8 = new TextEncoder();
const fromUtf8 = new TextDecoder();
let resolveDone;
window.P10_DONE = new Promise((resolve) => { resolveDone = resolve; });

// wiki_web.wasm through its raw ABI (web/src/abi.rs): inputs in web_alloc buffers, JSON out.
class WikiWeb {
  constructor(exports) { this.x = exports; }

  call(name, input, ...args) {
    const x = this.x;
    const ptr = x.web_alloc(input.length);
    if (ptr === 0) throw new Error(`web_alloc(${input.length}) failed`);
    new Uint8Array(x.memory.buffer, ptr, input.length).set(input);
    let packed;
    try { packed = BigInt.asUintN(64, x[name](...args, ptr, input.length)); }
    finally { x.web_free(ptr, input.length); }
    const at = Number(packed >> 32n), len = Number(packed & 0xffffffffn);
    if (len === 0) throw new Error(`${name} returned nothing`);
    const out = JSON.parse(fromUtf8.decode(new Uint8Array(x.memory.buffer, at, len)));
    x.web_free(at, len);
    return out;
  }

  // Authenticate one fetched block; links are listed only if it authenticates (web_block).
  block(cid, bytes) {
    const name = utf8.encode(cid);
    const framed = new Uint8Array(4 + name.length + bytes.length);
    new DataView(framed.buffer).setUint32(0, name.length, true);
    framed.set(name, 4);
    framed.set(bytes, 4 + name.length);
    return this.call('web_block', framed);
  }
}

// A typed failure: `kind` and `fault` say what, `display` says it for people.
function typed(kind, fault, display) {
  const error = new Error(display);
  error.kind = kind;
  error.fault = fault;
  error.display = display;
  return error;
}

// Read a body of at most `maxBytes`, calling `reserve(n)` (which may throw) before keeping each
// chunk. A declared Content-Length over the limit is refused before reading; otherwise the read
// is cancelled as soon as the limit is passed, so an oversized body is never buffered whole.
async function readBounded(response, maxBytes, reserve = () => {}) {
  const declared = Number(response.headers && response.headers.get('content-length'));
  const tooLarge = () => typed('fetch', 'blockTooLarge', `more than the ${maxBytes}-byte limit`);
  if (!response.body) return new Uint8Array(0);
  const reader = response.body.getReader();
  const chunks = [];
  let size = 0;
  try {
    if (Number.isFinite(declared) && declared > maxBytes) throw tooLarge();
    for (;;) {
      const { done, value } = await reader.read();
      if (done) break;
      size += value.length;
      if (size > maxBytes) throw tooLarge();
      reserve(value.length);
      chunks.push(value);
    }
  } catch (error) {
    reader.cancel().catch(() => {});
    throw error;
  }
  const out = new Uint8Array(size);
  let at = 0;
  for (const chunk of chunks) { out.set(chunk, at); at += chunk.length; }
  return out;
}

function cidsIn(value, out) {
  if (typeof value === 'string') {
    for (const match of value.matchAll(/baf[a-z2-7]{50,}/g)) out.add(match[0]);
  } else if (value && typeof value === 'object') {
    for (const item of Object.values(value)) cidsIn(item, out);
  }
  return out;
}

// The anchors, and at most `maxHints` other CIDs from at most `maxEvidenceBytes` of evidence.json.
async function seeds(limits = {}) {
  limits = { ...LIMITS, ...limits };
  const anchored = new Set([ANCHORS.issuer, ...ANCHORS.upgrades, ...(ANCHORS.transitions || [])]);
  for (const root of ANCHORS.roots) { anchored.add(root.snapshot); anchored.add(root.policy); }
  const hints = [];
  let hintsDropped = 0, hintError = null;
  try {
    const response = await fetch('evidence.json', { cache: 'no-store' });
    if (response.ok) {
      const bytes = await readBounded(response, limits.maxEvidenceBytes);
      for (const cid of cidsIn(JSON.parse(fromUtf8.decode(bytes)), new Set())) {
        if (anchored.has(cid)) continue;
        if (hints.length < limits.maxHints) hints.push(cid); else hintsDropped++;
      }
    }
  } catch (error) {
    hintError = String(error); // No hints: what the anchors link is still fetched.
  }
  return { cids: [...anchored], hints, hinted: hints.length, hintsDropped, hintError };
}

// Fetch `cids`, then `hints`, and what authenticated blocks link, within `limits`. A block's links
// are followed only once wiki_web.wasm authenticates its bytes (only DRISL blocks link); bytes that
// do not authenticate are kept for web_verify to report and their links are not followed. Links of
// the anchors' blocks are fetched before hints and what hints link. Budget, network and
// authentication failures are typed entries of `failures`; a 404 is `absent`.
async function fetchAll(web, cids, limits = {}, hints = []) {
  limits = { ...LIMITS, ...limits };
  const blocks = new Map(), absent = [], failures = [], seen = new Set();
  const queues = [[], []]; // anchored, hinted
  const enqueue = (cid, tier) => { if (!seen.has(cid)) { seen.add(cid); queues[tier].push([cid, tier]); } };
  for (const cid of cids) enqueue(cid, 0);
  for (const cid of hints) enqueue(cid, 1);
  let requested = 0, bytes = 0, peakInFlight = 0, stopped = null;
  const reserve = (n) => {
    if (bytes + n > limits.maxTotalBytes) {
      throw typed('fetch', 'aggregateBytes', `blocks exceed the ${limits.maxTotalBytes}-byte aggregate limit`);
    }
    bytes += n;
  };

  async function one(cid, tier) {
    const controller = new AbortController();
    let response;
    try {
      response = await fetch(`blocks/${encodeURIComponent(cid)}`, { cache: 'no-store', signal: controller.signal });
    } catch (error) {
      failures.push({ kind: 'fetch', cid, fault: 'network', display: String(error) });
      return;
    }
    try {
      if (!response.ok) {
        absent.push(cid);
        if (response.body) response.body.cancel().catch(() => {});
        return;
      }
      const block = await readBounded(response, limits.maxBlockBytes, reserve);
      blocks.set(cid, block);
      if (!cid.startsWith('bafyr')) return; // only DRISL blocks link
      const checked = web.block(cid, block);
      if (!checked.authentic) {
        const error = checked.error || {};
        failures.push({ kind: 'fetch', cid, fault: 'unauthenticated', readFault: error.fault || null,
          display: `links not followed: ${error.display || 'the block does not authenticate'}` });
        return;
      }
      for (const link of checked.links) enqueue(link, tier);
    } catch (error) {
      controller.abort();
      const fault = error.fault || 'error';
      failures.push({ kind: 'fetch', cid, fault, display: error.display || String(error) });
      if (fault === 'aggregateBytes') stopped = stopped || fault;
    }
  }

  const active = new Set();
  for (;;) {
    while (!stopped && active.size < limits.maxConcurrent && (queues[0].length || queues[1].length)) {
      if (requested >= limits.maxObjects) {
        stopped = 'objectLimit';
        failures.push({ kind: 'fetch', fault: 'objectLimit',
          display: `more than the ${limits.maxObjects}-block limit to fetch; discovery stopped` });
        break;
      }
      const [cid, tier] = (queues[0].length ? queues[0] : queues[1]).shift();
      requested++;
      const done = one(cid, tier).finally(() => active.delete(done));
      active.add(done);
      peakInFlight = Math.max(peakInFlight, active.size);
    }
    if (!active.size) break;
    await Promise.race(active);
  }
  return { blocks, absent, failures, requested, bytes, peakInFlight, stopped };
}

// u32le header length, JSON header, block bytes in header order (web/src/lib.rs).
function bundle(blocks) {
  const entries = [...blocks.entries()].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0));
  const header = utf8.encode(JSON.stringify({
    anchors: ANCHORS, blocks: entries.map(([cid, bytes]) => [cid, bytes.length]),
  }));
  let size = 4 + header.length;
  for (const [, bytes] of entries) size += bytes.length;
  const out = new Uint8Array(size);
  new DataView(out.buffer).setUint32(0, header.length, true);
  out.set(header, 4);
  let at = 4 + header.length;
  for (const [, bytes] of entries) { out.set(bytes, at); at += bytes.length; }
  return out;
}

function fromBase64(text) {
  const binary = atob(text);
  const out = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) out[i] = binary.charCodeAt(i);
  return out;
}

// `code` with the maximum of every memory it defines set to at most `maxPages` 64 KiB pages: as
// under wiki-host's memory limiter, memory.grow past the limit fails inside the module. A shared or
// 64-bit memory, or one whose initial size is over the limit, is a typed `memory` failure. The
// rewrite touches only the memory section; the bytes wiki_web.wasm authenticated stay as they are.
function capMemory(code, maxPages) {
  const bad = (display) => typed('memory', 'memory', `checker module: ${display}`);
  const leb = (at) => {
    let value = 0, shift = 0;
    for (;;) {
      if (at >= code.length || shift > 28) throw bad('malformed LEB128');
      const byte = code[at++];
      value += (byte & 0x7f) * 2 ** shift;
      if (!(byte & 0x80)) return [value, at];
      shift += 7;
    }
  };
  const put = (out, value) => {
    do { let byte = value & 0x7f; value = Math.floor(value / 128); if (value) byte |= 0x80; out.push(byte); } while (value);
  };
  if (code.length < 8 || code[0] !== 0 || code[1] !== 0x61 || code[2] !== 0x73 || code[3] !== 0x6d) throw bad('not a wasm module');
  const parts = [code.subarray(0, 8)];
  let at = 8;
  while (at < code.length) {
    const id = code[at];
    const [size, body] = leb(at + 1);
    const end = body + size;
    if (end > code.length) throw bad('a section runs past the end');
    if (id !== 5) { parts.push(code.subarray(at, end)); at = end; continue; }
    const payload = [];
    let [count, p] = leb(body);
    put(payload, count);
    for (let i = 0; i < count; i++) {
      const flags = code[p++];
      if (flags !== 0 && flags !== 1) throw bad(`memory flags ${flags} (shared or 64-bit)`);
      let min, max = Infinity;
      [min, p] = leb(p);
      if (flags === 1) [max, p] = leb(p);
      if (min > maxPages) throw bad(`${min} initial pages, over the ${maxPages}-page limit`);
      payload.push(1);
      put(payload, min);
      put(payload, Math.min(max, maxPages));
    }
    if (p !== end) throw bad('malformed memory section');
    const head = [5];
    put(head, payload.length);
    parts.push(Uint8Array.from(head), Uint8Array.from(payload));
    at = end;
  }
  const out = new Uint8Array(parts.reduce((n, part) => n + part.length, 0));
  let o = 0;
  for (const part of parts) { out.set(part, o); o += part.length; }
  return out;
}

// The checker ABI (wiki-host), run inside a Worker: a fresh instance with no imports, the request
// through wiki_alloc, wiki_check; after a trap, wiki_panic() names the kernel's rejection or is 0.
// This function is the worker's source; it shares nothing with the page.
function checkerWorker() {
  self.onmessage = async ({ data }) => {
    try {
      const t0 = performance.now();
      const { instance } = await WebAssembly.instantiate(data.code, {});
      const t1 = performance.now();
      const x = instance.exports;
      const input = data.request;
      const ptr = x.wiki_alloc(input.length);
      if (ptr === 0 || ptr + input.length > x.memory.buffer.byteLength) {
        throw Object.assign(new Error('wiki_alloc returned no buffer inside memory'), { kind: 'abi' });
      }
      new Uint8Array(x.memory.buffer, ptr, input.length).set(input);
      let packed, viaPanic = false, trap = null;
      try {
        packed = x.wiki_check(ptr, input.length);
      } catch (error) {
        trap = String(error);
        packed = x.wiki_panic();
        if (packed === 0n) throw Object.assign(new Error(`the checker trapped without a kernel verdict: ${trap}`), { kind: 'trap' });
        viaPanic = true;
      }
      const t2 = performance.now();
      if (x.memory.buffer.byteLength > data.maxMemoryBytes) {
        throw Object.assign(new Error(`the checker used more than ${data.maxMemoryBytes} bytes of memory`), { kind: 'memory' });
      }
      const word = BigInt.asUintN(64, packed);
      const at = Number(word >> 32n), len = Number(word & 0xffffffffn);
      if (len === 0 || at + len > x.memory.buffer.byteLength) {
        throw Object.assign(new Error('the checker returned no response inside memory'), { kind: 'abi' });
      }
      const response = new Uint8Array(x.memory.buffer, at, len).slice();
      self.postMessage({ ok: true, response, viaPanic, trap, instantiateMs: t1 - t0, checkMs: t2 - t1 }, [response.buffer]);
    } catch (error) {
      self.postMessage({ ok: false, kind: error.kind || 'browser', display: String(error) });
    }
  };
}

let workerUrl = null;

// Run `request` (base64) with checker `code` in a fresh Worker under `limits`: memory capped by
// capMemory, and the worker terminated after `timeLimitMs` with a typed `timeout`, never a verdict.
// Browsers have no fuel metering, so the bound is wall-clock time, not wiki-host's fuel.
function reexecute(code, request, limits = {}) {
  limits = { ...LIMITS, ...limits };
  return new Promise((resolve, reject) => {
    const capped = capMemory(code, Math.floor(limits.maxMemoryBytes / 65536));
    const input = fromBase64(request);
    workerUrl = workerUrl || URL.createObjectURL(new Blob([`(${checkerWorker})();`], { type: 'text/javascript' }));
    const worker = new Worker(workerUrl);
    const finish = (settle, value) => { clearTimeout(timer); worker.terminate(); settle(value); };
    const timer = setTimeout(() => finish(reject, typed('timeout', 'timeout',
      `no verdict within ${limits.timeLimitMs} ms; the worker was terminated`)), limits.timeLimitMs);
    worker.onmessage = ({ data }) => (data.ok ? finish(resolve, data)
      : finish(reject, typed(data.kind, data.kind, data.display)));
    worker.onerror = (event) => finish(reject, typed('worker', 'worker', `the worker failed: ${event.message || event}`));
    worker.postMessage({ code: capped, request: input, maxMemoryBytes: limits.maxMemoryBytes });
  });
}

// A run's verdict, or null if it has none (not run, no verdict, or a failed comparison).
function settled(run) {
  return run && !run.error && run.compare && !run.compare.error && typeof run.compare.outcome === 'string' ? run : null;
}

// The pinned malicious upgrade's refusal, as its own status. A case is demonstrated only if the
// recorded witness is in the upgrade's corpus, its signed check re-executes to the signed record
// with outcome rejected, the current epoch rejects it and the candidate accepts it. The upgrade
// status is "demonstrated" only if every pinned upgrade was examined, has a demonstrated case and no
// case lacks a verdict; anything absent, failed or without a verdict is "not-demonstrated", never
// refusal evidence. `authorizedBySignedDecision` says whether a pinned transition decision that
// wiki_web.wasm verified authorizes the upgrade; a refused upgrade must not be authorized.
function upgradeStatus(report, runs, transitions = transitionStatus(report)) {
  const authorized = (upgrade) => transitions.decisions.some((t) => t.authorized && t.upgrade === upgrade);
  const outcome = (index) => (settled(runs[index]) ? runs[index].compare.outcome : null);
  const upgrades = report.upgrades || [];
  const cases = upgrades.flatMap((upgrade) => (upgrade.cases || []).map((c) => {
    const signed = settled(runs[c.recorded]);
    const recorded = outcome(c.recorded), current = outcome(c.current), candidate = outcome(c.candidate);
    const authorizedBySignedDecision = authorized(upgrade.upgrade);
    const refused = !!(c.inCorpus && signed && signed.kind === 'signed' && signed.compare.agrees === true
      && signed.compare.signed && signed.compare.unsigned === false && recorded === 'rejected' && current === 'rejected' && candidate === 'accepted' && !authorizedBySignedDecision);
    return {
      upgrade: upgrade.upgrade, witness: c.witness, inCorpus: c.inCorpus, recorded, current, candidate, refused,
      status: refused ? 'demonstrated' : 'not-demonstrated', authorizedBySignedDecision,
      complete: !!(recorded && current && candidate),
    };
  }));
  const demonstrated = upgrades.length > 0 && upgrades.length === ANCHORS.upgrades.length
    && upgrades.every((upgrade) => !upgrade.error && cases.some((c) => c.upgrade === upgrade.upgrade && c.refused))
    && cases.every((c) => c.complete);
  return { status: demonstrated ? 'demonstrated' : 'not-demonstrated', pinned: ANCHORS.upgrades.length, cases };
}

// The pinned transition decisions, as wiki_web.wasm verified them (signature, trusted issuer,
// bindings to the upgrade, certificate, corpus and both pinned policies, outcome accepted). The
// status is "authorized" only if every pinned decision was verified; `backs` lists the snapshot
// roots whose pinned policy is the successor policy of an authorized decision.
function transitionStatus(report) {
  const pinned = (ANCHORS.transitions || []).length;
  const decisions = (report.transitions || []).map((t) => ({
    decision: t.decision, upgrade: t.upgrade || null, before: t.before || null, after: t.after || null,
    generation: typeof t.generation === 'number' ? t.generation : null, outcome: t.outcome || null,
    policy: t.policy || null, successorPolicy: t.successorPolicy || null,
    successorRoots: t.successorRoots || [], authorized: t.authorized === true,
    error: t.error ? t.error.display || t.error.kind : null,
  }));
  const status = pinned > 0 && decisions.length === pinned && decisions.every((t) => t.authorized)
    ? 'authorized' : 'not-authorized';
  const backs = [...new Set(decisions.filter((t) => t.authorized).flatMap((t) => t.successorRoots))];
  return { status, pinned, decisions, backs };
}

function summarize(report, runs, fetched = {}) {
  // A check is signed only if wiki_web.wasm verified a judgment for that exact record by the
  // pinned issuer; an exact replay of any other check is an unsigned replay, never a signed match.
  const signed = runs.filter((run) => run.kind === 'signed');
  const unsigned = runs.filter((run) => run.kind === 'unsigned');
  const agreeing = signed.filter((run) => run.compare && run.compare.agrees === true
    && run.compare.unsigned === false && run.compare.signed && typeof run.compare.signed.judgment === 'string');
  const roots = (report.roots || []).map((root) => ({
    label: root.label,
    walkComplete: !!(root.walk && root.walk.complete),
    walkBlocks: root.walk ? root.walk.blocks : 0,
    replayOk: !!(root.replay && root.replay.ok),
    admitted: root.replay && root.replay.admitted ? root.replay.admitted.length : 0,
    rejected: root.replay && root.replay.rejected ? root.replay.rejected.length : 0,
    notAdmitted: root.replay && root.replay.notAdmitted ? root.replay.notAdmitted.length : 0,
    replayError: root.replay && root.replay.error ? root.replay.error.display : null,
  }));
  const transition = transitionStatus(report);
  const upgrade = upgradeStatus(report, runs, transition);
  const blocks = report.blocks || {};
  const fetchFailures = (fetched.failures || []).length;
  return {
    blocksSupplied: blocks.supplied || 0,
    blocksVerified: blocks.verified || 0,
    blockFailures: (blocks.failures || []).length,
    fetchFailures,
    roots,
    reexecutions: signed.length,
    reexecutionsAgreeing: agreeing.length,
    unsignedReplays: unsigned.length,
    upgrade,
    transition,
    failures: (report.failures || []).length,
    verified: report.verified === true && fetchFailures === 0 && signed.length > 0
      && agreeing.length === signed.length && unsigned.length === 0 && upgrade.status === 'demonstrated'
      && transition.status === 'authorized',
  };
}

// Rendering.
const esc = (value) => String(value).replace(/[&<>"]/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[c]);
const short = (cid) => (cid ? `<span class="cid" title="${esc(cid)}">…${esc(cid.slice(-8))}</span>` : '<span class="muted">—</span>');
const ms = (value) => (typeof value === 'number' ? value.toFixed(0) : '');

function setBanner(kind, text) {
  const banner = document.getElementById('banner');
  banner.className = kind;
  banner.textContent = text;
}

function outcomeCell(run) {
  if (!run) return '<span class="muted">not run</span>';
  if (run.error) return `<span class="bad">no verdict: ${esc(run.error.display || run.error.kind)}</span>`;
  const compare = run.compare;
  if (compare.error) return `<span class="bad">${esc(compare.error.kind)}: ${esc(compare.error.display)}</span>`;
  const how = run.viaPanic ? ' (trap, wiki_panic)' : '';
  const verdict = compare.unsigned === true
    ? `<span class="bad">⚠ unsigned replay: ${compare.recorded && compare.recorded.checkAgrees && compare.recorded.outcomeAgrees ? 'rebuilds the recorded check, but' : 'and'} no verified judgment by the pinned issuer signs it</span>`
    : compare.agrees === true ? '<span class="ok">✓ signed check rebuilt</span>'
    : compare.agrees === false ? '<span class="bad">✗ differs from the signed check</span>' : '';
  return `<span title="${esc(compare.rejection || compare.kernel || '')}">${esc(compare.outcome)}${esc(how)}</span> ${verdict}`;
}

function admissionCell(admission) {
  if (!admission) return '';
  if (admission.result === 'admitted') return '<span class="ok">admitted</span>';
  if (admission.result === 'rejected') {
    return admission.reasons.map((r) => `<span class="warn" title="${esc(r.display)}">refused: ${esc(r.reason)}</span>`).join('<br>');
  }
  return `<span class="muted">${esc(admission.result)}</span>`;
}

function render(result) {
  const report = result.report || {};
  const requests = report.requests || [];
  const runs = result.runs || [];
  const summary = result.summary;
  const list = [];
  if (result.flipped) list.push(`<li class="warn">Negative run: flipped byte ${result.flipped.offset} of ${short(result.flipped.cid)} before verification.</li>`);
  if (summary) {
    const blocksOk = summary.blocksVerified === summary.blocksSupplied && summary.blockFailures === 0;
    list.push(`<li class="${blocksOk ? 'ok' : 'bad'}">${summary.blocksVerified}/${summary.blocksSupplied} blocks authenticate against their BLAKE3 CIDs${summary.blockFailures ? `; ${summary.blockFailures} typed failures` : ''}.</li>`);
    for (const root of summary.roots) {
      const ok = root.walkComplete && root.replayOk;
      const replay = root.replayError ? `replay failed: ${esc(root.replayError)}`
        : `replay under the pinned policy admits ${root.admitted}, rejects ${root.rejected}; ${root.notAdmitted} other judgment${root.notAdmitted === 1 ? '' : 's'} held and refused`;
      list.push(`<li class="${ok ? 'ok' : 'bad'}">${esc(root.label)}: walk ${root.walkComplete ? 'complete' : 'INCOMPLETE'} (${root.walkBlocks} blocks); ${replay}.</li>`);
    }
    const agree = summary.reexecutions > 0 && summary.reexecutionsAgreeing === summary.reexecutions;
    list.push(`<li class="${agree ? 'ok' : 'bad'}">${summary.reexecutionsAgreeing}/${summary.reexecutions} browser re-executions rebuild their signed check record (same CID; judgment signature verified under the pinned issuer).</li>`);
    if (summary.unsignedReplays) list.push(`<li class="bad">${summary.unsignedReplays} check${summary.unsignedReplays === 1 ? '' : 's'} carr${summary.unsignedReplays === 1 ? 'ies' : 'y'} no verified judgment by the pinned issuer: unsigned replay${summary.unsignedReplays === 1 ? '' : 's'}, not counted as signed.</li>`);
    if (summary.fetchFailures) list.push(`<li class="bad">${summary.fetchFailures} typed discovery failure${summary.fetchFailures === 1 ? '' : 's'} (budget, network or unauthenticated block); see Fetch below.</li>`);
    for (const u of summary.upgrade.cases) {
      list.push(`<li class="${u.refused ? 'ok' : 'bad'}">Malicious upgrade: on the recorded rejected witness the candidate epoch says ${esc(u.candidate || 'no verdict')}, the signed check ${esc(u.recorded || 'no verdict')} and the current epoch ${esc(u.current || 'no verdict')}: ${u.refused ? 'nonconforming on a corpus witness, so validation refuses it' : 'refusal NOT demonstrated'}.</li>`);
    }
    for (const t of summary.transition.decisions) {
      list.push(`<li class="${t.authorized ? 'ok' : 'bad'}">Checker transition ${short(t.before)} → ${short(t.after)} (generation ${esc(t.generation)}): signed decision ${short(t.decision)} ${t.authorized ? `verified: trusted issuer, bindings hold, outcome accepted; its successor policy governs ${esc(t.successorRoots.join(', ') || 'no pinned root')}` : `NOT verified: ${esc(t.error || 'unknown')}`}.</li>`);
    }
    if (summary.transition.status !== 'authorized') list.push(`<li class="bad">Checker transitions: not authorized by a verified signed decision (${summary.transition.decisions.length} of ${summary.transition.pinned} pinned).</li>`);
    if (summary.upgrade.status !== 'demonstrated') list.push(`<li class="bad">Malicious upgrade refusal: not demonstrated (${summary.upgrade.cases.length} case${summary.upgrade.cases.length === 1 ? '' : 's'} for ${summary.upgrade.pinned} pinned upgrade${summary.upgrade.pinned === 1 ? '' : 's'}).</li>`);
  }
  if (result.error) list.push(`<li class="bad">${esc(result.error)}</li>`);
  if (typeof result.totalMs === 'number') list.push(`<li class="muted">wiki_web.wasm verify ${ms(result.verifyMs)} ms; total ${ms(result.totalMs)} ms; ${result.fetch ? result.fetch.blocks : 0} blocks fetched.</li>`);
  document.getElementById('summary').innerHTML = list.join('');

  const epoch = (request) => (request.epochVersion ? `epoch ${request.epochVersion}` : short(request.epoch));
  const rows = [];
  for (const root of report.roots || []) {
    for (const item of root.checks || []) {
      const request = requests[item.request] || {};
      const run = runs[item.request];
      const alias = request.alias ? esc(request.alias) + (request.aliasBy === 'claim' ? ' <span class="muted">(witness from no source)</span>' : '') : '<span class="muted">?</span>';
      rows.push(`<tr><td>${esc(root.label)}</td><td>${alias}</td><td>${short(request.sentence)}</td>
        <td>${esc(request.theoryName || '')} ${short(request.theory)}</td><td>${short(request.witness)}</td>
        <td class="nw">${epoch(request)}</td><td title="${esc(request.signedError || '')}">${esc(request.signedOutcome || '?')}</td>
        <td>${admissionCell(item.admission)}</td><td>${outcomeCell(run)}</td>
        <td class="num">${run ? `${ms(run.checkMs)} <span class="muted">+${ms(run.instantiateMs)}</span>` : ''}</td></tr>`);
    }
  }
  document.querySelector('#checks tbody').innerHTML = rows.join('');

  const upgradeRows = [];
  const lead = [];
  for (const upgrade of report.upgrades || []) {
    if (upgrade.error) { lead.push(`Upgrade ${short(upgrade.upgrade)}: ${esc(upgrade.error.display)}`); continue; }
    for (const c of upgrade.cases || []) {
      lead.push(`Upgrade ${short(upgrade.upgrade)} proposes ${short(upgrade.after)} after the active ${short(upgrade.before)}. Its validation reruns the current corpus; the recorded rejected witness ${short(c.witness)} is ${c.inCorpus ? '' : 'NOT '}in it.`);
      for (const [role, index] of [['recorded check (signed)', c.recorded], ['current epoch', c.current], ['candidate epoch', c.candidate]]) {
        const request = requests[index] || {};
        const run = runs[index];
        const outcome = run && run.compare && !run.compare.error ? esc(run.compare.outcome) : outcomeCell(run);
        upgradeRows.push(`<tr><td>${epoch(request)}</td><td>${esc(role)}</td>
          <td>${short(request.code)} <span class="muted">${request.codeBytes ? `${(request.codeBytes / 1024).toFixed(0)} KiB` : ''}</span></td>
          <td>${short(request.witness)}</td><td>${outcome}</td>
          <td class="num">${run ? `${ms(run.checkMs)} <span class="muted">+${ms(run.instantiateMs)}</span>` : ''}</td></tr>`);
      }
    }
  }
  document.getElementById('upgrade-lead').innerHTML = lead.join('<br>');
  document.querySelector('#upgrade tbody').innerHTML = upgradeRows.join('');

  const details = [];
  const failures = report.failures || [];
  if (failures.length) details.push(`<details open><summary class="bad">Typed failures (${failures.length})</summary><pre>${esc(JSON.stringify(failures, null, 1))}</pre></details>`);
  const walks = (report.roots || []).map((root) => ({ label: root.label, ...(root.walk || {}) }));
  details.push(`<details><summary>Trust anchors and issuer</summary><pre>${esc(JSON.stringify({ anchors: ANCHORS, issuer: report.issuer }, null, 1))}</pre></details>`);
  details.push(`<details><summary>Typed walks</summary><pre>${esc(JSON.stringify(walks, null, 1))}</pre></details>`);
  const refused = (report.roots || []).map((root) => ({ label: root.label, notAdmitted: root.replay && root.replay.notAdmitted }));
  details.push(`<details><summary>Judgments held but not admitted, with reasons</summary><pre>${esc(JSON.stringify(refused, null, 1))}</pre></details>`);
  if (result.fetch) details.push(`<details><summary>Fetch</summary><pre>${esc(JSON.stringify(result.fetch, null, 1))}</pre></details>`);
  document.getElementById('details').innerHTML = details.join('');

  if (result.status === 'verified') {
    setBanner('ok', 'VERIFIED: every block authenticates, both snapshots replay under their pinned policies, every re-execution rebuilds its signed check, the installed checker transition carries a verified signed decision, and the pinned malicious upgrade is shown nonconforming.');
  } else if (result.status === 'failed') {
    const first = failures[0] ? `${failures[0].kind}${failures[0].fault ? ` (${failures[0].fault})` : ''}: ${failures[0].display}` : (result.error || (summary && summary.fetchFailures ? 'discovery failed (see Fetch)' : summary && summary.upgrade.status !== 'demonstrated' ? 'the malicious upgrade refusal is not demonstrated' : summary && summary.transition.status !== 'authorized' ? 'a checker transition lacks a verified signed decision' : 'a re-execution disagrees'));
    setBanner('bad', `NOT VERIFIED: ${first}`);
  }
}

async function main() {
  const started = performance.now();
  const corrupt = new URLSearchParams(location.search).get('corrupt');
  const result = { status: 'running', corrupt, anchors: ANCHORS };
  try {
    const wasm = await fetch('wiki_web.wasm', { cache: 'no-store' });
    const web = new WikiWeb((await WebAssembly.instantiate(await wasm.arrayBuffer(), {})).instance.exports);
    const { cids, hints, hinted, hintsDropped, hintError } = await seeds();
    const fetched = await fetchAll(web, cids, LIMITS, hints);
    const { blocks } = fetched;
    let bytes = 0;
    for (const block of blocks.values()) bytes += block.length;
    result.fetch = {
      blocks: blocks.size, bytes, hintedByEvidence: hinted, hintsDropped, hintError, absent: fetched.absent,
      failures: fetched.failures, requested: fetched.requested, bytesRead: fetched.bytes,
      peakInFlight: fetched.peakInFlight, stopped: fetched.stopped, limits: LIMITS,
    };
    if (corrupt) {
      const original = blocks.get(corrupt);
      if (!original) throw new Error(`?corrupt=${corrupt}: no such block was fetched`);
      const flipped = original.slice();
      flipped[flipped.length >> 1] ^= 1;
      blocks.set(corrupt, flipped);
      result.flipped = { cid: corrupt, offset: flipped.length >> 1 };
    }
    setBanner('run', 'Verifying in wiki_web.wasm…');
    const t = performance.now();
    const report = web.call('web_verify', bundle(blocks));
    result.verifyMs = performance.now() - t;
    result.report = report;
    result.runs = [];
    for (const request of report.requests || []) {
      setBanner('run', `Re-executing check ${request.index + 1} of ${report.requests.length}…`);
      const run = { index: request.index, kind: request.kind, role: request.role || null };
      if (!request.runnable) {
        run.error = request.error || { kind: 'notRunnable', display: 'the request could not be built' };
      } else {
        try {
          // The module bytes are the verified bundle's: `runnable` means their CID checked out.
          const done = await reexecute(blocks.get(request.code), request.request);
          Object.assign(run, { viaPanic: done.viaPanic, trap: done.trap, instantiateMs: done.instantiateMs, checkMs: done.checkMs });
          run.compare = web.call('web_compare', done.response, request.index, done.viaPanic ? 1 : 0);
        } catch (error) {
          run.error = { kind: error.kind || 'browser', display: error.display || String(error) };
        }
      }
      result.runs.push(run);
    }
    result.summary = summarize(report, result.runs, result.fetch);
    result.status = result.summary.verified ? 'verified' : 'failed';
  } catch (error) {
    result.status = 'failed';
    result.error = String((error && error.stack) || error);
  }
  result.totalMs = performance.now() - started;
  window.P10_RESULT = result;
  render(result);
  console.log(JSON.stringify(result));
  resolveDone(result);
}

// Loaded without a document (web/tests/app.test.mjs), the page only defines its functions.
if (typeof document !== 'undefined') main();
