// Smoke-test the published Explorer in a fresh Chromium context.
//   node live-site.mjs https://silmaril.staging.hiloop.ai/
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";

export const playwright = await import(process.env.PLAYWRIGHT_CORE || "/usr/local/lib/node_modules/playwright-core/index.mjs");
const TIMEOUT_MS = 300_000;

export async function openSummary(page, url, { reload = false, timeout = TIMEOUT_MS } = {}) {
  const start = performance.now();
  const remaining = () => Math.max(1, timeout - (performance.now() - start));
  const response = reload
    ? await page.reload({ waitUntil: "domcontentloaded", timeout: remaining() })
    : await page.goto(url, { waitUntil: "domcontentloaded", timeout: remaining() });
  assert.equal(response?.status(), 200, "Explorer navigation must return HTTP 200");
  const result = await page.waitForFunction(() => {
    const project = document.querySelector("#main .index-intro h2")?.textContent.trim();
    const metrics = [...document.querySelectorAll("#main .project-facts .fact-item")].map((item) => ({
      label: item.querySelector("dt")?.textContent.trim(),
      value: item.querySelector("dd b")?.textContent.trim(),
      text: item.querySelector("dd")?.textContent.trim(),
    }));
    const opening = /^Opening .*project\.sqlite/.test(document.querySelector("#main #msg")?.textContent.trim() || "");
    const loaded = project && metrics.length > 0 && metrics.some(({ value }) => Number(value) > 0);
    if (window.explore?.failed || document.querySelector("#main .err")) {
      return { error: document.querySelector("#main .err")?.textContent || window.explore.failed };
    }
    if (window.explore?.ready && !window.explore.busy && window.explore.view === "summary" && !opening && loaded) {
      return {
        project, metrics, mode: window.explore.mode, browserMs: performance.now(),
      };
    }
    return null;
  }, undefined, { timeout: remaining() }).then((value) => value.jsonValue());
  assert.ok(!result.error, `Explorer could not render Summary: ${result.error}`);
  return result;
}

export function watchDatabase(context) {
  const history = new Map();
  const errors = { console: [], page: [], requests: [] };
  const isDatabase = (request) => new URL(request.url()).pathname.endsWith("/project.sqlite");
  const requestInfo = (request) => ({
    url: request.url(), method: request.method(), range: request.headers().range ?? null,
  });
  const headersToKeep = /^(?:cache-control|etag|accept-ranges|content-range|content-length|content-encoding|age|via|server|server-timing|cf-(?:cache-status|ray)|x-(?:cache|envoy|cas|silmaril|served|timer).*)$/i;
  context.on("console", (message) => {
    if (message.type() === "error") errors.console.push(message.text());
  });
  context.on("weberror", (error) => errors.page.push(error.error().message));
  context.on("requestfailed", (request) => {
    errors.requests.push({ ...requestInfo(request), error: request.failure()?.errorText });
    if (history.has(request)) history.get(request).failure = request.failure()?.errorText;
  });
  context.on("response", (response) => {
    const request = response.request();
    if (!isDatabase(request)) return;
    history.set(request, {
      ...requestInfo(request), status: response.status(), synthetic: response.fromServiceWorker(),
      fromWorker: !!request.serviceWorker?.(),
      headers: Object.fromEntries(Object.entries(response.headers()).filter(([key]) => headersToKeep.test(key))),
    });
  });
  context.on("requestfinished", (request) => {
    const record = history.get(request);
    if (record) record.timing = request.timing();
  });
  return { history, errors };
}

function rounded(ms) { return Number(ms.toFixed(2)); }

export function rangeStats(records) {
  const ranges = records.filter((record) => record.method === "GET" && record.status === 206);
  const durations = ranges.map((range) => range.timing?.responseEnd).filter((ms) => ms >= 0).sort((a, b) => a - b);
  const histogram = {};
  let payloadBytes = 0;
  for (const range of ranges) {
    const parts = /^bytes (\d+)-(\d+)\//.exec(range.headers["content-range"] || "");
    if (!parts) continue;
    const size = Number(parts[2]) - Number(parts[1]) + 1;
    histogram[size] = (histogram[size] || 0) + 1;
    payloadBytes += size;
  }
  const latencyMs = durations.length ? {
    min: rounded(durations[0]), p50: rounded(durations[Math.ceil(durations.length * 0.50) - 1]),
    p95: rounded(durations[Math.ceil(durations.length * 0.95) - 1]), max: rounded(durations.at(-1)),
  } : null;
  return { requests: ranges.length, sizeHistogram: histogram, payloadBytes, timedRequests: durations.length, latencyMs };
}

async function smoke(url) {
  const browser = await playwright.chromium.launch({ executablePath: process.env.CHROME || playwright.chromium.executablePath() });
  try {
    const context = await browser.newContext();
    const { history, errors } = watchDatabase(context);
    const page = await context.newPage();
    let summary, ranges;
    try {
      summary = await openSummary(page, url);
    } finally {
      ranges = rangeStats([...history.values()].filter((record) => !record.synthetic));
      console.log(`SQLite HTTP 206: ${JSON.stringify(ranges)}`);
      console.log(`Browser diagnostics: ${JSON.stringify(errors)}`);
    }
    console.log(`Summary rendered ${rounded(summary.browserMs)} ms after navigation start: ${JSON.stringify(summary)}`);
    assert.match(summary.mode, /^lazy \(HTTP Range, 4096 B pages, 4096 B chunks,/);
    assert.ok(ranges.sizeHistogram[4096] > 0, "Summary must read at least one 4 KiB SQLite range over HTTP");
    assert.deepEqual(errors.console, [], "Explorer console errors");
    assert.deepEqual(errors.page, [], "Explorer uncaught page errors");
  } finally {
    await browser.close();
  }
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  assert.equal(process.argv.length, 3, "usage: node live-site.mjs <Explorer URL>");
  await smoke(process.argv[2]);
}
