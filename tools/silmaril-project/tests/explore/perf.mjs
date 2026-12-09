// The explorer's performance gate, in Chromium, over HTTP with a network round trip on every
// request (pages_server.py --latency-ms): a cold load of a fresh browser, then every view in the
// navigation on its first visit and again (warm), the interactions people repeat (search, status
// filter, sort, paging, SQL, the command palette) and drill-downs into detail pages. Each must
// show its content within the budget (default 300 ms; the time from the action to the view having
// settled, measured in the page). Console errors, page errors, failed or 4xx/5xx requests and any
// request to another origin fail it as well.
//
//   node perf.mjs SITE_DIR [OUT_DIR]        (SITE_DIR: a `make pages` output)
//   PERF_LATENCY_MS=30 PERF_BUDGET_MS=300 PERF_COLD_BUDGET_MS=1000 node perf.mjs …
//   COLOR_SCHEME=light|dark node perf.mjs …   (the viewer's theme; default: the browser's, light)
//
// The report (OUT_DIR/perf.json and perf.md) lists every measurement and how each view was
// answered: `data` (explore-data/, precomputed by `sil project explore`), `cache` (results already
// in memory) or `sql` (SQLite over HTTP Range requests).
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const pw = await import(process.env.PLAYWRIGHT_CORE || "/usr/local/lib/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const site = path.resolve(process.argv[2] || "");
const out = process.argv[3] && path.resolve(process.argv[3]);
const LATENCY = Number(process.env.PERF_LATENCY_MS ?? 30);
const BUDGET = Number(process.env.PERF_BUDGET_MS ?? 300);
// The cold load of a fresh browser also downloads the app; its first view has its own budget.
const COLD_BUDGET = Number(process.env.PERF_COLD_BUDGET_MS ?? 1000);
// Views that read files next to the page larger than the budget can carry over the network
// (WAST's report is 9 MB): their first visit is measured and reported, against SIDECAR_BUDGET.
const SIDECAR = new Set((process.env.PERF_SIDECAR_VIEWS ?? "wast").split(",").filter(Boolean));
const SIDECAR_BUDGET = Number(process.env.PERF_SIDECAR_BUDGET_MS ?? 1500);
assert.ok(fs.existsSync(path.join(site, "index.html")), "usage: node perf.mjs SITE_DIR [OUT_DIR]");

const port = 9800 + (process.pid % 150);
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "explore-perf-"));
const server = spawn("python3", ["-I", path.join(here, "pages_server.py"), "--root", site, "--port", String(port),
  "--log", path.join(tmp, "requests.jsonl"), "--latency-ms", String(LATENCY)], { stdio: "ignore" });
const base = `http://127.0.0.1:${port}/index.html`;
const rows = [];
const problems = [];
const record = (r) => {
  rows.push(r);
  const limit = r.budget ?? BUDGET;
  const ok = r.ms <= limit;
  if (!ok) problems.push(`${r.phase} ${r.label}: ${r.ms} ms (budget ${limit} ms)`);
  console.log(`${ok ? "ok  " : "SLOW"} ${r.phase.padEnd(12)} ${r.label.padEnd(44)} ${String(r.ms).padStart(7)} ms  ${r.from || ""}`);
};

// One measurement pass in a fresh browser context: every view, interaction and drill-down.
async function measurePass(browser, errors, record) {
    const context = await browser.newContext({ viewport: { width: 1440, height: 900 }, colorScheme: process.env.COLOR_SCHEME || "light" });
    try {
    context.on("console", (m) => { if (m.type() === "error") errors.console.push(m.text()); });
    context.on("weberror", (e) => errors.page.push(e.error().message));
    context.on("requestfailed", (r) => { if (!/ERR_ABORTED/.test(r.failure()?.errorText || "")) errors.requests.push(`${r.url()} ${r.failure()?.errorText}`); });
    context.on("response", (r) => { if (r.status() >= 400) errors.requests.push(`${r.status()} ${r.url()}`); });
    context.on("request", (r) => { const u = new URL(r.url()); if (/^https?:$/.test(u.protocol) && u.host !== `127.0.0.1:${port}`) errors.external.push(r.url()); });
    const page = await context.newPage();

    // ---------- the cold load ----------
    const nav0 = Date.now();
    await page.goto(base + "#/summary", { waitUntil: "commit" });
    const first = await page.waitForFunction(() => window.explore?.painted?.view === "summary" && window.explore.painted, null, { timeout: 60000 }).then((h) => h.jsonValue());
    record({ phase: "cold", label: "first paint of Summary (fresh browser)", ms: Math.round(first.at), from: first.from, budget: COLD_BUDGET });
    await page.waitForFunction(() => window.explore?.ready && !window.explore.busy, null, { timeout: 60000 });
    const ready = await page.evaluate(() => Math.round(performance.now()));
    console.log(`     database open ${ready} ms after navigation (wall ${Date.now() - nav0} ms)`);

    // ---------- helpers: every measurement is page time, from the action to the settled view ----------
    // view `id` (any view when null) has drawn its primary content at the current URL; the time is
    // that of the paint (a view whose secondary blocks stream in has painted before it settles)
    const settled = (id) => page.waitForFunction((id) => {
      const s = window.explore;
      return s.ready && s.painted && s.painted.hash === location.hash && (id == null || s.painted.view === id) ? s.painted : null;
    }, id, { timeout: 30000, polling: "raf" }).then((h) => h.jsonValue())
      .then(async (p) => { await page.waitForFunction(() => !window.explore.busy, null, { timeout: 60000 }); return p; });
    const timeNav = async (phase, label, href, id, opts = {}) => {
      const t0 = await page.evaluate((href) => {
        const t = performance.now();
        const a = document.querySelector(`#nav a[href="${href}"]`);
        if (a) a.click(); else location.hash = href;
        return t;
      }, href);
      const p = await settled(id);
      record({ phase, label, ms: Math.round(p.at - t0), from: p.from, ...opts });
    };
    // a change inside a view: `act` runs in the page; `done` is a predicate polled every frame
    const timeAct = async (phase, label, act, done, arg) => {
      const t0 = await page.evaluate(act, arg);
      const t1 = await page.waitForFunction(done, arg, { timeout: 30000, polling: "raf" }).then(() => page.evaluate(() => performance.now()));
      record({ phase, label, ms: Math.round(t1 - t0) });
    };
    const idle = () => page.waitForTimeout(400);

    // ---------- every view: first visit, then warm ----------
    const nav = await page.locator('#nav a[href^="#/"]').evaluateAll((ls) => ls.map((a) => ({ href: a.getAttribute("href"), title: a.textContent.trim() })));
    assert.ok(nav.length > 10, `navigation lists ${nav.length} views`);
    // start from a page outside the navigation, so that the first view is a navigation too
    await page.evaluate(() => { location.hash = "#/about"; });
    await settled("about");
    await idle();
    for (const { href, title } of nav) {
      const id = href.slice(2);
      await timeNav("first visit", title, href, id, SIDECAR.has(id) ? { budget: SIDECAR_BUDGET } : {});
      await idle();
    }
    for (const { href, title } of nav) await timeNav("warm", title, href, href.slice(2));

    // ---------- interactions ----------
    await timeNav("warm", "Problems", "#/problems", "problems");
    await timeAct("interaction", "Problems: search 'json' (every keystroke)", () => {
      const i = document.querySelector("#filter");
      const t = performance.now();
      for (const v of ["j", "js", "jso", "json"]) { i.value = v; i.dispatchEvent(new Event("input", { bubbles: true })); }
      return t;
    }, () => /of [\d,]+ matches/.test(document.querySelector("#range")?.textContent || "") &&
      [...document.querySelectorAll("#list tbody tr")].length > 0);
    await timeAct("interaction", "Problems: status filter CTH", () => {
      const s = document.querySelector("#fstatus"); const t = performance.now();
      s.value = "CTH"; s.dispatchEvent(new Event("change", { bubbles: true })); return t;
    }, () => { const b = [...document.querySelectorAll("#list .st")]; return b.length > 0 && b.every((e) => e.dataset.display === "CTH") && !window.explore.busy; });
    await timeAct("interaction", "Problems: sort by title", () => {
      const b = [...document.querySelectorAll("#list th button")].find((x) => /title/.test(x.textContent)); const t = performance.now(); b.click(); return t;
    }, () => /sort=title/.test(location.hash) && !window.explore.busy);
    await timeAct("interaction", "Problems: clear filters, next page", () => {
      const t = performance.now(); location.hash = "#/problems?page=2"; return t;
    }, () => /rows 101–/.test(document.querySelector("#range")?.textContent || "") && !window.explore.busy);
    await timeNav("warm", "Browse", "#/browse", "browse");
    await timeAct("interaction", "Browse: status OPN", () => {
      const c = document.querySelector('#bfilter input[name=status][value=OPN]'); const t = performance.now(); c.click(); return t;
    }, () => /match the filter/.test(document.querySelector("#bsummary")?.textContent || "") && !window.explore.busy);
    await timeNav("warm", "Summary", "#/summary", "summary");
    await timeAct("interaction", "Summary: search open problems", () => {
      const i = document.querySelector("#open-search"); const t = performance.now();
      i.value = "max2"; i.dispatchEvent(new Event("input", { bubbles: true })); return t;
    }, () => /matching/.test(document.querySelector("#open-count")?.textContent || ""));
    await timeNav("warm", "SQL", "#/sql", "sql");
    await timeAct("interaction", "SQL: run a starter query", () => {
      const b = [...document.querySelectorAll(".examples .chip")].find((x) => /SZS/.test(x.textContent)); const t = performance.now(); b.click(); return t;
    }, () => /statuses by|status/i.test(document.querySelector("#sqlout thead")?.textContent || "") && !!document.querySelector("#sqlout tbody td"));
    await timeAct("interaction", "Command palette: open", () => {
      const t = performance.now();
      document.dispatchEvent(new KeyboardEvent("keydown", { key: "k", metaKey: true, ctrlKey: true, bubbles: true })); return t;
    }, () => !!document.querySelector("#palette input"));
    await timeAct("interaction", "Command palette: type 'json_format'", () => {
      const i = document.querySelector("#palette input"); const t = performance.now();
      for (const v of ["j", "json", "json_format"]) { i.value = v; i.dispatchEvent(new Event("input", { bubbles: true })); }
      return t;
    }, () => [...document.querySelectorAll("#palette .palette-item")].some((e) => /json_format/.test(e.textContent)));
    const target = await page.evaluate(() => document.querySelector('#palette .palette-item[aria-selected="true"] .pi-label')?.textContent || "");
    {
      const t0 = await page.evaluate(() => { const t = performance.now(); document.querySelector("#palette input").dispatchEvent(new KeyboardEvent("keydown", { key: "Enter", bubbles: true })); return t; });
      const p = await settled(null);
      record({ phase: "drill-down", label: `Palette → ${target.slice(0, 32)}`, ms: Math.round(p.at - t0), from: p.from });
    }

    // ---------- drill-downs (a link is hovered first, as a pointer does before a click) ----------
    const drill = async (label, listHref, listId, selector, id, ready) => {
      await timeNav("warm", listId, listHref, listId);
      const link = page.locator(selector).first();
      await link.hover();
      await page.waitForTimeout(250);
      const t0 = await page.evaluate((sel) => { const t = performance.now(); document.querySelector(sel).click(); return t; }, selector);
      const p = await settled(id);
      if (ready) await page.waitForSelector(ready, { timeout: 30000 });
      record({ phase: "drill-down", label, ms: Math.round(p.at - t0), from: p.from });
    };
    await drill("Problems → a problem page", "#/problems", "problems", '#list td a[href^="#/problem/"]', "problem", "#main #answers");
    await drill("Summary → an open problem", "#/summary", "summary", '#open-results a[href^="#/problem/"]', "problem", "#main #answers");
    await drill("Artifacts → an artifact page", "#/artifacts", "artifacts", '#list td a[href^="#/artifact/"]', "artifact", "#main dl");
    await drill("Values → a value page", "#/values", "values", '#list td a[href^="#/value/"]', "value", "#main dl");
    await drill("Formats → a format page", "#/formats", "formats", '#list td a[href^="#/format/"]', "format", "#main dl");
    await drill("Browse → a namespace", "#/browse", "browse", "#bnamespaces td.ns-name a", "browse", "#bsummary");
    if (await page.locator('#nav a[href="#/wasm"]').count()) await drill("Wasm → a module or component", "#/wasm", "wasm", '#main a[href^="#/wasm-module/"], #main a[href^="#/wasm-component/"]', null, null).catch((e) => console.log("wasm drill-down:", e.message));

    // ---------- Back and Forward ----------
    await timeAct("history", "Back", () => { const t = performance.now(); history.back(); return t; }, () => !window.explore.busy && window.explore.hash === location.hash);
    await timeAct("history", "Forward", () => { const t = performance.now(); history.forward(); return t; }, () => !window.explore.busy && window.explore.hash === location.hash);


    return await page.evaluate(() => window.ExploreApp.queryStats());
  } finally {
    await context.close();
  }
}

let browser;
try {
  for (let i = 0; i < 50; i++) {
    if (await fetch(base, { method: "HEAD" }).then((r) => r.ok, () => false)) break;
    await new Promise((r) => setTimeout(r, 100));
  }
  browser = await pw.chromium.launch({ executablePath: process.env.CHROME ||
    (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome") ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });
  const errors = { console: [], page: [], requests: [], external: [] };
  // A slow measurement fails the gate only when a second fresh pass reproduces it (CI runners
  // share their CPUs); every measurement of both passes is in the report.
  let queries = await measurePass(browser, errors, record);
  if (problems.length) {
    const first = new Set(problems.map((p) => p.split(":")[0]));
    console.log(`${problems.length} over budget; measuring again in a fresh browser`);
    problems.length = 0;
    queries = await measurePass(browser, errors, record);
    const again = problems.filter((p) => first.has(p.split(":")[0]));
    problems.length = 0;
    problems.push(...again);
  }
  console.log(`queries: ${JSON.stringify(queries)}`);
  console.log(`errors: ${JSON.stringify(errors)}`);
  if (out) {
    fs.mkdirSync(out, { recursive: true });
    fs.writeFileSync(path.join(out, "perf.json"), JSON.stringify({ latencyMs: LATENCY, budgetMs: BUDGET, coldBudgetMs: COLD_BUDGET, rows, queries, errors }, null, 1));
    fs.writeFileSync(path.join(out, "perf.md"), `| phase | measurement | ms | budget | answered from |\n|---|---|---:|---:|---|\n` +
      rows.map((r) => `| ${r.phase} | ${r.label} | ${r.ms} | ${r.budget ?? BUDGET} | ${r.from || ""} |`).join("\n") + "\n");
  }
  assert.deepEqual(errors.page, [], "uncaught page errors");
  assert.deepEqual(errors.console, [], "console errors");
  assert.deepEqual(errors.requests, [], "failed or 4xx/5xx requests");
  assert.deepEqual(errors.external, [], "requests to other origins");
  assert.deepEqual(problems, [], `measurements over budget (${LATENCY} ms per request)`);
  console.log(`all ${rows.length} measurements within budget at ${LATENCY} ms per request`);
} finally {
  await browser?.close();
  server.kill();
  fs.rmSync(tmp, { recursive: true, force: true });
}
