// Exercise the published catalogue over HTTP in a cold Chromium context,
// then repeat the same interactions without reopening SQLite.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { once } from "node:events";
import { mkdtemp, rm } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { discoverTabs, openSummary, playwright, rangeStats, waitForTab, watchDatabase } from "./live-site.mjs";
import { waitForPagesServer } from "./pages-server-ready.mjs";

const site = process.argv[2];
assert.ok(site, "usage: node interaction-performance.mjs <site directory>");
const tmp = await mkdtemp(path.join(os.tmpdir(), "silmaril-interactions-"));
const port = 9300 + process.pid % 500;
const url = `http://127.0.0.1:${port}/`;
const server = spawn("python3", ["-I", fileURLToPath(new URL("pages_server.py", import.meta.url)),
  "--root", site, "--port", String(port), "--log", path.join(tmp, "requests.jsonl")], { stdio: "ignore" });
const stopped = once(server, "exit");
let browser;

try {
  await waitForPagesServer(url);
  browser = await playwright.chromium.launch({ executablePath: process.env.CHROME || playwright.chromium.executablePath() });
  const context = await browser.newContext({ viewport: { width: 1440, height: 1000 } });
  const { history, errors } = watchDatabase(context);
  const page = await context.newPage();
  const network = (offset) => rangeStats([...history.values()].slice(offset).filter(({ synthetic }) => !synthetic));
  const summary = await openSummary(page, url, { timeout: 30_000 });
  const startup = network(0);
  console.log(JSON.stringify({ phase: "cold Summary", elapsedMs: summary.browserMs, range: startup }));
  assert.match(summary.mode, /4096 B pages, 65536 B chunks/);
  assert.ok(startup.requests <= 240, `Summary fetched ${startup.requests} ranges (limit 240)`);

  const tabs = await discoverTabs(page);
  assert.ok(tabs.length > 1, "Missing Explorer navigation tabs");
  const navigate = (href, ms) => page.locator(`#nav a[href=${JSON.stringify(href)}]`).click({ timeout: ms });
  const click = (selector) => (ms) => page.locator(selector).first().click({ timeout: ms });
  const render = (href) => async (ms) => {
    const result = await waitForTab(page, href, ms);
    assert.ok(result.evidence, result.error);
  };
  const visible = (selector) => (ms) => page.locator(selector).first().waitFor({ timeout: ms });
  const query = "silmaril.selftest.languages.json_format_eq_json";
  const match = `#main a[href="#/problem/${query}"]`;

  for (const phase of ["first", "repeat"]) {
    const timeout = phase === "first" ? 5_000 : 3_000;
    async function measure(label, action, wait, firstLimit = 220) {
      const requestLimit = phase === "first" ? firstLimit : 0;
      const offset = history.size, start = performance.now();
      await action(timeout);
      await wait(Math.max(1, timeout - (performance.now() - start)));
      const elapsedMs = performance.now() - start;
      const range = network(offset);
      console.log(JSON.stringify({ phase, label, elapsedMs, range }));
      assert.ok(elapsedMs <= timeout, `${phase} ${label} took ${elapsedMs} ms (limit ${timeout})`);
      assert.ok(range.requests <= requestLimit, `${phase} ${label} fetched ${range.requests} ranges (limit ${requestLimit})`);
    }
    const tab = (href, title, limit) => measure(title, (ms) => navigate(href, ms), render(href), limit);
    await tab("#/browse", "Summary to Browse", 8);
    await measure("Search a problem", (ms) => page.locator("#bfilter input[name=q]").fill(query, { timeout: ms }), visible(match), 32);
    await measure("Open a problem", click(match), visible("#main #answers"), 64);
    await tab("#/artifacts", "Artifacts", 24);
    await measure("Open an artifact row", click('#list td a[href^="#/artifact/"]'), visible("#main dl"), 32);
    await tab("#/sql", "SQL", 8);
    await measure("SQL schema index", click('#main a[href="#/schema"]'), visible('#main a[href="#/schema/objects"]'), 4);
    await measure("Open objects schema", click('#main a[href="#/schema/objects"]'), visible('#main a[href^="#/sql/"]'), 8);
    await measure("Read objects rows", click('#main a[href^="#/sql/"]'), visible("#sqlout tbody td"), 24);
    for (const { href, title } of tabs) {
      if (["#/browse", "#/artifacts", "#/sql"].includes(href)) continue;
      await tab(href, title);
    }
  }
  assert.deepEqual(errors.console, [], "Explorer console errors");
  assert.deepEqual(errors.page, [], "Explorer page errors");
} finally {
  await browser?.close();
  server.kill();
  await stopped;
  await rm(tmp, { recursive: true, force: true });
}
