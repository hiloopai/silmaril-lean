// Record the statements each view runs on its first rendering, for `sil project explore` to
// answer at build time (explore/hot-queries.json; explore_data.rs). Each route is opened in a
// fresh page, so its statements are those of a cold visit.
//
//   node record-hot-queries.mjs SITE_DIR [OUT_JSON]   (SITE_DIR: a `make pages` output)
//
// The manifest holds statements only, no results: `sil project explore` runs them on the database
// it writes the page for, so a manifest recorded on one database is correct (if less complete)
// for another. Statements that fail there (tables it lacks) are skipped.
import { spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const pw = await import(process.env.PLAYWRIGHT_CORE || "/usr/local/lib/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const site = path.resolve(process.argv[2]);
const out = path.resolve(process.argv[3] || path.join(here, "../../src/project/explore/hot-queries.json"));
const port = 8840 + (process.pid % 100);
const srv = spawn("python3", ["-I", path.join(here, "pages_server.py"), "--root", site, "--port", String(port),
  "--log", path.join(os.tmpdir(), "record_requests.jsonl")], { stdio: "ignore" });
// Top-level views, the routes they open with, and a few detail pages people open first.
const EXTRA = ["#/schema", "#/about", "#/statuses"];
// What people do first on some views, recorded with the view's own statements.
const AFTER = {
  // the SQL console's starter queries (fixed statements, some reading whole tables)
  "#/sql": async (page) => {
    const chips = page.locator(".examples .chip");
    for (let i = 0, n = await chips.count(); i < n; i++) {
      await chips.nth(i).click();
      await page.waitForFunction(() => !document.querySelector("#sqlout.stale") && !!document.querySelector("#sqlout .result, #sqlout .callout, #sqlout p"),
        null, { timeout: 120000 });
    }
  },
};
const browser = await pw.chromium.launch({ executablePath: process.env.CHROME ||
  (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome") ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });
const views = {};
try {
  await new Promise((r) => setTimeout(r, 800));
  const base = `http://127.0.0.1:${port}/index.html`;
  const first = await browser.newPage();
  await first.goto(base + "#/summary");
  await first.waitForFunction(() => window.explore?.ready && !window.explore.busy, null, { timeout: 120000 });
  const nav = await first.locator('#nav a[href^="#/"]').evaluateAll((ls) => ls.map((l) => l.getAttribute("href")));
  const root = await first.evaluate(() => (window.ExploreLegacy.tables().has("projects")
    ? window.ExploreLegacy.backend().query("SELECT root FROM projects WHERE origin = 'local' AND root <> '' ORDER BY name LIMIT 1").then((r) => r[0]?.root) : null));
  await first.close();
  const routes = [...new Set([...nav, ...EXTRA, ...(root ? [`#/problem/${encodeURIComponent(root)}`] : [])])];
  for (const href of routes) {
    const id = href.replace(/^#\//, "").split("/")[0];
    // The graph's initial SQL is generated from the database by explore_data::graph_queries.
    if (id === "graph") continue;
    const ctx = await browser.newContext();
    const page = await ctx.newPage();
    // open the database on an empty route, then record the route's own rendering
    await page.goto(base + "?data=on#/about");
    await page.waitForFunction(() => window.explore?.ready && !window.explore.busy, null, { timeout: 120000 });
    await page.evaluate(() => window.ExploreApp.record(true));
    await page.evaluate((h) => { location.hash = h; }, href);
    await page.waitForFunction((id) => window.explore.view === id && !window.explore.busy, id, { timeout: 120000 })
      .catch(() => console.log(`${href}: did not settle in 120 s`));
    await page.waitForTimeout(300);
    if (AFTER[href]) await AFTER[href](page);
    const statements = await page.evaluate(() => window.ExploreApp.recorded());
    const arg = decodeURIComponent(href.replace(/^#\/[^/]*\/?/, ""));
    const key = id + (arg ? "/" + arg : "");
    const seen = new Set();
    views[key] = statements.filter((s) => { const k = s.kind + "\0" + s.sql + "\0" + JSON.stringify(s.params); return !seen.has(k) && seen.add(k); });
    // These views bind every name in the preceding result, in order. Record the
    // source column so changing the registry doesn't invalidate the next query.
    for (const s of views[key]) {
      if (key === "logics" && s.sql.includes("WHERE system IN (?")) s.paramsFromPrevious = "name";
      if (key === "systems" && s.sql.includes("WHERE i.problem IN (?")) s.paramsFromPrevious = "problem";
      if (s.paramsFromPrevious) {
        s.sql = s.sql.replace(/\(\?(,\?)*\)/, "($)");
        delete s.params;
      }
    }
    console.log(`${key}: ${views[key].length} statements`);
    await ctx.close();
  }
} finally {
  await browser.close();
  srv.kill();
}
const sorted = Object.fromEntries(Object.keys(views).sort().map((k) => [k, views[k]]));
fs.writeFileSync(out, JSON.stringify({ format: "silmaril.explore-hot-queries.v1", views: sorted }, null, 1) + "\n");
console.log(`wrote ${out}`);
