// Every view of the explorer at four screen sizes, in Chromium: each view in the navigation
// renders (no error block, no page or console error, no failed or 4xx/5xx request, no request to
// another origin) and fits the screen (no horizontal scroll of the page), and the shell's
// workflows work: the command palette by keyboard, "/" and Escape, the theme menu (kept across a
// reload), the drawer on narrow screens, Back and Forward, the SQL console (⌘/Ctrl+Enter, an
// error shown in place), and breadcrumbs.
//
//   node walkthrough.mjs SITE_DIR [SHOTS_DIR]     (SITE_DIR: a `make pages` output)
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const pw = await import(process.env.PLAYWRIGHT_CORE || "/usr/local/lib/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const site = path.resolve(process.argv[2] || "");
const shots = process.argv[3] && path.resolve(process.argv[3]);
assert.ok(fs.existsSync(path.join(site, "index.html")), "usage: node walkthrough.mjs SITE_DIR [SHOTS_DIR]");
const port = 9950 + (process.pid % 40);
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "explore-walk-"));
const server = spawn("python3", ["-I", path.join(here, "pages_server.py"), "--root", site, "--port", String(port),
  "--log", path.join(tmp, "requests.jsonl")], { stdio: "ignore" });
const base = `http://127.0.0.1:${port}/index.html`;
// Each size in one of the two themes (the viewer's preference; COLOR_SCHEME=light|dark sets all).
const VIEWPORTS = [
  { name: "desktop", width: 1440, height: 900, scheme: "light" },
  { name: "laptop", width: 1280, height: 800, scheme: "dark" },
  { name: "tablet", width: 768, height: 1024, isMobile: true, hasTouch: true, scheme: "light" },
  { name: "phone", width: 390, height: 844, isMobile: true, hasTouch: true, scheme: "dark" },
].map((v) => ({ ...v, scheme: process.env.COLOR_SCHEME || v.scheme }));
const fails = [];
const check = (ok, what) => { console.log((ok ? "ok   " : "FAIL ") + what); if (!ok) fails.push(what); };

let browser;
try {
  for (let i = 0; i < 50; i++) {
    if (await fetch(base, { method: "HEAD" }).then((r) => r.ok, () => false)) break;
    await new Promise((r) => setTimeout(r, 100));
  }
  browser = await pw.chromium.launch({ executablePath: process.env.CHROME ||
    (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome") ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });
  for (const vp of VIEWPORTS) {
    const context = await browser.newContext({ viewport: { width: vp.width, height: vp.height }, colorScheme: vp.scheme, isMobile: !!vp.isMobile, hasTouch: !!vp.hasTouch });
    console.log(`${vp.name} (${vp.width}×${vp.height}, ${vp.scheme})`);
    const errors = [];
    context.on("console", (m) => { if (m.type() === "error") errors.push(`console: ${m.text()}`); });
    context.on("weberror", (e) => errors.push(`page: ${e.error().message}`));
    context.on("requestfailed", (r) => { if (!/ERR_ABORTED/.test(r.failure()?.errorText || "")) errors.push(`failed: ${r.url()}`); });
    context.on("response", (r) => { if (r.status() >= 400) errors.push(`HTTP ${r.status()}: ${r.url()}`); });
    context.on("request", (r) => { const u = new URL(r.url()); if (/^https?:$/.test(u.protocol) && u.host !== `127.0.0.1:${port}`) errors.push(`other origin: ${r.url()}`); });
    const page = await context.newPage();
    const settle = (h) => page.waitForFunction((h) => {
      const s = window.explore;
      return s?.ready && !s.busy && s.hash === location.hash && (!h || location.hash.startsWith(h));
    }, h, { timeout: 60000 });
    const shot = async (name) => {
      if (!shots) return;
      fs.mkdirSync(path.join(shots, vp.name), { recursive: true });
      await page.screenshot({ path: path.join(shots, vp.name, name + ".png") });
    };
    const overflow = () => page.evaluate(() => document.documentElement.scrollWidth - document.documentElement.clientWidth);
    await page.goto(base + "#/summary");
    await settle("#/summary");
    const narrow = vp.width < 1024;
    // the navigation: visible on wide screens, a drawer behind "Browse views" on narrow ones
    const toggle = page.getByRole("button", { name: "Browse views" });
    check((await page.locator("#nav").isVisible()) === !narrow, `${vp.name}: the navigation is ${narrow ? "a drawer" : "a sidebar"}`);
    const routes = await page.locator('#nav a[href^="#/"]').evaluateAll((ls) => ls.map((a) => a.getAttribute("href")));
    check(routes.length > 10 && routes[0] === "#/summary", `${vp.name}: ${routes.length} views in the navigation`);
    for (const href of routes) {
      if (narrow) { await toggle.click(); await page.locator(`#nav a[href="${href}"]`).click(); }
      else await page.locator(`#nav a[href="${href}"]`).click();
      await settle(href);
      const state = await page.evaluate(() => ({
        err: [...document.querySelectorAll("#main .err")].map((e) => e.textContent.slice(0, 160)),
        text: document.querySelector("#main").innerText.trim().length,
        drawer: document.querySelector("#nav-toggle")?.getAttribute("aria-expanded"),
      }));
      const over = await overflow();
      check(!state.err.length && state.text > 40 && over <= 1 && state.drawer !== "true",
        `${vp.name} ${href}: ${state.text} characters${state.err.length ? `, error: ${state.err.join(" | ")}` : ""}${over > 1 ? `, ${over}px wider than the screen` : ""}`);
      await shot(href.slice(2).replace(/[^a-z0-9-]+/gi, "_"));
    }
    // a detail page and its breadcrumbs
    await page.goto(base + "#/problems");
    await settle("#/problems");
    const first = await page.locator('#list td a[href^="#/problem/"]').first().getAttribute("href");
    await page.evaluate((h) => { location.hash = h; }, first);
    await settle("#/problem/");
    const crumbs = await page.evaluate(() => [...document.querySelectorAll(".crumbs-bar li")].map((l) => l.textContent.replace("/", "").trim()));
    const named = decodeURIComponent(first.slice("#/problem/".length));
    check(narrow || (crumbs[0] === "Problems" && crumbs.at(-1) === named), `${vp.name}: breadcrumbs on a problem page: ${crumbs.join(" / ")}`);
    check(await overflow() <= 1, `${vp.name}: a problem page fits the screen`);
    await shot("problem-page");
    // Back and Forward restore the routes
    await page.goBack();
    await settle("#/problems");
    check((await page.evaluate(() => location.hash)) === "#/problems", `${vp.name}: Back returns to the list`);
    await page.goForward();
    await settle("#/problem/");
    check((await page.evaluate(() => location.hash)) === first, `${vp.name}: Forward returns to the problem`);

    if (vp.name === "desktop") {
      // the command palette: ⌘K opens it, typing searches every problem, Enter opens one, Escape closes
      await page.keyboard.press("ControlOrMeta+k");
      await page.waitForSelector("#palette input");
      await page.keyboard.type("json_format");
      await page.waitForFunction(() => [...document.querySelectorAll("#palette .palette-item")].some((e) => /json_format/.test(e.textContent)));
      await shot("palette");
      await page.keyboard.press("ArrowDown");
      await page.keyboard.press("ArrowUp");
      await page.keyboard.press("Enter");
      await settle();
      check(!(await page.locator("#palette").count()) && /^#\/(problem|value|format)\//.test(await page.evaluate(() => location.hash)),
        `palette: Enter opened ${await page.evaluate(() => location.hash)}`);
      await page.keyboard.press("/");
      await page.waitForSelector("#palette input");
      await page.keyboard.press("Escape");
      check(!(await page.locator("#palette").count()), "palette: / opens it and Escape closes it");
      // the theme menu: the other theme at once, kept across a reload, then the system's again
      const before = await page.evaluate(() => document.documentElement.dataset.theme);
      const other = before === "dark" ? "Light" : "Dark";
      await page.getByRole("button", { name: /^Theme:/ }).click();
      await page.getByRole("menuitemradio", { name: other }).click();
      const after = await page.evaluate(() => document.documentElement.dataset.theme);
      await page.reload();
      await settle();
      check(after === other.toLowerCase() && (await page.evaluate(() => document.documentElement.dataset.theme)) === after, `theme: ${before} → ${after}, kept after a reload`);
      await page.goto(base + "#/summary");
      await settle("#/summary");
      await shot(`summary-${after}`);
      await page.getByRole("button", { name: /^Theme:/ }).click();
      await page.getByRole("menuitemradio", { name: "System" }).click();
      check((await page.evaluate(() => document.documentElement.dataset.theme)) === before, `theme: System returns to the viewer's ${before}`);
      // the SQL console: ⌘/Ctrl+Enter runs, a mistake shows SQLite's message in place
      await page.goto(base + "#/sql");
      await settle("#/sql");
      await page.fill("#sqltext", "SELECT name, kind FROM problems ORDER BY name LIMIT 7");
      await page.focus("#sqltext");
      await page.keyboard.press("ControlOrMeta+Enter");
      await page.waitForFunction(() => document.querySelectorAll("#sqlout tbody tr").length === 7);
      check(/7 rows/.test(await page.locator(".run-meta").innerText()), "sql: Ctrl+Enter runs and reports the row count and time");
      await page.fill("#sqltext", "SELECT nonsense FROM nowhere");
      await page.click("#run");
      await page.waitForSelector("#sqlout .callout-bad");
      check(/no such table/i.test(await page.locator("#sqlout").innerText()), "sql: an error is shown in place");
      await shot("sql-error");
    }
    if (narrow) {
      // the drawer closes on Escape and returns focus to its button
      await toggle.click();
      check((await toggle.getAttribute("aria-expanded")) === "true" && await page.locator("#nav").isVisible(), `${vp.name}: the drawer opens`);
      await page.keyboard.press("Escape");
      check((await toggle.getAttribute("aria-expanded")) === "false", `${vp.name}: Escape closes the drawer`);
    }
    check(!errors.length, `${vp.name}: no errors (${errors.slice(0, 5).join("; ")})`);
    await context.close();
  }
} finally {
  await browser?.close();
  server.kill();
  fs.rmSync(tmp, { recursive: true, force: true });
}
if (fails.length) { console.log(`${fails.length} failed`); process.exit(1); }
console.log("all ok");
