// The page under any name, at a host's root or below it, served as the Hosted CAS gateway serves a
// published release (pages_server.py --release-root: `x-cas-release-root` at the site paths, the
// same files immutable under `/_cas/releases/<release>/`). For `index.html`, and for `explore.html`
// beside a site's own landing page (with `--home-href`), at the root and in a subdirectory, in
// Chromium: the shell starts, its first view comes from explore-data/ (checked against the
// database), every asset loads from next to the page, the database is read through the release it
// was published in, the range cache registers for the page's directory, and views of the shell and
// of the runtime, a problem page and a SQL query work. The header's home control is the quiet
// control the design draws, and a long problem name wraps between its segments, never inside one,
// with the header fitting the screen, at a desktop, a tablet and a phone width.
//
//   node entry.mjs SILMARIL_PROJECT_BINARY [SHOTS_DIR]
import { checkLeanInstances } from "./lean-instances.mjs";
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const pw = await import(process.env.PLAYWRIGHT_CORE || "/usr/local/lib/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const binary = path.resolve(process.argv[2] || "");
const shots = process.argv[3] && path.resolve(process.argv[3]);
assert.ok(fs.existsSync(binary), "usage: node entry.mjs SILMARIL_PROJECT_BINARY [SHOTS_DIR]");
const RELEASE = "bafkr4ientryreleasefixture";
// a problem name longer than any column: it wraps between its segments
const LONG_NAME = "ok." + "LongNamespace.".repeat(14) + "OpenProblem";
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "explore-entry-"));
const fails = [];
const check = (ok, what) => { console.log((ok ? "ok   " : "FAIL ") + what); if (!ok) fails.push(what); };

// a project database next to each page
function site(dir, page, landing, args = []) {
  fs.mkdirSync(dir, { recursive: true });
  const db = path.join(dir, "project.sqlite");
  execFileSync("python3", ["-I", "-c", `
import pathlib, sqlite3, sys
with sqlite3.connect(sys.argv[1]) as c:
    c.executescript(pathlib.Path(sys.argv[2]).read_text())
    c.execute("""INSERT INTO problems(sid, name, kind, arity, module, origin, detached, title)
                 VALUES (?, ?, 'prop', 0, ?, 'local', 0, ?)""",
              ("d" * 64, sys.argv[3],
               "Fixture." + "LongNamespace." * 14 + "Module", "A readable title for the long problem name"))
`, db, path.join(here, "../project/ok/project.sql"), LONG_NAME]);
  if (landing) fs.writeFileSync(path.join(dir, "index.html"), landing);
  execFileSync(binary, ["explore", "--db", db, "--out", path.join(dir, page), ...args], { stdio: ["ignore", "ignore", "inherit"] });
}
const LANDING = "<!doctype html><title>landing</title><p>The site's own landing page.</p>\n";
const rootA = path.join(tmp, "a"), rootB = path.join(tmp, "b");
site(rootA, "index.html");
site(rootB, "explore.html", LANDING, ["--home-href", "./"]);
site(path.join(rootB, "sub"), "explore.html", LANDING, ["--home-href", "./", "--home-label", "Project home"]);

const servers = [];
async function serve(root, port) {
  const log = path.join(tmp, `requests-${port}.jsonl`);
  servers.push(spawn("python3", ["-I", path.join(here, "pages_server.py"), "--root", root, "--port", String(port),
    "--log", log, "--release-root", RELEASE, "--latency-ms", "30"], { stdio: "ignore" }));
  for (let i = 0; i < 100; i++) {
    if (await fetch(`http://127.0.0.1:${port}/`, { method: "HEAD" }).then((r) => r.ok, () => false)) return;
    await new Promise((r) => setTimeout(r, 50));
  }
  throw new Error(`no server on ${port}`);
}
const portA = 9700 + (process.pid % 50), portB = portA + 50;

let browser;
try {
  await serve(rootA, portA);
  await serve(rootB, portB);
  browser = await pw.chromium.launch({ executablePath: process.env.CHROME ||
    (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome") ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });
  const cases = [
    { name: "index.html at the root", origin: `http://127.0.0.1:${portA}`, page: "/", dir: "/" },
    { name: "explore.html beside a landing page", origin: `http://127.0.0.1:${portB}`, page: "/explore.html", dir: "/", home: "Home" },
    { name: "explore.html in a subdirectory", origin: `http://127.0.0.1:${portB}`, page: "/sub/explore.html", dir: "/sub/", home: "Project home" },
  ];
  for (const c of cases) {
    const context = await browser.newContext({ viewport: { width: 1280, height: 800 } });
    const errors = [], requests = [];
    context.on("console", (m) => { if (m.type() === "error") errors.push(`console: ${m.text()}`); });
    context.on("weberror", (e) => errors.push(`page: ${e.error().message}`));
    context.on("requestfailed", (r) => { if (!/ERR_ABORTED/.test(r.failure()?.errorText || "")) errors.push(`failed: ${r.url()}`); });
    context.on("response", (r) => { if (r.status() >= 400) errors.push(`HTTP ${r.status()}: ${r.url()}`); });
    context.on("request", (r) => {
      const u = new URL(r.url());
      if (/^https?:$/.test(u.protocol) && u.origin !== c.origin) errors.push(`other origin: ${r.url()}`);
      requests.push(u);
    });
    const page = await context.newPage();
    const settle = (h) => page.waitForFunction((h) => {
      const s = window.explore;
      return s?.ready && !s.busy && s.hash === location.hash && (!h || location.hash.startsWith(h));
    }, h, { timeout: 60000 });
    await page.goto(c.origin + c.page + "#/summary");
    await settle("#/summary");
    const state = await page.evaluate(() => ({
      painted: window.explore.painted?.from, title: document.querySelector("#main .index-intro h2")?.textContent,
      font: getComputedStyle(document.body).fontFamily.split(",")[0],
    }));
    check(state.painted === "data" && !!state.title && state.font === "ui-sans-serif",
      `${c.name}: the shell's Summary drawn from explore-data/ (${state.painted}, “${state.title}”)`);
    // every asset from next to the page; the database read through the release it was published in
    const db = c.dir + "project.sqlite", pinned = `/_cas/releases/${RELEASE}${c.dir}project.sqlite`;
    const dbReads = () => requests.filter((u) => u.pathname === db || u.pathname === pinned);
    const home = page.locator("header .home-link");
    if (c.home) {
      check(await home.textContent() === c.home && await home.getAttribute("href") === "./",
        `${c.name}: the header has the configured home link`);
      await page.emulateMedia({ colorScheme: "dark" });
      await page.waitForFunction(() => document.documentElement.dataset.theme === "dark");
      check(await home.isVisible(), `${c.name}: the home link is visible in dark mode`);
      // a quiet control: the icon buttons' height and radius, in the muted ink, then a fine rule
      const look = await home.evaluate((a) => {
        const probe = document.body.appendChild(document.createElement("i"));
        probe.style.color = "var(--color-ink-muted)";
        const muted = getComputedStyle(probe).color;
        probe.remove();
        const cs = getComputedStyle(a), rule = a.nextElementSibling;
        return { height: a.getBoundingClientRect().height, color: cs.color, muted, radius: cs.borderTopLeftRadius,
          rule: !!rule?.classList.contains("topbar-divider") && rule.getBoundingClientRect().height > 0 && getComputedStyle(rule).display !== "none" };
      });
      check(look.height === 32 && look.color === look.muted && look.radius === "6px" && look.rule,
        `${c.name}: the home link is a quiet control (${look.height} px tall, ${look.color}, radius ${look.radius}) before a divider (${look.rule})`);
    } else {
      check(await home.count() === 0, `${c.name}: no home link by default`);
    }
    const longRow = page.locator("#open-results tr").filter({ hasText: "A readable title for the long problem name" });
    if (c.home === "Project home") {
      for (const width of [1280, 768, 375]) {
        await page.setViewportSize({ width, height: 800 });
        const layout = await longRow.evaluate((row) => {
          const a = row.querySelector('a[href^="#/problem/"]');
          // the character before each line break of the name (its lines, read from each character's box)
          const breaks = [], range = document.createRange(), walk = document.createTreeWalker(a, NodeFilter.SHOW_TEXT);
          let top = null, last = "";
          while (walk.nextNode()) {
            const t = walk.currentNode;
            for (let i = 0; i < t.length; i++) {
              range.setStart(t, i);
              range.setEnd(t, i + 1);
              const r = range.getBoundingClientRect();
              if (top !== null && r.top > top + 2) breaks.push(last);
              top = r.top;
              last = t.data[i];
            }
          }
          const sel = getSelection();
          range.selectNodeContents(a);
          sel.removeAllRanges();
          sel.addRange(range);
          const copied = sel.toString();
          sel.removeAllRanges();
          return {
            titleWidth: row.lastElementChild.getBoundingClientRect().width,
            tableScrolls: row.closest(".tablebox").scrollWidth > row.closest(".tablebox").clientWidth,
            text: a.textContent, copied, breaks,
          };
        });
        check(layout.titleWidth >= 128 && !layout.tableScrolls, `${c.name}: the Summary title keeps ${Math.round(layout.titleWidth)} px at ${width} px`);
        check(layout.text === LONG_NAME && layout.copied === LONG_NAME && layout.breaks.length > 0 && layout.breaks.every((ch) => ch === "."),
          `${c.name}: the long name wraps ${layout.breaks.length} times at ${width} px, only after a dot (${JSON.stringify(layout.breaks.join(""))}), and reads and copies whole`);
        // the header fits: nothing past its edge, no label cut short, the compact mark at its size
        const header = await page.evaluate(() => {
          const bar = document.querySelector("header.topbar");
          const shown = (e) => e.getClientRects().length > 0 && getComputedStyle(e).visibility === "visible";
          const cut = [...bar.querySelectorAll(".home-link span, .crumbs-bar li > :is(a, span:not(.sep)), .brand-name")]
            .filter((e) => shown(e) && e.scrollWidth > e.clientWidth).map((e) => e.textContent);
          const mark = bar.querySelector(".brand-compact .brand-mark");
          return { overflow: bar.scrollWidth - bar.clientWidth, cut, mark: mark && shown(mark) ? mark.getBoundingClientRect().width : null };
        });
        check(header.overflow <= 0 && !header.cut.length && (width > 1023 || header.mark === 20),
          `${c.name}: the header fits at ${width} px (overflow ${header.overflow} px, cut ${JSON.stringify(header.cut)}, mark ${header.mark} px)`);
      }
      await page.setViewportSize({ width: 1280, height: 800 });
    }
    const beforeGraph = dbReads().length;
    const graphMs = await page.evaluate(async () => {
      const started = performance.now();
      location.hash = "#/graph";
      while (window.explore.busy || window.explore.hash !== "#/graph" || !document.querySelector("#cy canvas")) {
        await new Promise(requestAnimationFrame);
        if (performance.now() - started > 5000) throw new Error("Graph did not finish drawing");
      }
      return Math.round(performance.now() - started);
    });
    const graphReads = dbReads().length - beforeGraph;
    check(await page.inputValue("#gfocus") === "ok.verify" && graphReads === 0 && graphMs < 300,
      `${c.name}: fixture Graph settles in ${graphMs} ms, with ${graphReads} additional SQLite requests`);
    const assets = requests.filter((u) => /\/explore-(assets|data)\//.test(u.pathname));
    check(assets.length > 3 && assets.every((u) => u.pathname.startsWith(c.dir + "explore-") ||
      u.pathname.startsWith(`/_cas/releases/${RELEASE}${c.dir}explore-`)),
      `${c.name}: ${assets.length} assets, all from ${c.dir}`);
    await page.evaluate(() => { location.hash = "#/artifacts"; });
    await settle("#/artifacts");
    const rows = await page.locator("#main table tbody tr").count();
    const reads = dbReads();
    check(rows > 0 && reads.some((u) => u.pathname === pinned) && reads.slice(1).every((u) => u.pathname === pinned),
      `${c.name}: the runtime's Artifacts (${rows} rows) over ${reads.length} database reads, all after the probe under /_cas/releases/${RELEASE}${c.dir}`);
    // the range cache serves the page's directory
    const sw = await page.evaluate(async () => {
      const r = await navigator.serviceWorker.getRegistration();
      return r ? { scope: new URL(r.scope).pathname, script: new URL((r.active || r.installing || r.waiting).scriptURL).pathname } : null;
    });
    check(sw?.scope === c.dir && sw.script === c.dir + "explore-sw.js", `${c.name}: the range cache registered for ${sw?.scope} (${sw?.script})`);
    // a problem page, the native list, and a query
    await page.evaluate(() => { location.hash = "#/problems"; });
    await settle("#/problems");
    const first = await page.locator('#list td a[href^="#/problem/"]').first().getAttribute("href");
    await page.evaluate((h) => { location.hash = h; }, first);
    await settle("#/problem/");
    await page.waitForFunction(() => !document.querySelector(".body-skeleton"), null, { timeout: 60000 });
    check(/Problem/.test(await page.locator("#main h2").first().innerText()), `${c.name}: the problem page ${decodeURIComponent(first.slice(10))}`);
    await page.evaluate(() => { location.hash = "#/sql"; });
    await settle("#/sql");
    await page.fill("#sqltext", "SELECT name FROM problems ORDER BY name LIMIT 3");
    await page.click("#run");
    await page.waitForFunction(() => document.querySelectorAll("#sqlout tbody tr").length === 3, null, { timeout: 60000 });
    check(true, `${c.name}: a SQL query`);
    if (shots) {
      fs.mkdirSync(shots, { recursive: true });
      await page.screenshot({ path: path.join(shots, `entry-${c.name.replace(/[^a-z0-9]+/gi, "-")}.png`) });
    }
    if (c.home) {
      await home.click();
      await page.waitForURL(c.origin + c.dir);
      check(await page.title() === "landing", `${c.name}: the link opens the host's landing page`);
    }
    check(!errors.length, `${c.name}: no errors (${errors.slice(0, 5).join("; ")})`);
    await context.close();
  }
  await checkLeanInstances(browser, binary, rootA, cases[0].origin);
  // the named page left the site's own landing page as it was
  for (const p of ["/", "/sub/"]) {
    const body = await fetch(`http://127.0.0.1:${portB}${p}`).then((r) => r.text());
    check(body === LANDING, `the landing page ${p} is the site's own`);
  }
} finally {
  await browser?.close();
  for (const s of servers) s.kill();
  fs.rmSync(tmp, { recursive: true, force: true });
}
if (fails.length) { console.log(`${fails.length} failed`); process.exit(1); }
console.log("all ok");
