// The explorer's look in both themes, in Chromium: the Hiloop workspace tokens on screen (canvas,
// surface, selected, system fonts and no font file), the theme chosen before the first frame (the
// viewer's `prefers-color-scheme`, or a stored mode that overrides it: no flash of the other
// theme), the theme menu (System, Light, Dark; kept across a reload), the problem graph drawn in
// the tokens of the theme on screen (no inverting filter) and restyled in place when the theme
// changes, and every text on every view of the navigation, the command palette, the SQL console
// and the narrow-screen drawer at the WCAG AA contrast (4.5:1, 3:1 for large text) against what is
// behind it, in light and in dark.
//
//   node theme.mjs SITE_DIR [SHOTS_DIR]     (SITE_DIR: a `make pages` output)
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
assert.ok(fs.existsSync(path.join(site, "index.html")), "usage: node theme.mjs SITE_DIR [SHOTS_DIR]");
const port = 9900 + (process.pid % 40);
const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "explore-theme-"));
const server = spawn("python3", ["-I", path.join(here, "pages_server.py"), "--root", site, "--port", String(port),
  "--log", path.join(tmp, "requests.jsonl")], { stdio: "ignore" });
const base = `http://127.0.0.1:${port}/index.html`;
const KEY = "silmaril-explore-theme";
// workspace-theme.css: the canvas, panel and selected-row colours of each mode
const TOKENS = {
  light: { canvas: "rgb(244, 244, 243)", surface: "rgb(251, 251, 250)", selected: "rgb(223, 222, 219)", ink: "rgb(25, 25, 26)" },
  dark: { canvas: "rgb(13, 13, 14)", surface: "rgb(22, 22, 24)", selected: "rgb(44, 44, 49)", ink: "rgb(237, 237, 235)" },
};
const fails = [];
const check = (ok, what) => { console.log((ok ? "ok   " : "FAIL ") + what); if (!ok) fails.push(what); };

// Every text node's element against the colour behind it (composited through translucent layers).
function contrastAudit(scope) {
  const parse = (c) => {
    let m = /^rgba?\(([^)]+)\)$/.exec(c);
    if (m) { const p = m[1].split(/[\s,/]+/).filter(Boolean).map(Number); return [p[0], p[1], p[2], p.length > 3 ? p[3] : 1]; }
    m = /^color\(srgb ([^)]+)\)$/.exec(c);
    if (m) { const p = m[1].split(/[\s/]+/).filter(Boolean).map(Number); return [p[0] * 255, p[1] * 255, p[2] * 255, p.length > 3 ? p[3] : 1]; }
    return null;
  };
  const over = (top, under) => { const a = top[3]; return [0, 1, 2].map((i) => top[i] * a + under[i] * (1 - a)).concat(1); };
  const lum = (c) => { const f = (v) => { v /= 255; return v <= 0.03928 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4; }; return 0.2126 * f(c[0]) + 0.7152 * f(c[1]) + 0.0722 * f(c[2]); };
  const ratio = (a, b) => { const x = lum(a), y = lum(b); return (Math.max(x, y) + 0.05) / (Math.min(x, y) + 0.05); };
  const behind = (el) => {
    const layers = [];
    for (let e = el; e; e = e.parentElement) {
      const cs = getComputedStyle(e);
      if (cs.backgroundImage !== "none" && e.tagName !== "SELECT") return null; // a gradient or picture: not judged here
      const c = parse(cs.backgroundColor);
      if (c && c[3] > 0) { layers.push(c); if (c[3] >= 1) break; }
    }
    let under = layers.length && layers[layers.length - 1][3] >= 1 ? layers.pop() : parse(getComputedStyle(document.documentElement).backgroundColor) || [255, 255, 255, 1];
    for (let i = layers.length - 1; i >= 0; i--) under = over(layers[i], under);
    return under;
  };
  const describe = (el) => el.tagName.toLowerCase() + (el.id ? "#" + el.id : "") +
    (typeof el.className === "string" && el.className.trim() ? "." + el.className.trim().split(/\s+/).join(".") : "");
  const out = [];
  let checked = 0;
  const seen = new Set();
  const root = document.querySelector(scope) || document.body;
  const walker = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);
  while (walker.nextNode()) {
    const t = walker.currentNode;
    if (!t.nodeValue.trim()) continue;
    const el = t.parentElement;
    if (!el || seen.has(el)) continue;
    seen.add(el);
    if (el.closest(".sr-only, script, style, noscript, svg, canvas, .skel, [hidden], #cy, #wcy, #lgcy, #mcy, .domtree, .doc-mermaid, option")) continue;
    const box = el.getBoundingClientRect();
    if (!box.width || !box.height) continue;
    const cs = getComputedStyle(el);
    if (cs.visibility !== "visible") continue;
    // WCAG leaves inactive controls out; a fading (stale) region is in transition
    let skip = false;
    for (let e = el; e && !skip; e = e.parentElement) skip = Number(getComputedStyle(e).opacity) < 1 || !!e.matches?.(":disabled");
    if (skip) continue;
    const fg = parse(cs.color), bg = behind(el);
    if (!fg || !bg) continue;
    const ink = fg[3] < 1 ? over(fg, bg) : fg;
    const size = parseFloat(cs.fontSize), large = size >= 24 || (size >= 18.66 && Number(cs.fontWeight) >= 700);
    const need = large ? 3 : 4.5, r = ratio(ink, bg);
    checked++;
    if (r < need - 0.005) out.push(`${describe(el)} “${t.nodeValue.trim().slice(0, 32)}” ${cs.color} on rgb(${bg.slice(0, 3).map(Math.round).join(", ")}) = ${r.toFixed(2)}:1 < ${need}`);
  }
  return { checked, fails: out };
}

let browser;
try {
  for (let i = 0; i < 50; i++) {
    if (await fetch(base, { method: "HEAD" }).then((r) => r.ok, () => false)) break;
    await new Promise((r) => setTimeout(r, 100));
  }
  browser = await pw.chromium.launch({ executablePath: process.env.CHROME ||
    (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome") ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });

  // 1. The first frame is drawn in the right theme: the viewer's, or the stored mode over it.
  for (const [scheme, stored, want] of [["light", null, "light"], ["dark", null, "dark"], ["light", "dark", "dark"], ["dark", "light", "light"]]) {
    const context = await browser.newContext({ viewport: { width: 1280, height: 800 }, colorScheme: scheme });
    await context.addInitScript(([key, stored]) => {
      if (stored) localStorage.setItem(key, stored); else localStorage.removeItem(key);
      const probe = window.__themeProbe = { atBody: null, frame: null, seen: [] };
      new MutationObserver((records) => {
        for (const r of records) if (r.type === "attributes" && r.target === document.documentElement) probe.seen.push(document.documentElement.dataset.theme || "");
        if (document.body && !probe.atBody) {
          probe.atBody = document.documentElement.dataset.theme || "";
          requestAnimationFrame(() => {
            probe.frame = { theme: document.documentElement.dataset.theme, bg: getComputedStyle(document.body).backgroundColor, sheets: document.styleSheets.length };
          });
        }
      }).observe(document, { childList: true, subtree: true, attributes: true, attributeFilter: ["data-theme", "class"] });
    }, [KEY, stored]);
    const page = await context.newPage();
    await page.goto(base + "#/summary");
    await page.waitForFunction(() => window.explore?.ready && !window.explore.busy && window.__themeProbe.frame, null, { timeout: 60000 });
    const probe = await page.evaluate(() => window.__themeProbe);
    const metas = await page.evaluate(() => [...document.querySelectorAll('meta[name="theme-color"]')].map((m) => m.content));
    check(probe.atBody === want && probe.frame.theme === want && probe.frame.bg === TOKENS_CANVAS(want) && probe.seen.every((t) => t === want),
      `first frame: system ${scheme}, stored ${stored ?? "none"} → ${probe.frame.theme} (${probe.frame.bg}) before the body; the theme never changed after (${[...new Set(probe.seen)].join(",")})`);
    check(metas.every((m) => m === (stored ? TOKENS_HEX(want) : m)), `browser chrome colour follows the ${stored ? "chosen" : "system"} theme: ${metas.join(", ")}`);
    await context.close();
  }

  // 2. Each mode: the tokens, the menu, every view's contrast, the palette, SQL and the drawer.
  for (const scheme of ["light", "dark"]) {
    const context = await browser.newContext({ viewport: { width: 1440, height: 900 }, colorScheme: scheme });
    const errors = [], fonts = [];
    context.on("console", (m) => { if (m.type() === "error") errors.push(`console: ${m.text()}`); });
    context.on("weberror", (e) => errors.push(`page: ${e.error().message}`));
    context.on("response", (r) => { if (r.status() >= 400) errors.push(`HTTP ${r.status()}: ${r.url()}`); });
    context.on("request", (r) => {
      const u = new URL(r.url());
      if (/^https?:$/.test(u.protocol) && u.host !== `127.0.0.1:${port}`) errors.push(`other origin: ${r.url()}`);
      if (/\.(woff2?|ttf|otf)(\?|$)/.test(u.pathname) || r.resourceType() === "font") fonts.push(r.url());
    });
    const page = await context.newPage();
    const settle = (h) => page.waitForFunction((h) => {
      const s = window.explore;
      return s?.ready && !s.busy && s.hash === location.hash && (!h || location.hash.startsWith(h));
    }, h, { timeout: 60000 });
    const shot = async (name) => { if (shots) { fs.mkdirSync(shots, { recursive: true }); await page.screenshot({ path: path.join(shots, `${scheme}-${name}.png`) }); } };
    const choose = async (label) => {
      await page.getByRole("button", { name: /^Theme:/ }).click();
      await page.getByRole("menuitemradio", { name: label }).click();
    };
    await page.goto(base + "#/summary");
    await settle("#/summary");
    const t = TOKENS[scheme];
    const look = await page.evaluate(() => {
      const bg = (s) => { const e = document.querySelector(s); return e ? getComputedStyle(e).backgroundColor : null; };
      return {
        theme: document.documentElement.dataset.theme, mode: document.documentElement.dataset.themeMode,
        canvas: bg("body"), sidebar: bg(".sidebar"), header: bg(".topbar"), on: bg("#nav a.on"),
        ink: getComputedStyle(document.body).color, font: getComputedStyle(document.body).fontFamily,
        mark: getComputedStyle(document.querySelector(".brand-mark")).color, faces: document.fonts.size,
      };
    });
    check(look.theme === scheme && look.mode === "system", `${scheme}: the system mode resolves to ${look.theme}`);
    check(look.canvas === t.canvas && look.header === t.canvas && look.sidebar === t.surface && look.on === t.selected && look.ink === t.ink,
      `${scheme}: tokens on screen: canvas ${look.canvas}, sidebar ${look.sidebar}, header ${look.header}, selected ${look.on}, ink ${look.ink}`);
    check(look.font.startsWith("ui-sans-serif") && look.faces === 0, `${scheme}: system fonts (${look.font.split(",")[0]}), ${look.faces} font faces`);
    check(look.mark === (scheme === "dark" ? "rgb(234, 234, 230)" : "rgb(18, 18, 17)"), `${scheme}: the autoresearch mark in ${look.mark}`);

    // every view of the navigation, then a problem page, the palette and the SQL console
    const routes = await page.locator('#nav a[href^="#/"]').evaluateAll((ls) => ls.map((a) => a.getAttribute("href")));
    const audit = async (label, scope = "body") => {
      const r = await page.evaluate(contrastAudit, scope);
      check(r.fails.length === 0, `${scheme} ${label}: ${r.checked} texts at AA contrast${r.fails.length ? `; ${r.fails.length} below: ${r.fails.slice(0, 6).join(" | ")}` : ""}`);
    };
    for (const href of routes) {
      await page.locator(`#nav a[href="${href}"]`).click();
      await settle(href);
      await page.waitForTimeout(href === "#/graph" ? 600 : 80);
      await audit(href);
    }

    // the problem graph: drawn in the tokens of the theme on screen, with no filter over its canvas,
    // and restyled in place (the same graph, not drawn again) when the theme menu changes the theme
    const other = scheme === "dark" ? "light" : "dark";
    await page.evaluate(() => { location.hash = "#/graph"; });
    await settle("#/graph");
    await page.waitForFunction(() => typeof cy !== "undefined" && cy && cy.nodes().length > 0 && document.querySelector("#cy canvas"), null, { timeout: 60000 });
    const graphLook = () => page.evaluate(() => {
      const probe = document.body.appendChild(document.createElement("i"));
      const tok = (name) => { probe.style.color = `var(${name})`; return getComputedStyle(probe).color; };
      const want = { surface: tok("--color-surface"), ink: tok("--color-ink"), linkSoft: tok("--color-link-soft"), link: tok("--color-link"), gray: tok("--color-label-gray") };
      probe.remove();
      const rgb = (c) => (String(c).match(/[\d.]+/g) || []).slice(0, 3).map(Number).join(",");
      const node = cy.nodes().filter((n) => !n.data("group") && !n.data("stack") && !n.data("att"))[0];
      const group = cy.nodes("[group = 1][root = 0]")[0];
      const edge = cy.edges().filter((e) => e.data("kind") !== "refute" && e.data("kind") !== "instance")[0];
      const got = {
        surface: node && node.style("background-color"), ink: node && node.style("color"),
        linkSoft: group && group.style("background-color"), link: group && group.style("border-color"), gray: edge && edge.style("line-color"),
      };
      return {
        theme: document.documentElement.dataset.theme, filter: getComputedStyle(document.querySelector("#cy canvas")).filter,
        font: node ? String(node.style("font-family")).split(",")[0].trim() : null,
        mismatched: Object.keys(want).filter((k) => !got[k] || rgb(got[k]) !== rgb(want[k])).map((k) => `${k} ${got[k]} ≠ ${want[k]}`),
        want: Object.values(want).map(rgb).join(" "),
      };
    });
    const drawn = await graphLook();
    check(drawn.theme === scheme && drawn.filter === "none" && drawn.font === "ui-sans-serif" && !drawn.mismatched.length,
      `${scheme}: the problem graph in the ${scheme} tokens (filter ${drawn.filter}, font ${drawn.font}${drawn.mismatched.length ? "; " + drawn.mismatched.join(", ") : ""})`);
    await page.evaluate(() => { window.__graphBefore = cy; });
    await choose(other === "light" ? "Light" : "Dark");
    await page.waitForFunction((o) => document.documentElement.dataset.theme === o, other);
    const restyled = await graphLook();
    const same = await page.evaluate(() => cy === window.__graphBefore);
    check(same && restyled.theme === other && restyled.filter === "none" && !restyled.mismatched.length && restyled.want !== drawn.want,
      `${scheme}: the theme menu's ${other} restyles the same graph in place (same ${same}${restyled.mismatched.length ? "; " + restyled.mismatched.join(", ") : ""})`);
    await choose("System");
    await page.waitForFunction((s) => document.documentElement.dataset.theme === s, scheme);
    await page.goto(base + "#/problems");
    await settle("#/problems");
    const first = await page.locator('#list td a[href^="#/problem/"]').first().getAttribute("href");
    await page.evaluate((h) => { location.hash = h; }, first);
    await settle("#/problem/");
    await page.waitForFunction(() => !document.querySelector(".body-skeleton"));
    await audit("a problem page");
    await shot("problem");
    await page.keyboard.press("ControlOrMeta+k");
    await page.waitForSelector("#palette input");
    await page.keyboard.type("json");
    await page.waitForFunction(() => document.querySelectorAll("#palette .palette-item").length > 3);
    const pal = await page.evaluate(() => getComputedStyle(document.querySelector("#palette")).backgroundColor);
    check(pal === (scheme === "dark" ? "rgb(30, 30, 33)" : "rgb(255, 255, 255)"), `${scheme}: the palette on the popover colour ${pal}`);
    await page.waitForFunction(() => document.querySelector(".palette-scrim").getAnimations({ subtree: true }).every((a) => a.playState !== "running"));
    await audit("the command palette", "#palette");
    await shot("palette");
    await page.keyboard.press("Escape");
    await page.goto(base + "#/sql");
    await settle("#/sql");
    await page.fill("#sqltext", "SELECT name, kind FROM problems ORDER BY name LIMIT 7");
    await page.focus("#sqltext");
    await page.keyboard.press("ControlOrMeta+Enter");
    await page.waitForFunction(() => document.querySelectorAll("#sqlout tbody tr").length === 7);
    await audit("the SQL console with a result");
    await shot("sql");

    // the theme menu: each choice applies at once and outlives a reload; System follows the viewer
    await choose(other === "light" ? "Light" : "Dark");
    const picked = await page.evaluate((k) => ({ theme: document.documentElement.dataset.theme, stored: localStorage.getItem(k), bg: getComputedStyle(document.body).backgroundColor }), KEY);
    check(picked.theme === other && picked.stored === other && picked.bg === TOKENS[other].canvas, `${scheme}: the menu's ${other} applies at once (${picked.bg}) and is stored`);
    await page.reload();
    await settle();
    check((await page.evaluate(() => document.documentElement.dataset.theme)) === other, `${scheme}: ${other} is kept across a reload`);
    await page.getByRole("button", { name: /^Theme:/ }).click();
    const checked = await page.getByRole("menuitemradio", { checked: true }).innerText();
    check(checked.trim() === (other === "light" ? "Light" : "Dark"), `${scheme}: the menu marks ${checked.trim()} as chosen`);
    await page.keyboard.press("Escape");
    const closed = await page.waitForFunction(() => !document.querySelector('[role="menu"]'), null, { timeout: 2000 }).then(() => true, () => false);
    check(closed && (await page.evaluate(() => document.activeElement?.classList.contains("theme-btn"))), `${scheme}: Escape closes the theme menu and returns focus to its button`);
    await choose("System");
    const back = await page.evaluate((k) => ({ theme: document.documentElement.dataset.theme, stored: localStorage.getItem(k) }), KEY);
    check(back.theme === scheme && back.stored === null, `${scheme}: System follows the viewer again (${back.theme}) and forgets the choice`);
    await page.emulateMedia({ colorScheme: other });
    await page.waitForFunction((o) => document.documentElement.dataset.theme === o, other);
    check(true, `${scheme}: in System mode the page follows a change of the viewer's preference to ${other}`);
    await page.emulateMedia({ colorScheme: scheme });
    check(!fonts.length, `${scheme}: no font file requested (${fonts.slice(0, 3).join(", ")})`);
    check(!errors.length, `${scheme}: no errors (${errors.slice(0, 5).join("; ")})`);
    await context.close();

    // the drawer on a phone
    const phone = await browser.newContext({ viewport: { width: 390, height: 844 }, colorScheme: scheme, isMobile: true, hasTouch: true });
    const p2 = await phone.newPage();
    await p2.goto(base + "#/summary");
    await p2.waitForFunction(() => window.explore?.ready && !window.explore.busy, null, { timeout: 60000 });
    await p2.getByRole("button", { name: "Browse views" }).click();
    await p2.waitForFunction(() => getComputedStyle(document.querySelector(".sidebar")).visibility === "visible");
    const drawer = await p2.evaluate(() => getComputedStyle(document.querySelector(".sidebar")).backgroundColor);
    const r = await p2.evaluate(contrastAudit, ".sidebar");
    check(drawer === t.surface && !r.fails.length, `${scheme} phone: the drawer on the surface colour (${drawer}); ${r.checked} texts at AA contrast${r.fails.length ? ": " + r.fails.slice(0, 4).join(" | ") : ""}`);
    if (shots) await p2.screenshot({ path: path.join(shots, `${scheme}-phone-drawer.png`) });
    await phone.close();
  }
} finally {
  await browser?.close();
  server.kill();
  fs.rmSync(tmp, { recursive: true, force: true });
}
if (fails.length) { console.log(`${fails.length} failed`); process.exit(1); }
console.log("all ok");

function TOKENS_CANVAS(theme) { return TOKENS[theme].canvas; }
function TOKENS_HEX(theme) { return theme === "dark" ? "#0d0d0e" : "#f4f4f3"; }
