// Exercise the generated Explorer against a small SQLite fixture and a ref
// that can change between the probe, worker initialization and view reads.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { once } from "node:events";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { existsSync, statSync } from "node:fs";
import { createServer } from "node:http";
import os from "node:os";
import path from "node:path";

const PAGE = 4096;
const ROOT = "/_cas/releases/";
const query = (table) => "#/sql/" + encodeURIComponent(`SELECT value FROM ${table}`);

export async function checkSnapshotRecovery(browser, site) {
  const dir = await mkdtemp(path.join(os.tmpdir(), "explore-recovery-"));
  const files = ["one", "two"].map((version) => path.join(dir, version));
  const viewOffset = Number(execFileSync("python3", ["-I", "-c", `
import sqlite3, sys
for file, version in zip(sys.argv[1:], ["one", "two"]):
    with sqlite3.connect(file) as db:
        db.executescript("""
        PRAGMA page_size = 4096;
        CREATE TABLE meta (key TEXT PRIMARY KEY, value TEXT);
        INSERT INTO meta VALUES ('schema', 'silmaril.project-db.v0.1');
        CREATE TABLE first_view (value TEXT);
        CREATE TABLE later_view (value TEXT);
        """)
        for table in ["first_view", "later_view"]:
            db.execute("INSERT INTO " + table + " VALUES (?)", (version,))
print((db.execute("SELECT rootpage FROM sqlite_master WHERE name = 'first_view'").fetchone()[0] - 1) * 4096)
`, ...files], { encoding: "utf8" }).trim());
  const db = Object.fromEntries(await Promise.all(files.map(async (file) => [path.basename(file), await readFile(file)])));
  const html = await readFile(path.join(site, "index.html"));
  const worker = await readFile(path.join(site, "explore-sw.js"));
  let current = "one", flipAt = null, pin = false, stalledWorker = false;
  const requests = [];
  const server = createServer((req, res) => {
    const { pathname } = new URL(req.url, "http://localhost");
    if (pathname.endsWith("/index.html")) {
      res.writeHead(200, { "Content-Type": "text/html", "Cache-Control": "no-store" }).end(html);
    } else if (pathname.endsWith("/explore-sw.js")) {
      res.writeHead(200, { "Content-Type": "text/javascript" }).end(stalledWorker
        ? 'self.addEventListener("activate", (event) => event.waitUntil(new Promise(() => {})));'
        : worker);
    } else if (pathname.endsWith("/project.sqlite")) {
      const [ , pinned ] = /^\/_cas\/releases\/(one|two)\//.exec(pathname) || [];
      const m = /^bytes=(\d+)-(\d+)$/.exec(req.headers.range || "");
      if (!m) { res.writeHead(200, { "Content-Type": "application/octet-stream" }).end(db[pinned || current]); return; }
      const start = Number(m[1]), end = Number(m[2]);
      if (!pinned && flipAt === start && end - start + 1 >= PAGE) { current = "two"; flipAt = null; }
      const version = pinned || current, data = db[version];
      requests.push({ pathname, start, end, version });
      const headers = { ETag: `"${version}"`, "Content-Range": `bytes ${start}-${end}/${data.length}`,
        "Cache-Control": pinned ? "public, max-age=31536000, immutable" : "no-store" };
      if (pin && !pinned) headers["x-cas-release-root"] = ROOT + version + "/";
      res.writeHead(206, headers).end(data.subarray(start, end + 1));
    } else {
      // the page's own files (explore-assets/, explore-data/), as a static host serves them
      const file = path.join(site, decodeURIComponent(pathname).replace(/^\/(?:_cas\/releases\/(?:one|two)\/)?(?:nested\/)?/, ""));
      if (file.startsWith(site + path.sep) && existsSync(file) && statSync(file).isFile()) {
        const type = file.endsWith(".js") ? "text/javascript" : file.endsWith(".css") ? "text/css" : file.endsWith(".json") ? "application/json"
          : file.endsWith(".woff2") ? "font/woff2" : file.endsWith(".wasm") ? "application/wasm" : "application/octet-stream";
        readFile(file).then((body) => res.writeHead(200, { "Content-Type": type }).end(body), () => res.writeHead(500).end());
      } else res.writeHead(404).end();
    }
  });
  server.listen(0, "127.0.0.1");
  await once(server, "listening");
  const origin = `http://127.0.0.1:${server.address().port}`;
  const url = (table, prefix = "") => origin + prefix + "/index.html?vfs-chunk=page" + query(table);
  const settle = (page) => page.waitForFunction(() => window.explore?.failed ||
    (window.explore?.ready && !window.explore.busy), null, { timeout: 20_000 });
  const value = async (page) => {
    const state = await page.evaluate(() => ({ failed: window.explore.failed, mode: window.explore.mode, main: document.querySelector("#main").innerText }));
    assert.equal(state.failed, null, JSON.stringify({ state, requests }));
    assert.match(state.mode, /^lazy /, JSON.stringify({ state, requests }));
    assert.ok(await page.locator("#sqlout td").count(), JSON.stringify({ state, requests }));
    return page.locator("#sqlout td").first().innerText();
  };
  const probes = () => requests.filter((r) => r.start === 0 && r.end === 99).map((r) => r.version);
  const tab = async (callback) => {
    current = "one"; flipAt = null; pin = false; stalledWorker = false; requests.length = 0;
    const context = await browser.newContext();
    const errors = [];
    context.on("weberror", (event) => errors.push(event.error().message));
    try { await callback(await context.newPage()); assert.deepEqual(errors, []); }
    finally { await context.close(); }
  };
  const cacheVersions = (page) => page.evaluate(async () => {
    const names = await caches.keys();
    const cachesByName = await Promise.all(names.map((name) => caches.open(name).then((cache) => cache.keys())));
    return cachesByName.flat().map((key) => new URL(key.url).searchParams.get("__sil_v"));
  });
  try {
    for (const offset of [0, viewOffset]) {
      await tab(async (page) => {
        flipAt = offset;
        await page.goto(url("first_view"));
        await settle(page);
        assert.equal(await value(page), "two");
        assert.deepEqual(probes(), ["one", "two"]);
        assert.equal(await page.locator("#snapshot-update").count(), 0);
      });
    }
    console.log("ok initial worker and first-view ETag flips reopen from a fresh probe");

    await tab(async (page) => {
      await page.goto(url("first_view"));
      await settle(page);
      assert.equal(await value(page), "one");
      current = "two";
      await page.evaluate((hash) => { location.hash = hash; }, query("later_view"));
      const reload = page.locator("#snapshot-update button");
      await reload.waitFor({ timeout: 10_000 });
      await page.waitForFunction(() => !window.explore.busy);
      assert.ok(await page.locator("#snapshot-update").evaluate((banner) =>
        banner.nextElementSibling.contains(document.querySelector("#main"))));
      assert.equal(await value(page), "one");
      await Promise.all([page.waitForNavigation({ waitUntil: "domcontentloaded" }), reload.click()]);
      await settle(page);
      assert.equal(await value(page), "two");
      const versions = await cacheVersions(page);
      assert.ok(versions.length > 0 && versions.every((version) => version.startsWith("two-")));
      const beforeReload = requests.length;
      await page.reload();
      await settle(page);
      assert.equal(await value(page), "two");
      assert.deepEqual(requests.slice(beforeReload).map(({ start, end }) => [start, end]), [[0, 99]]);
    });
    console.log("ok mid-session notice preserves the view and reload uses only the new version's cached ranges");

    for (const prefix of ["", "/nested"]) {
      await tab(async (page) => {
        pin = true;
        await page.goto(url("first_view", prefix));
        await settle(page);
        assert.equal(await value(page), "one");
        current = "two";
        await page.evaluate((hash) => { location.hash = hash; }, query("later_view"));
        await page.waitForFunction(() => location.hash === window.explore.hash && !window.explore.busy);
        assert.equal(await value(page), "one");
        assert.deepEqual([...new Set(requests.slice(1).map(({ pathname }) => pathname))],
          [ROOT + "one" + prefix + "/project.sqlite"]);
        assert.equal(await page.locator("#snapshot-update").count(), 0);
        assert.deepEqual(await cacheVersions(page), []);
        await page.reload();
        await settle(page);
        assert.equal(await value(page), "two");
        assert.deepEqual(probes(), ["one", "two"]);
      });
    }
    console.log("ok root and subdirectory release URLs stay pinned through changes and re-probe on reload");

    await tab(async (page) => {
      stalledWorker = true;
      await page.goto(url("first_view"));
      await settle(page);
      assert.equal(await value(page), "one");
      assert.equal(await page.evaluate(() => navigator.serviceWorker.controller), null);
    });
    console.log("ok stalled Service Worker activation does not block database open");
  } finally {
    server.close();
    await once(server, "close");
    await rm(dir, { recursive: true, force: true });
  }
}
