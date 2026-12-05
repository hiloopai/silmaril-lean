// node shard-latency.mjs URL [--legacy] [--cold] [--no-sqlite] [--full] [--audit=file] [--drill]
// Emit JSONL so the same run can be archived and compared without parsing console prose.
import assert from "node:assert/strict";
import { appendFileSync } from "node:fs";
import { playwright, rangeStats, watchDatabase } from "./live-site.mjs";

const [url, ...flags] = process.argv.slice(2);
assert.ok(url, "expected a generated Explorer URL");
const legacy = flags.includes("--legacy"), cold = flags.includes("--cold"), offline = flags.includes("--no-sqlite");
const audit = flags.find(f => f.startsWith("--audit="))?.slice(8);
// Independent of the manifest under test; CI must catch a silently dropped route.
const ids = "summary browse progress problems graph formal logics systems interpretations languages corpus compiler ir c-artifacts elf wasm containers component-tests machines artifacts formats values sql wast docs schema".split(" ");
const browser = await playwright.chromium.launch({ executablePath: process.env.CHROME || playwright.chromium.executablePath() });
let context, page, history;
async function open() {
  await context?.close();
  context = await browser.newContext();
  ({ history } = watchDatabase(context));
  if (offline) await context.route("**/*.sqlite*", r => new Promise(resolve => {
    // Hold the open until after first paint. Avoid an artificial early open error replacing the page.
    setTimeout(() => resolve(r.abort().catch(() => {})), 3000).unref();
  }));
  await context.addInitScript(capture => {
    if (capture) document.addEventListener("DOMContentLoaded", () => {
      window.sqlTrace = [];
      const use = window.useDb;
      window.useDb = function (db, ...args) {
        for (const method of ["query", "exec"]) {
          const read = db[method].bind(db);
          db[method] = async (sql, params) => {
            const record = { route: location.hash, sql, params: params || [], at: performance.now() };
            window.sqlTrace.push(record);
            try { const result = await read(sql, params); record.rows = result.length; return result; }
            finally { record.ms = performance.now() - record.at; }
          };
        }
        return use(db, ...args);
      };
    }, { once: true });
  }, Boolean(audit));
  page = await context.newPage();
}
// Sample only after populated content survived a rendering opportunity. The SQL shell,
// graph canvas before layout, loading indicators and route headings do not count.
function painted({ id, full }) {
  const state = window.explore, main = document.getElementById("main");
  if (!main) return false;
  const preview = main.querySelector(`[data-shard-view="${id}"] tbody tr:first-child`);
  const live = state?.ready && !state.busy && state.view === id;
  const evidence = id === "graph" ? main.querySelector("#gcount") :
    id === "compiler" ? [...main.querySelectorAll("p")].find(p => /\d+ committed fixture problems/.test(p.textContent)) :
    id === "c-artifacts" ? main.querySelector('a[href^="#/c-artifact/"]') :
    id === "docs" ? main.querySelector(".doc-body") : main.querySelector("tbody td, .project-facts dd");
  const row = (!full && preview) || (live && evidence);
  if (live && main.querySelector("p.err, #gcount .err")) throw Error(main.innerText.slice(0, 400));
  if (!row || !row.innerText.trim()) return false;
  return new Promise(resolve => requestAnimationFrame(() => resolve({
    at: performance.now(), source: row === preview ? "shard" : "live", evidence: row.innerText.trim().slice(0, 100),
  })));
}
// Follow one concrete link for each reachable detail renderer. The SQL console also
// admits arbitrary user SQL, so the trace records the actual query and bound values.
const drill = flags.includes("--drill");
const details = new Map();
async function discover() {
  const links = await page.locator('#main a[href^="#/"]').evaluateAll(as => as.map(a => a.hash));
  for (const hash of links) {
    const [, id, ...args] = hash.split("/");
    const key = id + (args.length ? "/arg" : "");
    if (id && !details.has(key) && (!ids.includes(id) || args.join(""))) details.set(key, hash);
  }
}
async function saveTrace() {
  if (!audit) return;
  for (const row of await page.evaluate(() => window.sqlTrace.splice(0))) {
    appendFileSync(audit, JSON.stringify(row) + "\n");
  }
}
const failures = [];
try {
  for (const phase of cold ? ["cold"] : drill ? ["first"] : ["first", "repeat"]) {
    for (const id of ids) {
      const fresh = cold || !context;
      if (fresh) await open();
      const offset = history.size;
      let start = 0;
      if (fresh) await page.goto(new URL("#/" + id, url).href, { waitUntil: "commit" });
      else start = await page.evaluate(id => { const t = performance.now(); location.hash = "/" + id; return t; }, id);
      const wait = full => page.waitForFunction(painted, {id, full}, { timeout: 120_000 }).then(r => r.jsonValue());
      const data = await wait(legacy);
      const elapsed = Math.round(data.at - start);
      const range = rangeStats([...history.values()].slice(offset).filter(r => !r.synthetic));
      const settled = !offline && (audit || flags.includes("--full")) ? await wait(true) : null;
      console.log(JSON.stringify({ phase, id, ms: elapsed, source: data.source, evidence: data.evidence,
        requests: range.requests, rangeBytes: range.payloadBytes, fullMs: settled && Math.round(settled.at - start) }));
      await saveTrace();
      if (drill) {
        if (id === "summary") {
          await page.locator("#sumdetails > summary").click();
          await page.locator("#sumdetailsbody table").first().waitFor();
        }
        await discover();
      }
      if (!legacy && elapsed > 300) failures.push([phase, id, elapsed]);
      if (offline) assert.equal(data.source, "shard", id);
    }
  }
  if (drill) {
    assert.ok(audit && !cold && !offline, "--drill requires --audit and the live backend");
    for (const hash of details.values()) {
      const id = hash.split("/")[1];
      await page.evaluate(hash => { location.hash = hash; }, hash);
      try {
        await page.waitForFunction(({id, hash}) => window.explore?.ready && !explore.busy &&
          explore.view === id && explore.hash === hash, {id, hash}, {timeout: 15_000});
        await discover();
      } catch { console.error("Detail did not settle:", hash); }
      await saveTrace();
    }
  }
} finally { await browser.close(); }
assert.deepEqual(failures, [], "elapsed milliseconds above the 300 ms first-data budget");
