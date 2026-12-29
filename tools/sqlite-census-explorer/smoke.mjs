// Smoke-test the built explorer in headless Chromium: every tab renders, filters narrow rows,
// a histogram click drills down, pending tabs show no rows, and the page makes no network request.
//
//   NODE_PATH=$(npm root -g) node tools/sqlite-census-explorer/smoke.mjs build/sqlite-census-explorer/index.html [shot.png]
import { createRequire } from "node:module";
import { pathToFileURL } from "node:url";
import path from "node:path";

const require = createRequire(import.meta.url);
let chromium;
for (const name of ["playwright", "playwright-core"]) {
  try { ({ chromium } = require(name)); break; } catch {}
}
if (!chromium) throw new Error("needs playwright or playwright-core on NODE_PATH");

const [file, shot] = process.argv.slice(2);
const url = pathToFileURL(path.resolve(file)).href;
const browser = await chromium.launch(process.env.CHROME ? { executablePath: process.env.CHROME } : {});
const page = await browser.newPage({ viewport: { width: 1400, height: 1000 } });
const errors = [], requests = [];
page.on("pageerror", e => errors.push(String(e)));
page.on("console", m => { if (m.type() === "error") errors.push(m.text()); });
page.on("request", r => { if (!r.url().startsWith("file:")) requests.push(r.url()); });
const assert = (ok, what) => { if (!ok) throw new Error("FAIL: " + what); console.log("ok  " + what); };

await page.goto(url);
const census = await page.evaluate(() => CENSUS);
const tabs = await page.$$eval("nav button", bs => bs.map(b => b.dataset.tab));
assert(tabs.length === census.datasets.length + 2, `${tabs.length} tabs (overview, datasets, telemetry)`);
for (const id of tabs) {
  await page.click(`nav button[data-tab="${id}"]`);
  const ds = census.datasets.find(d => d.id === id);
  if (ds && ds.status === "pending") {
    assert(await page.$(`[data-pending="${id}"]`) && !(await page.$("table[data-dataset]")), `${id}: pending, no rows`);
  } else if (ds) {
    const n = await page.$$eval(`table[data-dataset="${id}"] tbody tr`, t => t.length);
    assert(n === Math.min(500, ds.rows.length), `${id}: renders ${n} of ${ds.rows.length} rows`);
  }
}

const countText = () => page.$eval('[data-role="count"]', e => e.textContent);
await page.click('nav button[data-tab="source_files"]');
assert((await countText()).startsWith("2,287 of 2,287"), "source_files: all 2,287 rows before filtering");
await page.fill('input[type="search"]', "btree");
const afterSearch = await countText();
assert(/^\d+ of 2,287/.test(afterSearch) && !afterSearch.startsWith("2,287"), `source_files: text filter -> ${afterSearch}`);
await page.fill('input[type="search"]', "");
await page.selectOption('select[data-col="bucket"]', "< 512 B");
assert((await countText()).startsWith("37 of 2,287 rows · Σ bytes = 11,019"), "source_files: < 512 B bucket = 37 files, 11,019 B");
await page.selectOption('select[data-col="bucket"]', "");
const bars = await page.$$("svg.hist rect[fill=transparent]");
await bars[0].click();
assert(/· bytes in \[/.test(await countText()), "source_files: histogram click drills down");

await page.click('nav button[data-tab="elf_functions"]');
const fnRows = census.datasets.find(d => d.id === "elf_functions").rows.length;
if (fnRows === 1896) {
  assert((await countText()).startsWith("1,896 of 1,896 rows · Σ width = 914,851"), "elf_functions: 1,896 rows, 914,851 B declared");
  await page.selectOption('select[data-col="size_bucket"]', "> 4096");
  assert((await countText()).startsWith("23 of 1,896 rows · Σ width = 274,243"), "elf_functions: > 4096 bucket = 23 rows, 274,243 B");
  await page.selectOption('select[data-col="size_bucket"]', "< 4096");
  assert((await countText()).startsWith("1,873 of 1,896 rows · Σ width = 640,608"), "elf_functions: < 4096 bucket = #7434's 1,873 rows, 640,608 B");
  await page.click('nav button[data-tab="basic_blocks"]');
  assert((await countText()).startsWith("52,473 of 52,473 rows · Σ bytes = 852,589"), "basic_blocks: 52,473 blocks, 852,589 B");
  await (await page.$$("svg.hist rect[fill=transparent]"))[0].click();
  assert((await countText()).includes("· bytes in ["), `basic_blocks: histogram drill-down -> ${await countText()}`);
} else {
  assert((await countText()).startsWith("1,873 of 1,873 rows · Σ width = 640,608"), "elf_functions: 1,873 rows, 640,608 B");
}

await page.click('nav button[data-tab="lean_store"]');
assert((await countText()).startsWith("51 of 51 rows · Σ source_bytes = 2,753,106"), "lean_store: 51 modules, 2,753,106 B");

if (census.datasets.some(d => d.id === "c_definitions" && d.status !== "pending")) {
  await page.click('nav button[data-tab="c_definitions"]');
  assert((await countText()).startsWith("1,852 of 1,852 rows"), "c_definitions: 1,852 selected definitions");
  await page.selectOption('select[data-col="class"]', "function_definition");
  assert((await countText()).startsWith("1,611 of 1,852 rows · Σ width = 2,156,120"), "c_definitions: 1,611 functions, 2,156,120 source bytes");
  await page.selectOption('select[data-col="size_bucket"]', "> 4096");
  assert((await countText()).startsWith("111 of 1,852"), "c_definitions: 111 functions > 4096 B");
  const eq = await page.$$eval('select[data-col="size_bucket"] option', os => os.filter(o => o.value === "= 4096").length);
  assert(eq === 0, "c_definitions: no = 4096 B bucket (0 functions)");
  await page.click('nav button[data-tab="clang_ast"]');
  assert((await countText()).includes("Σ nodes = 526,936"), "clang_ast: kind counts sum to 526,936 nodes");
  await page.click('nav button[data-tab="c_declarations"]');
  assert(/^\d+ of \d+ rows/.test(await countText()), `c_declarations: per-class summary ${await countText()}`);
}

const tele = await page.evaluate(() => TELEMETRY);
if (tele && tele.runs) {
  await page.click('nav button[data-tab="telemetry"]');
  for (const run of tele.runs) assert(await page.$(`[data-run="${run.id}"]`), `telemetry: run ${run.id} card (${run.input.label})`);
  const n = tele.rows.length, amal = tele.rows.filter(r => r.run === "amalgamation-store").length;
  assert((await countText()).startsWith(`${n} of ${n} rows`), `telemetry: ${n} rows`);
  await page.selectOption('select[data-col="run"]', "amalgamation-store");
  assert((await countText()).startsWith(`${amal} of ${n} rows`), `telemetry: amalgamation run filter -> ${amal} rows`);
  await page.selectOption('select[data-col="run"]', "");
  await page.selectOption('select[data-col="process"]', "fresh process");
  assert(/^\d+ of /.test(await countText()), `telemetry: fresh-process filter -> ${await countText()}`);
}

await page.click('nav button[data-tab="overview"]');
if (shot) await page.screenshot({ path: shot, fullPage: false });
assert(errors.length === 0, "no page errors" + (errors.length ? ": " + errors.join("; ") : ""));
assert(requests.length === 0, "no network requests" + (requests.length ? ": " + requests.join(", ") : ""));
await browser.close();
console.log("smoke passed");
