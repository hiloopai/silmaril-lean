// Called by entry.mjs on its range server. Use the real SQLite exporter and the
// same fixture with and without the optional Lean registry.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

export async function checkLeanInstances(browser, binary, root, origin) {
  const fixture = fileURLToPath(new URL("../project/ok/", import.meta.url));
  const dir = path.join(root, "instances");
  fs.mkdirSync(dir);
  const dump = JSON.parse(fs.readFileSync(path.join(fixture, "dump.json")));
  const name = "Dep.«C/?»";
  const decl = "Dep.z'";
  const classes = [{ decl: name, module: "Mathlib.Example" }, { decl: "Empty", module: "Ok" }];
  const instances = [...Array.from({ length: 49 }, (_, i) => "Dep.i" + i), decl]
    .map((decl) => ({ decl, module: "Dep.Rules", class_decl: name }));
  const registrations = instances.map(({ decl }) =>
    ({ decl, registration_module: "Dep.Rules", kind: "global", scope: "", priority: 1000 }));
  registrations.push({ decl, registration_module: "Ok.Extra", kind: "scoped", scope: "Example", priority: 812 },
    { decl, registration_module: "Ok.Extra", kind: "default", scope: "", priority: 60 });
  const db = (filename, class_index) => {
    const out = path.join(dir, filename);
    const file = path.join(dir, "dump.json");
    fs.writeFileSync(file, JSON.stringify({ ...dump, class_index }));
    execFileSync(binary, ["sqlite", "--httpvfs", "--dir", fixture, "--dump", file, "--db", out, "--sql", out + ".sql"]);
    return out;
  };
  db("empty.sqlite", { classes: [], instances: [], registrations: [] });
  const project = db("project.sqlite", { classes, instances, registrations });
  execFileSync(binary, ["explore", "--db", project, "--out", path.join(dir, "explore.html")]);

  const page = await browser.newPage();
  const base = origin + "/instances/explore.html";
  const list = "#/lean-instances";
  const target = list + "/" + encodeURIComponent(name);
  const nav = page.locator(`#nav a[href="${list}"]`);
  const main = page.locator("#main");
  const rows = main.locator("tbody tr");
  const settle = () => page.waitForFunction(() => window.explore?.ready && !window.explore.busy && window.explore.hash === location.hash);
  const go = async (suffix) => { await page.goto(base + suffix); await settle(); };
  const click = async (link) => { await link.click(); await settle(); };
  const text = async (pattern) => assert.match(await main.innerText(), pattern);

  await go("?db=../project.sqlite" + target);
  assert.equal(await nav.count(), 0);
  await text(/no Lean instance registry/);
  await go("?db=../project.sqlite#/problem/ok.small.five");
  await text(/Instance arguments/);
  await go("?db=empty.sqlite" + list);
  await text(/No Lean classes/);

  await go(list);
  assert.equal(await nav.count(), 1);
  assert.equal(await page.evaluate(() => window.explore.painted.from), "data");
  await text(/Registry total · 2 classes · 50 distinct rules · 52 registrations/);
  await page.getByLabel("Filter classes").fill("absent");
  await text(/No matching classes/);
  await page.getByLabel("Filter classes").fill("mathlib");
  assert.equal(await rows.count(), 1);
  assert.deepEqual(await rows.locator("td").allTextContents(), [name, "Mathlib.Example", "50", "52"]);
  await page.evaluate(() => window.ExploreApp.record(true));
  await click(rows.locator("a"));
  await text(/Class total · 50 distinct rules · 52 registrations/);
  assert.equal(await rows.count(), 50);
  await click(main.getByText("Next →"));
  await text(/On this page · 1 distinct rule · 2 registrations/);
  assert.deepEqual(await rows.last().locator("td").allTextContents(), [decl + "Dep.Rules", "Ok.Extra", "scopedExample", "812"]);
  await click(main.getByText("← Prev"));
  assert.equal(await rows.count(), 50);
  await page.getByLabel("Search registrations").fill("ok.extra");
  await click(main.getByRole("button", { name: "Search" }));
  assert.equal(await rows.count(), 2);
  await click(rows.first().locator("a"));
  assert.equal(await rows.count(), 3);

  // Check the actual HTTPVFS statements, including forward/backward cursors and search.
  const plans = await page.evaluate(async () => {
    const statements = window.ExploreApp.recorded().filter(({ sql }) => sql.includes("CAST(r.priority AS TEXT)"));
    return Promise.all(statements.map(async ({ sql, params }) => ({
      sql, details: (await window.ExploreLegacy.backend().query("EXPLAIN QUERY PLAN " + sql, params)).map((r) => r.detail),
    })));
  });
  assert.equal(plans.length, 5);
  for (const { sql, details } of plans) {
    assert.match(sql, /LIMIT 51$/);
    assert.match(details.join(), /\(decl=\?/);
    if (!sql.includes("AND i.decl = ?")) assert.match(details.join(), /\(class_decl=\?/);
    assert.doesNotMatch(details.join(), /SCAN |TEMP B-TREE/);
  }
  await page.setViewportSize({ width: 375, height: 800 });
  assert.ok(await main.locator(".tablebox").evaluate((el) => el.scrollWidth <= el.clientWidth));
  await go(target + "?q=absent");
  await text(/No matching registrations/);
  await go(list + "/Empty");
  await text(/No registrations target/);
  await go(list + "/Missing");
  await text(/Unknown target/);
  await go("?data=off" + list + "?q=mathlib");
  assert.equal(await rows.count(), 1);
  await go("?data=off" + target + "?q=example");
  assert.equal(await rows.count(), 1);
  assert.doesNotMatch(await main.innerText(), /Class total/);
  await page.close();
  console.log("ok   Lean class directory, registration pages and legacy database");
}
