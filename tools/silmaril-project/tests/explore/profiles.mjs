// Exercise the generated Explorer against the project's golden SQLite fixture plus
// deliberately unaudited and out-of-profile display cases. No proofs are created.
// node profiles.mjs SILMARIL_PROJECT_BINARY [SHOTS_DIR]
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { fileURLToPath } from "node:url";

const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "/usr/local/lib/node_modules/playwright-core/index.mjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const binary = path.resolve(process.argv[2]);
const shots = process.argv[3] && path.resolve(process.argv[3]);
const siteRoot = fs.mkdtempSync(path.join(os.tmpdir(), "explorer-profiles-"));
const site = path.join(siteRoot, "silmaril-lean");
fs.mkdirSync(site, { recursive: true });
const db = path.join(site, "project.sqlite");
const port = 8822;
const rev = "0123456789abcdef0123456789abcdef01234567";
let server, browser;
try {
  execFileSync("python3", ["-I", "-c", `
import json, pathlib, sqlite3, sys
db, legacy, nodoc_db, fixture, markings_fixture = sys.argv[1:]
with sqlite3.connect(db) as c:
    c.executescript(pathlib.Path(fixture).read_text())
    c.execute("UPDATE projects SET name = 'Explorer fixture' WHERE origin = 'local'")
    for decl, tier in [("Fixture.empty", "kernel"), ("Fixture.outside", "kernel"), ("Fixture.unknown", "external")]:
        c.execute("INSERT INTO answers (decl, problem, status, source, module, tier) VALUES(?, 'ok.a', 'THM', 'answers', 'Fixture', ?)", (decl, tier))
    for axiom in ["«test, name with <b>markup</b>»", "sorryAx", "propext"]:
        c.execute("INSERT INTO answer_axioms VALUES ('Fixture.outside', ?)", (axiom,))
    for name, axioms in [("fixture.standard", '["Classical.choice"]'), ("fixture.empty", '[]'),
                         ("fixture.unknown", 'null'), ("fixture.unreadable", '{"invalid":true}'),
                         ("fixture.outside", '["Fixture.extra"]')]:
        c.execute("INSERT INTO logic_properties (name, decl, role, statement, axioms, module, origin) VALUES(?, ?, 'consistency', 'Fixture statement', ?, 'Fixture', 'local')",
                  (name, name, axioms))
    c.executescript("""
        INSERT INTO ir_families (sid, name, title, module, origin)
          VALUES ('f', 'fixture.ir', 'Example IR', 'Fixture', 'local');
        INSERT INTO ir_syntax_kinds (sid, name, title, module, origin)
          VALUES ('k', 'fixture.syntax', 'Blocks', 'Fixture', 'local');
        INSERT INTO ir_subsets (sid, name, family, syntax_kind, decl, title, module, origin)
          VALUES ('s', 'fixture.subset', 'fixture.ir', 'fixture.syntax', 'Fixture.Block', 'Blocks', 'Fixture', 'local');
        INSERT INTO institutions (sid, name, decl, arity, type, levels, title, module, origin)
          VALUES ('i', 'fixture.logic', 'Fixture.inst', 0, 'Inst', '', 'Example institution', 'Fixture', 'local');
        INSERT INTO ir_models (sid, name, subset, semantics, decl, institution, title, module, origin)
          VALUES ('m', 'fixture.denote', 'fixture.subset', 'denotational', 'Fixture.denote', 'fixture.logic',
                  'Denotation', 'Fixture', 'local');
    """)
    # Add 45 open problems and 1 deprecated problem so search-before-cap, pagination and deprecation exclusion are exercised.
    for idx in range(1, 46):
        pname = f"fixture.open.p{idx:02d}"
        ptitle = f"Open obligation {idx:02d}" + (" needle-target" if idx == 45 else "")
        c.execute("INSERT INTO problems (sid, name, kind, decl, arity, module, origin, detached, title) VALUES (?, ?, 'prop', ?, 0, 'Fixture', 'local', 0, ?)",
                  (f"sid_open_{idx:02d}", pname, f"Fixture.open_{idx:02d}", ptitle))
        c.execute("INSERT INTO summary (problem, summary, verdict, tier) VALUES (?, 'OPN', 'unknown', 'tool')", (pname,))
    c.execute("INSERT INTO problems (sid, name, kind, decl, arity, module, origin, detached, title) VALUES ('sid_dep_1', 'fixture.old_bad', 'prop', 'Fixture.old_bad', 0, 'Fixture', 'local', 0, 'Deprecated statement')")
    c.execute("INSERT INTO summary (problem, summary, verdict, tier) VALUES ('fixture.old_bad', 'OPN', 'unknown', 'tool')")
    c.execute("INSERT INTO deprecations (name, kind, reason, module, origin) VALUES ('fixture.old_bad', 'problem', 'wrong assumption', 'Fixture', 'local')")
    c.execute("INSERT INTO deprecated_problems (problem, via_kind, via) VALUES ('fixture.old_bad', 'self', 'fixture.old_bad')")
    with sqlite3.connect(legacy) as old:
        c.commit()
        c.backup(old)
        for table in ["answer_axioms", "ir_models", "ir_subsets", "ir_syntax_kinds", "ir_families"]:
            old.execute(f"DROP TABLE {table}")
    with sqlite3.connect(nodoc_db) as nd:
        c.backup(nd)
        nd.execute("UPDATE projects SET description = NULL WHERE origin = 'local'")
`, db, path.join(site, "legacy.sqlite"), path.join(site, "nodoc.sqlite"), path.join(here, "../project/ok/project.sql"), path.join(here, "../project/markings/project.sql")]);
  execFileSync(binary, [
    "explore", "--db", db, "--out", path.join(site, "index.html"),
    "--source-url", "https://github.com/hiloopai/silmaril-lean", "--source-rev", rev,
  ]);
  // Add a packaged PNG raster asset under _docs/projects/compilers/ to test relative image asset rendering inside the subpath.
  const tinyPng = Buffer.from(
    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVR4nGP4z8DwHwAFAAH/iZk9HQAAAABJRU5ErkJggg==",
    "base64"
  );
  fs.writeFileSync(path.join(site, "_docs/projects/compilers/fixture-badge.png"), tinyPng);
  fs.writeFileSync(path.join(site, "_docs/projects/compilers/fixture-guide.md"),
    `# Fixture guide\n\n![Fixture badge](fixture-badge.png)\n\n\`\`\`mermaid\nflowchart LR\n  A[Start] --> B[Finish]\n\`\`\`\n\n\`\`\`mermaid\nnotADiagram\n  :::bad\n\`\`\`\n`);

  // Also generate a custom project fixture (with project-specific help in silmaril.toml) and a no-docs/no-description project fixture.
  const customProj = path.join(siteRoot, "custom-proj");
  const customSite = path.join(siteRoot, "custom-site");
  fs.mkdirSync(path.join(customProj, "docs"), { recursive: true });
  fs.mkdirSync(customSite, { recursive: true });
  fs.copyFileSync(path.join(site, "nodoc.sqlite"), path.join(customSite, "project.sqlite"));
  fs.writeFileSync(path.join(customProj, "silmaril.toml"),
    `schema = "silmaril.project.v0.1"\nsid = "${"2".repeat(64)}"\nname = "custom-demo"\ndescription = "Manifest description fallback"\nhelp = "docs/custom-help.md"\n`);
  fs.writeFileSync(path.join(customProj, "docs/custom-help.md"),
    `# Custom Project Help\n\nJump to [verification commands](#verification-commands) or open [the status codes](#/statuses).\n\n## Verification commands\n\nUse \`sil project check\` to verify **custom-demo**.\n`);
  execFileSync(binary, [
    "explore", "--dir", customProj, "--db", path.join(customSite, "project.sqlite"),
    "--out", path.join(customSite, "index.html"),
  ]);

  const bareProj = path.join(siteRoot, "bare-proj");
  const bareSite = path.join(siteRoot, "bare-site");
  fs.mkdirSync(bareProj, { recursive: true });
  fs.mkdirSync(bareSite, { recursive: true });
  fs.copyFileSync(path.join(site, "nodoc.sqlite"), path.join(bareSite, "project.sqlite"));
  fs.writeFileSync(path.join(bareProj, "silmaril.toml"),
    `schema = "silmaril.project.v0.1"\nsid = "${"3".repeat(64)}"\nname = "bare-demo"\n`);
  execFileSync(binary, [
    "explore", "--dir", bareProj, "--db", path.join(bareSite, "project.sqlite"),
    "--out", path.join(bareSite, "index.html"),
  ]);

  // Match the ELF sidecar's contract while testing the contradictory and missing metadata cases.
  const theorem = (name, axioms, status = "checked", kernelOnly = true) => ({
    decl: `Fixture.${name}`, short: name, label: name, axioms, status, kernelOnly, module: "Fixture",
    file: "Fixture.lean", kind: "part", windows: [],
  });
  fs.mkdirSync(path.join(site, "elf/f"), { recursive: true });
  fs.writeFileSync(path.join(site, "elf/f/fixture.json"), JSON.stringify({
    title: "ELF fixture", slug: "fixture", path: "fixture.bin", size: 16, sha256: "0",
    header: { type: "EXEC", machine: "Machine" },
    theorems: [
      theorem("checked", ["propext"]), theorem("missing", undefined), theorem("outside", ["Fixture.extra"]),
      theorem("unconfirmed", ["Quot.sound"], "unknown", false),
    ],
  }));
  server = spawn("python3", ["-I", path.join(here, "pages_server.py"),
    "--root", siteRoot, "--port", String(port), "--log", path.join(siteRoot, "requests.jsonl")], { stdio: "inherit" });
  const base = `http://127.0.0.1:${port}/silmaril-lean`;
  for (let attempt = 0; ; attempt++) {
    // The readiness check only needs headers. An unread GET body can leave
    // Node 22's fetch parser paused when the server closes the connection.
    if (await fetch(`${base}/index.html`, { method: "HEAD" }).then((r) => r.ok, () => false)) break;
    if (attempt === 49) throw new Error("Explorer test server did not start");
    await new Promise((resolve) => setTimeout(resolve, 100));
  }

  browser = await chromium.launch({ executablePath: process.env.CHROME ||
    (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome")
      ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });
  const errors = [];
  const desktop = await browser.newPage({ viewport: { width: 1440, height: 950 } });
  const mobile = await browser.newPage({ viewport: { width: 390, height: 844 }, isMobile: true, hasTouch: true });
  for (const page of [desktop, mobile]) page.on("pageerror", (err) => errors.push(err.message));
  const settle = (page, view) => page.waitForFunction((id) =>
    window.explore?.ready && !window.explore.busy && window.explore.view === id && window.explore.hash === location.hash, view, { timeout: 30000 });
  const open = async (page, hash, view, query = "") => {
    await page.goto(`${base}/index.html${query}#/${hash}`);
    await settle(page, view);
    assert.equal(await page.locator("main .err").count(), 0, await page.locator("main").innerText());
  };
  const shot = async (page, name) => {
    if (!shots) return;
    fs.mkdirSync(shots, { recursive: true });
    await page.screenshot({ path: path.join(shots, name + ".png") });
  };
  const details = (page) => page.locator(".axiom-tooltip");
  const answer = (page, name) => page.locator("main tr").filter({ hasText: name }).locator(".axiom-chip");

  await open(desktop, "summary", "summary");
  assert.equal(await desktop.locator("header #nav").count(), 0);
  assert.equal(await desktop.locator("#nav a[aria-current=page]").innerText(), "Summary");
  assert.equal(await desktop.getByRole("region", { name: "Explore the project" }).getByRole("link", { name: "Formal" }).count(), 1);
  // Front-page checks: description, stats strip, search before cap, pagination, deprecation exclusion, help dialog
  assert.match(await desktop.locator(".project-description").innerText(), /Golden case: every record kind/);
  assert.equal(await desktop.locator(".project-facts .fact-item").count(), 3);
  assert.ok(!(await desktop.locator("main").innerText()).includes("(not counted above)"));
  assert.equal(await desktop.locator(".att a.card[href*='excluded=deprecated']").count(), 0);
  assert.equal(await desktop.locator(".excluded-routes a[href*='excluded=deprecated']").count(), 1);
  assert.match(await desktop.locator("#open-count").innerText(), /showing 1–40 of 51 open problems/);
  await desktop.fill("#open-search", "needle-target");
  assert.match(await desktop.locator("#open-count").innerText(), /showing 1–1 of 1 matching \(51 total open\)/);
  assert.match(await desktop.locator("#open-results").innerText(), /fixture\.open\.p45/);
  await desktop.fill("#open-search", "");
  assert.match(await desktop.locator("#open-count").innerText(), /showing 1–40 of 51 open problems/);
  await desktop.click("#open-next");
  assert.match(await desktop.locator("#open-count").innerText(), /showing 41–51 of 51 open problems/);
  assert.match(await desktop.locator("#open-results").innerText(), /fixture\.open\.p45/);
  await desktop.click("#open-prev");
  assert.match(await desktop.locator("#open-count").innerText(), /showing 1–40 of 51 open problems/);

  // Help dialog on main site (general Silmaril Projects help, keyboard Escape)
  await desktop.click("#help-btn");
  await desktop.waitForSelector("dialog.dlg[open]");
  assert.match(await desktop.locator("dialog.dlg").innerText(), /Silmaril Projects Help/);
  assert.equal(await desktop.locator("dialog.dlg [data-general-help]").count(), 1);
  await desktop.keyboard.press("Escape");
  await desktop.waitForFunction(() => !document.querySelector("dialog.dlg"));
  await shot(desktop, "desktop-index");

  // Inline project docs under a URL subpath, from the topic index to nested guides.
  const docLink = desktop.getByRole("link", { name: "Project documentation", exact: true });
  assert.equal(await docLink.getAttribute("href"), "#/docs/projects/README.md");
  await docLink.click();
  await settle(desktop, "docs");
  assert.match(await desktop.locator("#doc-content h1").innerText(), /Projects/);
  await desktop.locator("#doc-content").getByRole("link", { name: "Programming languages and compilers", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/compilers/README.md");
  // Navigate to nested RVSDG topic index
  await desktop.locator("#doc-content").getByRole("link", { name: "RVSDG", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/compilers/rvsdg/README.md");
  assert.match(await desktop.locator("#doc-content h1").innerText(), /RVSDG/);
  // Navigate to RVSDG overview
  await desktop.locator("#doc-content").getByRole("link", { name: "RVSDG overview", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/compilers/rvsdg/overview.md");
  // A bookmarked topic section still links to the same section of the new index.
  await open(desktop, "docs/projects/topics/compilers.md#intermediate-representations", "docs");
  await desktop.locator("#doc-content").getByRole("link", { name: "Intermediate representations", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/compilers/README.md#intermediate-representations");
  assert.equal(await desktop.locator("#doc-content #intermediate-representations").count(), 1);
  // Navigate to legacy pointer with fragment forwarding (rvsdg.md#coloured-firing-semantics -> compilers/rvsdg/overview.md#coloured-firing-semantics)
  await open(desktop, "docs/projects/rvsdg.md#coloured-firing-semantics", "docs");
  await desktop.locator("#doc-content").getByRole("link", { name: "Coloured firing semantics", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/compilers/rvsdg/overview.md#coloured-firing-semantics");
  assert.equal(await desktop.locator("#doc-content #coloured-firing-semantics").count(), 1);
  // Navigate to nested Sea of Nodes topic index and a leaf guide with reference-style links
  await open(desktop, "docs/projects/compilers/sea-of-nodes/README.md", "docs");
  assert.match(await desktop.locator("#doc-content h1").innerText(), /Sea of Nodes/);
  await desktop.locator("#doc-content").getByRole("link", { name: "source-to-Lean coverage ledger", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/compilers/sea-of-nodes/coverage.md");
  // Verify reference-style links in Sea of Nodes coverage resolve to inline docs and pinned GitHub blobs
  assert.equal(
    await desktop.locator("#doc-content").getByRole("link", { name: "Worked example", exact: true }).first().getAttribute("href"),
    "#/docs/projects/compilers/sea-of-nodes/sea-of-nodes-pure.md"
  );
  assert.equal(
    await desktop.locator("#doc-content").getByRole("link", { name: "Theorems", exact: true }).first().getAttribute("href"),
    `https://github.com/hiloopai/silmaril-lean/blob/${rev}/Silmaril/SSA/SeaOfNodes/Pure/Thms.lean`
  );
  // Click a reference-style cross-doc link in coverage.md (`[Worked example][son-pure]`) and verify breadcrumb
  await desktop.locator("#doc-content").getByRole("link", { name: "Worked example", exact: true }).first().click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/compilers/sea-of-nodes/sea-of-nodes-pure.md");
  // Navigate to a leaf under a subdirectory without its own README.md (`rvsdg/semantics/rvsdg-categorical.md`)
  // and verify that `semantics` is rendered as a non-link span while `rvsdg`, `compilers` and `projects` link to their READMEs.
  await open(desktop, "docs/projects/compilers/rvsdg/semantics/rvsdg-categorical.md", "docs");
  assert.equal(await desktop.locator(".doc-crumbs a").count(), 5); // Docs, projects, compilers, rvsdg, and Source on GitHub
  assert.equal(await desktop.locator(".doc-crumbs span.muted").innerText(), "semantics");
  // Verify acceptor-checklist heading fragment navigation (`list<list<s32>>` slug in consequence.md)
  await open(desktop, "docs/projects/wasm/acceptor-checklist.md", "docs");
  await desktop.locator("#doc-content").getByRole("link", { name: "consequence.md", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/projects/logic/consequence.md#word-carriers-listlists32-and-zero-terminated-lists32");
  assert.equal(await desktop.locator("#doc-content #word-carriers-listlists32-and-zero-terminated-lists32").count(), 1);
  // The Projects menu leaves docs/projects/ for the SSA index and its release guides.
  await open(desktop, "docs/projects/README.md", "docs");
  await desktop.locator("#doc-content").getByRole("link", { name: "Static single assignment", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/ssa/README.md");
  // A reader can switch allocation rules without losing the earlier CAS judgement.
  for (const [guide, section] of [
    ["krishnaswami-protocols", "atomic-allocation-and-proof-reuse"],
    ["krishnaswami-cas", "compare-and-swap"],
  ]) {
    const target = `#/docs/ssa/ssa-v2/${guide}.md#${section}`;
    await desktop.locator(`#doc-content a[href='${target}']`).click();
    await settle(desktop, "docs");
    assert.equal(await desktop.evaluate(() => location.hash), target);
    assert.equal(await desktop.locator(`#doc-content #${section}`).count(), 1);
    await desktop.goBack();
    await settle(desktop, "docs");
    assert.equal(await desktop.evaluate(() => location.hash), "#/docs/ssa/README.md");
  }
  // Follow a previously shared section link to the canonical SSA guide.
  await open(desktop, "docs/projects/compilers/ssa.md#the-calculi-and-translations", "docs");
  await desktop.locator("#doc-content").getByRole("link", { name: "The calculi and translations", exact: true }).click();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/ssa/guides/ssa.md#the-calculi-and-translations");
  // Real document with parallel Mermaid edges (`ssa.md`): local Mermaid 11.17.2 renders distinct non-overlapping paths
  assert.equal(await desktop.locator("#doc-content figure.doc-mermaid[data-mermaid-engine='mermaid-11.17.2'] svg").count(), 1);
  const ssaEdgeCheck = await desktop.evaluate(() => {
    const svg = document.querySelector("#doc-content figure.doc-mermaid svg");
    const labels = [...svg.querySelectorAll(".edgeLabel")].map((el) => ({
      text: el.textContent.trim(),
      rect: el.getBoundingClientRect(),
    })).filter((l) => l.text.includes("SeqCase") || l.text.includes("seqCaseCoHom") || l.text.includes("CaseIter") || l.text.includes("caseIterCoHom"));
    const paths = [...svg.querySelectorAll("path.flowchart-link, .edgePaths path")].map((p) => p.getAttribute("d"));
    return { labelCount: labels.length, labels, uniquePaths: new Set(paths).size, totalPaths: paths.length };
  });
  assert.equal(ssaEdgeCheck.labelCount, 4);
  assert.equal(ssaEdgeCheck.uniquePaths, ssaEdgeCheck.totalPaths);
  const seqRaw = ssaEdgeCheck.labels.find((l) => l.text.includes("SeqCase"));
  const seqCoHom = ssaEdgeCheck.labels.find((l) => l.text.includes("seqCaseCoHom"));
  assert.ok(Math.abs(seqRaw.rect.top - seqCoHom.rect.top) > 10, "parallel edge labels in ssa.md must not overlap vertically");
  // Real document with Mermaid diagram, repo source links and external links
  await open(desktop, "docs/projects/databases/sqlite-track-d/README.md#observation-maps-and-their-limits", "docs");
  assert.equal(await desktop.locator("#doc-content figure.doc-mermaid[data-mermaid-status='rendered'] svg").count(), 2);
  await shot(desktop, "desktop-real-mermaid");
  const coreLink = desktop.locator("#doc-content").getByRole("link", { name: "Core", exact: true });
  assert.equal(await coreLink.getAttribute("href"), `https://github.com/hiloopai/silmaril-lean/blob/${rev}/Silmaril/Semantics/SQLite/Relational/All.lean`);
  const extLink = desktop.locator("#doc-content").getByRole("link", { name: "Architecture", exact: true });
  assert.equal(await extLink.getAttribute("href"), "https://sqlite.org/arch.html");
  // Browser back and reload preserve the deep link and re-render
  await desktop.goBack();
  await settle(desktop, "docs");
  assert.equal(await desktop.evaluate(() => location.hash), "#/docs/ssa/guides/ssa.md#the-calculi-and-translations");
  await desktop.reload();
  await settle(desktop, "docs");
  assert.match(await desktop.locator("#doc-content h1").innerText(), /SSA calculi/);
  // Fixture guide with local PNG image, Mermaid diagram and Mermaid fallback
  await open(desktop, "docs/projects/compilers/fixture-guide.md", "docs");
  assert.equal(await desktop.locator("#doc-content img.doc-img").getAttribute("src"), "_docs/projects/compilers/fixture-badge.png");
  assert.equal(await desktop.locator("#doc-content figure[data-mermaid-status='rendered'] svg").count(), 1);
  assert.equal(await desktop.locator("#doc-content figure[data-mermaid-status='fallback'] pre.code").count(), 1);
  await shot(desktop, "desktop-docs");

  // Custom project fixture: manifest description fallback and project-specific help doc with inline anchor + route link
  await desktop.goto(`http://127.0.0.1:${port}/custom-site/index.html#/summary`);
  await settle(desktop, "summary");
  assert.equal(await desktop.locator(".project-description").innerText(), "Manifest description fallback");
  await desktop.click("#help-btn");
  await desktop.waitForSelector("dialog.dlg[open]");
  assert.equal(await desktop.locator("dialog.dlg [data-project-help='doc']").count(), 1);
  assert.match(await desktop.locator("dialog.dlg").innerText(), /Custom Project Help/);
  // Click same-doc section anchor inside Help dialog: dialog stays open and does not navigate away
  await desktop.locator("dialog.dlg").getByRole("link", { name: "verification commands", exact: true }).click();
  assert.equal(await desktop.locator("dialog.dlg[open]").count(), 1);
  assert.equal(await desktop.evaluate(() => location.hash), "#/summary");
  // Click explorer route link (`#/statuses`) in the general Help section: dialog closes and navigates to `#/statuses`
  await desktop.locator("dialog.dlg").getByRole("link", { name: "What the codes mean", exact: true }).click();
  await settle(desktop, "statuses");
  assert.equal(await desktop.locator("dialog.dlg").count(), 0);
  assert.equal(await desktop.evaluate(() => location.hash), "#/statuses");

  // Bare project fixture: no description placeholder, no docs link, general help only, missing doc fallback
  await desktop.goto(`http://127.0.0.1:${port}/bare-site/index.html#/summary`);
  await settle(desktop, "summary");
  assert.equal(await desktop.locator(".project-description").count(), 0);
  assert.equal(await desktop.locator(".index-docs").count(), 0);
  // A database with more problems than the runtime indexes (problemIndex() returns tooLarge): the
  // Summary's facts show the problem count, never "0". Lower the limit to this fixture's size and
  // open another file by `?db=` (so its index is the runtime's, not explore-data/'s).
  const oversized = await browser.newPage({ viewport: { width: 1280, height: 900 } });
  await oversized.route("**/explore-assets/legacy.js", async (route) => {
    const body = (await (await route.fetch()).text()).replace("const PINDEX_MAX = 50000;", "const PINDEX_MAX = 3;");
    await route.fulfill({ body, contentType: "text/javascript" });
  });
  await oversized.goto(`http://127.0.0.1:${port}/bare-site/index.html?db=../silmaril-lean/nodoc.sqlite#/summary`);
  await oversized.waitForFunction(() => window.explore?.ready && !window.explore.busy && document.querySelector(".project-facts .fact-item"), null, { timeout: 60000 });
  const oversizedFact = await oversized.locator(".project-facts .fact-item").first().innerText();
  assert.match(oversizedFact, /^Problems\s+(\d[\d,]*)\s+use Problems & SQL \(above index limit\)/);
  assert.ok(Number(/^Problems\s+(\d[\d,]*)/.exec(oversizedFact)[1].replace(/,/g, "")) > 3, oversizedFact);
  await oversized.close();
  await desktop.click("#help-btn");
  await desktop.waitForSelector("dialog.dlg[open]");
  assert.equal(await desktop.locator("dialog.dlg [data-project-help]").count(), 0);
  assert.equal(await desktop.locator("dialog.dlg [data-general-help]").count(), 1);
  await desktop.keyboard.press("Escape");
  await desktop.goto(`http://127.0.0.1:${port}/bare-site/index.html#/docs/projects/README.md`);
  await settle(desktop, "docs");
  assert.match(await desktop.locator("main").innerText(), /No packaged documentation was found/);

  await open(desktop, "summary", "summary");

  await desktop.locator("#nav").getByRole("link", { name: "IR", exact: true }).click();
  await settle(desktop, "ir");
  const ir = desktop.locator("#ir-registry tbody tr");
  assert.equal(await ir.count(), 1);
  assert.match(await ir.innerText(), /fixture\.ir.*fixture\.subset.*fixture\.denote.*denotational/s);
  assert.equal(await ir.getByRole("link", { name: "Fixture.Block" }).getAttribute("href"), "#/source/Fixture.Block");
  await ir.getByRole("link", { name: "Fixture.denote", exact: true }).click();
  await settle(desktop, "source");
  assert.match(await desktop.locator("main h2").innerText(), /Fixture\.denote/);
  await open(desktop, "ir/", "ir");
  await ir.getByRole("link", { name: "Example institution" }).click();
  await settle(desktop, "institution");
  assert.match(await desktop.locator("main").innerText(), /Fixture\.inst/);
  await open(desktop, "ir/", "ir", "?db=legacy.sqlite");
  assert.match(await desktop.locator("main").innerText(), /This database predates the IR registry/);

  await open(desktop, "problem/ok.a", "problem");
  const standard = answer(desktop, "Ok.a_sol");
  const outside = answer(desktop, "Fixture.outside");
  assert.equal(await standard.innerText(), "Lean standard");
  assert.equal(await outside.innerText(), "Outside profile");
  assert.equal(await answer(desktop, "Fixture.empty").innerText(), "None");
  assert.equal(await answer(desktop, "Fixture.unknown").innerText(), "Unaudited");
  await outside.hover();
  assert.match(await details(desktop).innerText(), /«test, name with <b>markup<\/b>» \(outside profile\)/);
  assert.match(await details(desktop).innerText(), /sorryAx \(outside profile, sorry placeholder\)/);
  assert.equal(await details(desktop).locator("b").count(), 0);
  assert.equal(await desktop.locator("main tr").filter({ hasText: "Fixture.outside" }).locator("td").nth(5).innerText(), "Outside profile");
  await details(desktop).hover();
  await desktop.waitForTimeout(200);
  assert.ok(await details(desktop).isVisible(), "hover remains visible while reading");
  await answer(desktop, "Fixture.unknown").focus();
  await desktop.keyboard.press("Tab");
  assert.ok(await standard.evaluate((button) => button === document.activeElement));
  assert.match(await details(desktop).innerText(), /Quot.sound \(Lean standard\).*propext \(Lean standard\)/s);
  const id = await standard.getAttribute("aria-describedby");
  assert.match(await desktop.locator(`[id="${id}"]`).textContent(), /Quot.sound/);
  await shot(desktop, "desktop-profiles");
  await desktop.keyboard.press("Escape");
  assert.ok(!(await details(desktop).isVisible()));
  assert.ok(await standard.evaluate((button) => button === document.activeElement));

  await open(desktop, "problem/ok%2Flegacy", "problem");
  assert.match(await desktop.locator("main h2").first().innerText(), /ok\/legacy/);
  assert.equal(await desktop.locator("#nav a.on").innerText(), "Problems");
  assert.equal(await desktop.locator("#nav a.on").getAttribute("aria-current"), "true");

  await open(desktop, "problem/ok.a", "problem", "?db=legacy.sqlite");
  assert.equal(await answer(desktop, "Ok.a_sol").innerText(), "Unaudited");

  for (const [name, label] of Object.entries({ standard: "Lean standard", empty: "None", unknown: "Unaudited",
    unreadable: "Unaudited", outside: "Outside profile" })) {
    await open(desktop, `formal-property/fixture.${name}`, "formal-property");
    assert.equal(await desktop.locator("main .axiom-chip").innerText(), label);
  }

  await open(desktop, "elf-file/fixture/theorems", "elf-file");
  assert.deepEqual(await desktop.locator("main table .axiom-chip").allTextContents(),
    ["kernel ✓", "Unaudited", "Outside profile", "Lean standard"]);
  assert.equal(await desktop.locator("main > p .axiom-chip").first().innerText(), "Outside profile · unaudited");

  await open(mobile, "summary", "summary");
  assert.equal(await mobile.locator("#nav").isVisible(), false);
  assert.equal(await mobile.evaluate(() => document.documentElement.scrollWidth), 390);
  const toggle = mobile.getByRole("button", { name: "Browse views" });
  await toggle.tap();
  assert.equal(await toggle.getAttribute("aria-expanded"), "true");
  await shot(mobile, "mobile-navigation");
  await mobile.locator("#nav").getByRole("link", { name: "Problems", exact: true }).tap();
  await settle(mobile, "problems");
  assert.equal(await toggle.getAttribute("aria-expanded"), "false");
  assert.equal(await mobile.evaluate(() => document.activeElement.id), "main");

  await open(mobile, "problem/ok.a", "problem");
  await answer(mobile, "Fixture.outside").tap();
  assert.ok(await details(mobile).isVisible());
  assert.match(await details(mobile).innerText(), /sorryAx/);
  const bounds = await details(mobile).boundingBox();
  assert.ok(bounds.x >= 0 && bounds.x + bounds.width <= 390 && bounds.y >= 0 && bounds.y + bounds.height <= 844);
  await shot(mobile, "mobile-profiles");
  await answer(mobile, "Fixture.outside").tap();
  assert.ok(!(await details(mobile).isVisible()), "second tap dismisses the details");

  assert.deepEqual(errors, []);
  console.log("Explorer index, deep links, IR registry, axiom data, hover, focus and touch profiles passed");
} finally {
  if (browser) await browser.close();
  if (server) server.kill();
  fs.rmSync(siteRoot, { recursive: true, force: true });
}
