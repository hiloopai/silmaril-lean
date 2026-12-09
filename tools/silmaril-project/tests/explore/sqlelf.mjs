// The ELF tab's SQLELF view (explore/views/elf.js, marks from explore/sqlelf_status.js) on the real
// pages `sqlelf-pages` writes (elf/sqlelf/…). Checks, in a browser:
// * the ELF index lists each exported table with its outcome, row count and rows with a theorem;
// * a table page shows exactly the exported rows and cells, in order, with the rowids;
// * each row's mark is the one computed here, independently of the page, from the exported
//   theorems: proved only for a checked theorem whose claim is the row's rowid and exact cells and
//   whose axioms are the export's standard axioms; unmarked otherwise. A proved mark is a link to
//   the theorem's declaration line, with an accessible name and a tooltip;
// * each theorem's exported source is the declaration's text at that line of the repository file
//   (so the link points at the stated theorem), and it names this artifact's path and file;
// * the outcome line, the other SQLELF tables reported as not exported (not empty), and the
//   browser's SHA-256 of the exported bytes;
// * no page errors and no console errors;
// * on SYNTHETIC pages in a separate temporary directory (never the site): the ✓, ⚠, ✗ and
//   unmarked renderings, and the invalid, unsupported, overflow and empty-table outcomes.
//   node sqlelf.mjs SITE_DIR [SHOTS_DIR]
import { spawn } from "node:child_process";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { copyPageAssets } from "./site-assets.mjs";
const pw = await import(process.env.PLAYWRIGHT_CORE || "/usr/local/lib/node_modules/playwright-core/index.mjs");
const site = path.resolve(process.argv[2]), shots = process.argv[3] && path.resolve(process.argv[3]);
const repo = path.resolve(path.dirname(new URL(import.meta.url).pathname), "../../../..");
const port = 8798;
const srv = spawn("python3", ["-I", path.join(path.dirname(new URL(import.meta.url).pathname), "pages_server.py"),
  "--root", site, "--port", String(port), "--log", "/tmp/sqlelf_requests.jsonl"], { stdio: "ignore" });
const fails = [];
const check = (ok, what) => { console.log((ok ? "ok   " : "FAIL ") + what); if (!ok) fails.push(what); };
const b = await pw.chromium.launch({ executablePath: process.env.CHROME ||
  (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome") ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });
const json = (rel) => JSON.parse(fs.readFileSync(path.join(site, "elf/sqlelf", rel)));
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
try {
  await new Promise((r) => setTimeout(r, 800));
  const p = await b.newPage({ viewport: { width: 1500, height: 1000 } });
  const errors = [];
  p.on("pageerror", (e) => errors.push("pageerror: " + e.message));
  // Without elf-pages' data (a site built without it) the ELF index's fetch of elf/index.json is a 404.
  const elfData = fs.existsSync(path.join(site, "elf/index.json"));
  p.on("console", (m) => { if (m.type() === "error" && (elfData || !/404/.test(m.text()))) errors.push("console: " + m.text()); });
  const open = async (hash) => {
    await p.goto(`http://127.0.0.1:${port}/index.html#${hash}`);
    await p.waitForFunction(() => window.explore && window.explore.ready && !window.explore.busy, null, { timeout: 60000 });
  };
  const shot = async (name) => { if (shots) { fs.mkdirSync(shots, { recursive: true }); await p.screenshot({ path: path.join(shots, name + ".png"), fullPage: true }); } };
  const ix = json("index.json");
  check(ix.tables.length >= 1 && ix.tables.some((t) => t.slug === "example-exec"), "index.json lists example-exec");

  await open("/elf");
  for (const t of ix.tables) {
    const row = p.locator("main tr").filter({ has: p.getByRole("link", { name: t.title, exact: true }) });
    const text = await row.innerText();
    check(text.includes(t.outcome) && text.includes(String(t.rows)) && text.includes(t.table), `ELF index lists ${t.slug}: ${t.table}, ${t.outcome}, ${t.rows} rows`);
  }

  for (const t of ix.tables) {
    const d = json(`f/${t.slug}.json`);
    const std = new Set(d.standardAxioms);
    const T = new Map(d.theorems.map((x) => [x.decl, x]));
    // The bytes: the exported blob is the artifact, and the artifact is the repository file.
    const blob = fs.readFileSync(path.join(site, "elf/sqlelf", d.artifact.blob));
    check(blob.equals(fs.readFileSync(path.join(repo, d.artifact.path))), `${t.slug}: the exported bytes are ${d.artifact.path}`);
    // Each theorem's source is its declaration in the repository, about this artifact.
    for (const x of [...d.theorems, ...d.meaning]) {
      const lines = fs.readFileSync(path.join(repo, x.file), "utf8").split("\n");
      const at = lines.slice(x.line - 1, x.line - 1 + x.source.split("\n").length).join("\n");
      check(at === x.source && new RegExp(`theorem ${x.short.replace(/[?.]/g, "\\$&")}\\b`).test(x.source), `${x.short}: source is the declaration at ${x.file}:${x.line}`);
    }
    for (const x of d.theorems) check(x.statement.includes(d.artifact.pathDecl) && x.statement.includes(d.artifact.fileDecl), `${x.short}: the statement names ${d.artifact.fileDecl} and its path`);
    // Expected marks, computed here from the exported theorems.
    const expected = d.rows.map((r) => {
      const ts = r.evidence.map((e) => T.get(e)).filter((x) => x && x.checked === true && x.claim?.kind === "row" && x.claim.rowid === r.rowid && same(x.claim.cells, r.cells));
      const clean = (x) => x.axioms.every((a) => std.has(a));
      const pr = ts.filter((x) => x.relation === "proves"), rf = ts.filter((x) => x.relation === "refutes");
      return pr.length && rf.length ? "warning" : pr.some(clean) ? "proved" : rf.some(clean) ? "refuted" : ts.length ? "warning" : "none";
    });
    check(expected.filter((m) => m === "proved").length >= 1, `${t.slug}: at least one row is proved (${expected.join(", ")})`);

    await open(`/elf-sqlelf/${t.slug}`);
    const view = await p.evaluate(() => ({
      rows: [...document.querySelectorAll("table.sq-table tbody tr")].map((tr) => ({
        id: tr.id, mark: tr.dataset.mark, cells: [...tr.cells].slice(1, 8).map((c) => c.textContent.trim()),
        link: tr.querySelector("a.sq-mark")?.getAttribute("href") || null,
        aria: tr.querySelector(".sq-mark")?.getAttribute("aria-label") || "",
        tip: tr.querySelector(".sq-mark")?.getAttribute("title") || "",
        symbol: tr.querySelector(".sq-mark")?.textContent || "" })),
      outcome: document.querySelector("#sq-outcome")?.textContent || "",
      outcomeMark: document.querySelector("#sq-outcome .sq-mark")?.textContent || "",
      others: document.querySelector("#sq-others")?.textContent || "",
      scope: document.querySelector("#sq-scope")?.textContent || "" }));
    check(/what the Lean model evaluates to/.test(view.scope) && /does not say that an independently observed SQLELF run/.test(view.scope) && /cannot carry ✗/.test(view.scope),
      `${t.slug}: the page says a ✓ attests the model's cells, not an upstream observation, and that model rows cannot carry ✗`);
    check(view.rows.length === d.rows.length, `${t.slug}: ${view.rows.length}/${d.rows.length} rows`);
    d.rows.forEach((r, i) => {
      const v = view.rows[i] || { cells: [] };
      const want = [r.rowid, ...r.cells.map((c) => c.class === "integer" ? c.value : c.class === "text" ? (c.text === "" ? "''" : c.text) : null)];
      const ok = v.id === `sq-row-${r.rowid}` && want.every((w, k) => w === null ? (k === 6 && v.cells[k].startsWith("x'" + r.cells[5].hex.slice(0, 32))) : v.cells[k] === w);
      check(ok, `${t.slug}: row ${r.rowid} shows its exported cells (${v.cells.slice(0, 6).join(" | ")})`);
      check(v.mark === expected[i], `${t.slug}: row ${r.rowid} marked ${v.mark}, expected ${expected[i]}`);
      if (expected[i] === "proved") {
        const x = r.evidence.map((e) => T.get(e)).find((x) => x.relation === "proves");
        check(v.symbol === "✓" && /^Proved: /.test(v.aria) && v.aria.includes(x.decl) && v.tip.includes(x.decl) && v.tip.includes("axioms: " + x.axioms.join(", ")),
          `${t.slug}: row ${r.rowid}: ✓ with an accessible name and a tooltip naming ${x.short} and its axioms`);
        check(v.link === null || v.link.endsWith(`/${x.file}#L${x.line}`), `${t.slug}: row ${r.rowid}: the mark links to ${x.file}#L${x.line} (${v.link})`);
      } else if (expected[i] === "none") {
        check(v.symbol !== "✓" && /Not checked/.test(v.aria), `${t.slug}: row ${r.rowid} is unmarked`);
      }
    });
    if (d.outcome.kind === "table")
      check(view.outcome.includes(d.outcome.rows === 0 ? "zero rows" : `present table with ${d.outcome.rows} row`), `${t.slug}: outcome line: ${view.outcome.slice(0, 80)}`);
    const outcomeProved = d.outcomeEvidence.map((e) => T.get(e)).some((x) => x.relation === "proves" && same(x.claim.outcome, d.outcome) && x.axioms.every((a) => std.has(a)));
    check((view.outcomeMark === "✓") === outcomeProved, `${t.slug}: outcome mark ${view.outcomeMark || "none"} (proved by a summary theorem: ${outcomeProved})`);
    check(d.otherTables.status === "not exported" && d.otherTables.names.every((n) => view.others.includes(n)) && /not empty/.test(view.others),
      `${t.slug}: the ${d.otherTables.names.length} other SQLELF tables are reported absent, not empty`);
    // Keyboard: the first mark is focusable and focus does not throw.
    await p.focus("table.sq-table .sq-mark");
    check(await p.evaluate(() => document.activeElement?.classList.contains("sq-mark")), `${t.slug}: a mark takes keyboard focus`);
    await p.click("#sq-sha");
    await p.waitForFunction(() => /matches|differs/.test(document.querySelector("#sq-shaout").textContent), null, { timeout: 20000 });
    check(await p.evaluate(() => document.querySelector("#sq-shaout").textContent.includes("matches")), `${t.slug}: the browser's SHA-256 of the bytes matches ${d.artifact.sha256.slice(0, 12)}…`);
    await p.evaluate(() => document.querySelector("table.sq-table details")?.setAttribute("open", ""));
    await shot(`sqlelf-${t.slug}`);
  }
  check(errors.length === 0, `no page or console errors${errors.length ? ": " + errors.join("; ") : ""}`);
} finally {
  await b.close();
  srv.kill();
}
await synthetic();

// The renderer of every mark and outcome, on SYNTHETIC pages served from a separate temporary
// directory: none of these theorems exists, and nothing here is written into SITE_DIR.
async function synthetic() {
  const tmp = fs.mkdtempSync(path.join(os.tmpdir(), "sqlelf-synthetic-"));
  for (const f of ["index.html", "project.sqlite"]) fs.copyFileSync(path.join(site, f), path.join(tmp, f));
  for (const f of fs.readdirSync(site)) if (/^explore-.*\.js$/.test(f)) fs.copyFileSync(path.join(site, f), path.join(tmp, f));
  copyPageAssets(site, tmp);
  const real = json("f/example-exec.json");
  const STD = real.standardAxioms;
  const th = (decl, rel, claim, axioms = STD) => ({ decl: "Synthetic." + decl, short: decl, module: "Synthetic", file: "Synthetic.lean", line: 1,
    statement: "SYNTHETIC", source: "SYNTHETIC", axioms, standardOnly: axioms.every((a) => STD.includes(a)), checked: true, relation: rel, claim });
  const rows = real.rows.map((r) => ({ ...r, evidence: [] }));
  const rowClaim = (r) => ({ kind: "row", rowid: r.rowid, cells: r.cells });
  const theorems = [th("proved", "proves", rowClaim(rows[0])), th("extra", "proves", rowClaim(rows[1]), [...STD, "Lean.ofReduceBool"]),
    th("refuted", "refutes", rowClaim(rows[2]))];
  rows[0].evidence = ["Synthetic.proved"]; rows[1].evidence = ["Synthetic.extra"]; rows[2].evidence = ["Synthetic.refuted"];
  const base = { ...real, title: "SYNTHETIC test page", provenance: [["note", "SYNTHETIC: hand-made for the renderer test"]], meaning: [] };
  const pages = {
    "syn-marks": { ...base, rows, theorems, outcomeEvidence: [] },
    "syn-invalid": { ...base, outcome: { kind: "invalid" }, rows: [], theorems: [], outcomeEvidence: [] },
    "syn-unsupported": { ...base, outcome: { kind: "unsupported" }, rows: [], theorems: [], outcomeEvidence: [] },
    "syn-overflow": { ...base, outcome: { kind: "overflow", reason: { kind: "cell", row: 1, rowid: 2, column: "offset", value: "9223372036854775808" } }, rows: [], theorems: [], outcomeEvidence: [] },
    "syn-empty": { ...base, outcome: { kind: "table", rows: 0, rowids: [] }, rows: [], theorems: [th("empty", "proves", { kind: "summary", outcome: { kind: "table", rows: 0, rowids: [] } })], outcomeEvidence: ["Synthetic.empty"] },
  };
  fs.mkdirSync(path.join(tmp, "elf/sqlelf/f"), { recursive: true });
  for (const [slug, d] of Object.entries(pages)) fs.writeFileSync(path.join(tmp, "elf/sqlelf/f", slug + ".json"), JSON.stringify({ ...d, slug }));
  const port2 = port + 1;
  const srv2 = spawn("python3", ["-I", path.join(path.dirname(new URL(import.meta.url).pathname), "pages_server.py"),
    "--root", tmp, "--port", String(port2), "--log", "/tmp/sqlelf_synthetic_requests.jsonl"], { stdio: "ignore" });
  const b2 = await pw.chromium.launch({ executablePath: process.env.CHROME ||
    (fs.existsSync("/opt/ms-playwright/chromium-1248/chrome-linux64/chrome") ? "/opt/ms-playwright/chromium-1248/chrome-linux64/chrome" : undefined) });
  try {
    await new Promise((r) => setTimeout(r, 800));
    const p = await b2.newPage({ viewport: { width: 1500, height: 900 } });
    const open = async (slug) => {
      await p.goto(`http://127.0.0.1:${port2}/index.html#/elf-sqlelf/${slug}`);
      await p.waitForFunction(() => window.explore && window.explore.ready && !window.explore.busy, null, { timeout: 60000 });
      return p.evaluate(() => ({
        marks: [...document.querySelectorAll("table.sq-table tbody tr")].map((tr) => [tr.dataset.mark, tr.querySelector(".sq-mark").textContent, tr.querySelector(".sq-mark").getAttribute("aria-label")]),
        table: !!document.querySelector("table.sq-table"), outcome: document.querySelector("#sq-outcome").textContent,
        outcomeMark: document.querySelector("#sq-outcome .sq-mark").textContent, note: document.querySelector("#sq-empty")?.textContent || "" }));
    };
    const m = await open("syn-marks");
    check(JSON.stringify(m.marks.map(([k, s]) => [k, s])) === JSON.stringify([["proved", "✓"], ["warning", "⚠"], ["refuted", "✗"], ["none", "–"]]),
      `synthetic: proved ✓, extra axiom ⚠, refutation ✗, no theorem unmarked (${m.marks.map(([k, s]) => k + " " + s).join(", ")})`);
    check(/^Warning: /.test(m.marks[1][2]) && /^Refuted: /.test(m.marks[2][2]) && /^Not checked: /.test(m.marks[3][2]), "synthetic: each mark has its accessible name");
    if (shots) await p.screenshot({ path: path.join(shots, "sqlelf-synthetic-marks.png"), fullPage: true });
    for (const [slug, re] of [["syn-invalid", /invalid: the ELF parse rejects the bytes, so there is no table \(not an empty table\)/],
      ["syn-unsupported", /unsupported: .* so there is no table/], ["syn-overflow", /overflow: .*rowid 2, column offset, value 9223372036854775808/]]) {
      const o = await open(slug);
      check(!o.table && re.test(o.outcome) && o.outcomeMark === "–", `synthetic ${slug}: no table, unmarked outcome (${o.outcome.trim().slice(0, 70)})`);
    }
    const e = await open("syn-empty");
    check(e.table && e.marks.length === 0 && /zero rows/.test(e.outcome) && /present and has zero rows/.test(e.note) && e.outcomeMark === "✓",
      "synthetic: a valid empty table is a present table with zero rows, its outcome proved by a summary theorem");
  } finally {
    await b2.close();
    srv2.kill();
    fs.rmSync(tmp, { recursive: true, force: true });
  }
}
if (fails.length) { console.log(`${fails.length} failed`); process.exit(1); }
console.log("all passed");
