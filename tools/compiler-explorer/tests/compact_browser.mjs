import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdir, readFile, writeFile } from "node:fs/promises";
import { join } from "node:path";

const [base, head, output] = process.argv.slice(2);
assert.ok(base && /^[a-f0-9]{40}$/.test(head) && output, "usage: compact_browser.mjs BASE HEAD OUTPUT");
const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "playwright-core");
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
const cases = [
  { id: "compiles-to/straight/O0/add3", side: "source", role: "compact", proofs: ["compact_projection"], needle: "compact-c-i32-v1", image: "signed-int" },
  { id: "compact/layout/member", side: "target", role: "target", proofs: ["layout_projection", "core_elaboration"], needle: "compact-c-layout-lp64-v1", image: "layout" },
  { id: "compact/scalars/narrowing", side: "target", role: "target", proofs: [], needle: "compact-c-scalars-v1", image: "scalars" },
  { id: "compact/template/doubling", side: "target", role: "target", proofs: [], needle: "expr-hole 0", image: "template" },
  { id: "compact/layout-scalar/field-cast", side: "target", role: "target", proofs: [], needle: "compact-c-layout-lp64-v1", image: "field-cast" },
];

await mkdir(output, { recursive: true });
const browser = await chromium.launch();
try {
  const page = await browser.newPage({ viewport: { width: 1440, height: 900 } });
  const errors = [];
  const receipts = [];
  page.on("pageerror", error => errors.push(error.message));
  await page.goto(base);
  for (const fixture of cases) {
    const manifestPath = `examples/compiler-explorer/manifests/${fixture.id.replaceAll("/", "--")}.json`;
    const manifestBytes = await readFile(manifestPath);
    const manifest = JSON.parse(manifestBytes);
    const response = await page.request.get(new URL(`api/problems/${encodeURIComponent(fixture.id)}`, base).href);
    assert.ok(response.ok(), fixture.id);
    const view = await response.json();
    assert.equal(view.manifest_sha256, digest(manifestBytes));
    assert.equal(view.bindings_checked, fixture.proofs.length > 0);
    const proofs = {};
    for (const key of fixture.proofs) {
      const theorem = view.obligations.find(obligation => obligation.id === key);
      assert.equal(theorem.statement, manifest.obligations.find(obligation => obligation.id === key).statement);
      assert.equal(theorem.status, "proved");
      assert.equal(theorem.evidence.origin, "exporter-run");
      assert.equal(theorem.evidence.export_status, "kernel");
      assert.equal(theorem.evidence.git_commit, head);
      const link = theorem.links.find(candidate => candidate.label === theorem.evidence.decl);
      assert.ok(link.url.includes(`/blob/${head}/`));
      proofs[key] = { decl: theorem.evidence.decl, evidence: theorem.evidence.evidence_sha256, link: link.url };
    }
    if (!fixture.proofs.length) assert.deepEqual(view.obligations, []);

    const hashes = {};
    for (const [role, artifact] of Object.entries(manifest.artifacts)) {
      const download = await page.request.get(new URL(`api/artifacts/${artifact.sha256}`, base).href);
      assert.ok(download.ok(), `${fixture.id}: ${role}`);
      const bytes = await download.body();
      assert.deepEqual(bytes, await readFile(artifact.path));
      assert.equal(digest(bytes), artifact.sha256);
      hashes[role] = artifact.sha256;
    }
    const picker = page.locator("#compact-example");
    await picker.locator(`option[value="${fixture.id}"]`).waitFor({ state: "attached" });
    await picker.selectOption(fixture.id);
    const pane = page.locator(`#${fixture.side}`);
    const title = page.locator(`#${fixture.side}-title`);
    await title.getByText(manifest.artifacts[fixture.role].path, { exact: false }).waitFor();
    await title.getByText("formatted · display only", { exact: false }).waitFor();
    await pane.getByText(fixture.needle, { exact: false }).first().waitFor();
    assert.equal(await page.locator(".line.linked").count(), 0);
    if (fixture.image !== "signed-int") {
      await page.locator("#selection").getByText("No fragment coordinate links", { exact: false }).waitFor();
    }
    const stage = page.locator(`#${fixture.side}-stage`);
    if (fixture.proofs.length) {
      await stage.getByText("verified", { exact: true }).waitFor();
      const binding = proofs[fixture.proofs[0]];
      assert.equal(await stage.locator(`a[title="${binding.decl}"]`).getAttribute("href"), binding.link);
      assert.equal(await stage.locator(`code[title="SHA-256 ${hashes[fixture.role]}"]`).count(), 1);
      const origins = stage.getByRole("link", { name: "Source origins by preorder node ID" });
      assert.ok((await origins.getAttribute("href")).endsWith(hashes.layout_origins || hashes.compact_origins));
    } else {
      await page.getByText("relation · no semantics", { exact: true }).waitFor();
      assert.equal(await page.locator(".trust-verified").count(), 0);
    }
    const exact = page.locator(`#${fixture.side}-links a[download]`);
    assert.ok((await exact.getAttribute("href")).endsWith(hashes[fixture.role]));
    await page.screenshot({ path: join(output, `${fixture.image}.png`) });
    await page.locator(`#${fixture.side}-exact`).check();
    await title.getByText("exact text", { exact: false }).waitFor();
    assert.equal((await pane.locator(".tx").allTextContents()).join("\n"),
      await readFile(manifest.artifacts[fixture.role].path, "utf8"));

    if (fixture.image === "scalars") {
      await page.selectOption("#target-show", "signed");
      await title.getByText("cast-signed.sexp", { exact: false }).waitFor();
      assert.ok((await exact.getAttribute("href")).endsWith(hashes.signed));
    }
    if (fixture.image === "template") {
      await pane.getByText("stmt-hole 1", { exact: false }).first().waitFor();
      await page.selectOption("#source-show", "checks");
      await page.locator("#source-title").getByText("CompactTemplate.lean", { exact: false }).waitFor();
    }
    if (fixture.image === "field-cast") {
      await page.selectOption("#source-show", "core");
      await page.locator("#source-title").getByText("field-cast.core.sexp", { exact: false }).waitFor();
      await page.selectOption("#target-show", "scalar");
      await title.getByText("field-cast.scalar.sexp", { exact: false }).waitFor();
      await pane.getByText("compact-c-scalars-v1", { exact: false }).first().waitFor();
      assert.ok((await exact.getAttribute("href")).endsWith(hashes.scalar));
      await page.selectOption("#target-show", "results");
      await title.getByText("results.tsv", { exact: false }).waitFor();
      const results = await readFile(manifest.artifacts.results.path, "utf8");
      assert.equal((await pane.locator(".tx").allTextContents()).join("\n"), results);
      assert.ok(results.includes("-1\t-1\t-1\t255\t255\t255\t255\t"));
      assert.ok(results.includes("300\t300\t300\t44\t44\t44\t44\t"));
      assert.equal(await page.locator(".trust-verified, .line.linked").count(), 0);
      await page.screenshot({ path: join(output, "field-cast-results.png") });
    }
    if (fixture.image === "layout") {
      await page.locator("#questions").getByText("No whole-program claim", { exact: false }).waitFor();
      await page.selectOption("#source-show", "core");
      await page.locator("#source-stage").getByText("verified", { exact: true }).waitFor();
      assert.equal(await page.locator(`#source-stage a[title="${proofs.core_elaboration.decl}"]`).getAttribute("href"),
        proofs.core_elaboration.link);
      await page.selectOption("#target-show", "layout_origins");
      await title.getByText("member.origins.sexp", { exact: false }).waitFor();
      assert.equal(await page.locator(".line.linked").count(), 0);
    }
    receipts.push({ id: fixture.id, head, manifest: view.manifest_sha256, proofs, hashes });
    console.log(`${fixture.id}: ${Object.keys(hashes).length} exact artifacts, ${Object.keys(proofs).length} exporter proofs`);
  }
  assert.deepEqual(errors, []);
  await writeFile(join(output, "receipt.json"), JSON.stringify(receipts, null, 2) + "\n");
} finally {
  await browser.close();
}
