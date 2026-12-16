// Check the SSA documentation with the Explorer's Markdown parser and heading IDs.
// Run from the repository root. No network, Lean build or npm install is needed.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const { marked } = require("../../../tools/silmaril-project/src/project/explore/vendor/marked.js");
const { slugify } = require("../../../tools/silmaril-project/src/project/explore/docs.js");

const home = "docs/ssa";
const index = path.join(home, "README.md");

function* files(dir) {
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    const name = path.join(dir, entry.name);
    if (entry.isDirectory()) yield* files(name);
    else yield name;
  }
}

const pages = new Map();
function page(file) {
  if (pages.has(file)) return pages.get(file);
  const links = [], anchors = new Set(), seen = new Map();
  const text = fs.readFileSync(file, "utf8");
  marked.walkTokens(marked.lexer(text), token => {
    if (token.type === "heading") anchors.add(slugify(token.tokens, seen));
    if (token.type === "html") {
      for (const [, id] of token.raw.matchAll(/<a (?:name|id)="([^"]+)"/g)) anchors.add(id);
    }
    if (token.type !== "link" && token.type !== "image") return;
    if (/^(?:https?:|mailto:)/i.test(token.href)) return;
    const [location, fragment = ""] = token.href.split("#");
    const relative = decodeURIComponent(location.split("?")[0]);
    const target = relative ? path.join(path.dirname(file), relative) : file;
    links.push({ target, fragment: decodeURIComponent(fragment) });
  });
  pages.set(file, { anchors, links });
  return pages.get(file);
}

function check(file) {
  for (const { target, fragment } of page(file).links) {
    assert(fs.existsSync(target), `${file} links to missing ${target}`);
    if (fragment && target.endsWith(".md")) {
      assert(page(target).anchors.has(fragment), `${file} links to missing ${target}#${fragment}`);
    }
  }
}

// Follow local links from the index. This also checks references to public
// headers and notices, without recursively visiting unrelated projects.
const canonical = new Set([...files(home)].filter(p => p.endsWith(".md")));
const reached = new Set([index]);
for (const file of reached) {
  check(file);
  for (const { target } of page(file).links) {
    if (canonical.has(target)) reached.add(target);
  }
}
for (const file of canonical) assert(reached.has(file), `No path from ${index} to ${file}`);

// An old Markdown section should lead to the same section in one click.
// Old TSV paths must resolve to the canonical file, never a second copy.
const projects = "docs/projects";
const compiler = path.join(projects, "compilers");
const ledger = path.join(compiler, "ssa-v2");
const legacy = [...files(ledger)];
for (const dir of [projects, compiler]) {
  for (const name of fs.readdirSync(dir)) {
    if (/^(?:ssa|indexed-lambda-ssa|mlir-ssa|lambdassa|rtl-ssa)(?:-.*)?\.md$/.test(name)) {
      legacy.push(path.join(dir, name));
    }
  }
}
let redirects = 0, sections = 0, tables = 0;
for (const file of legacy) {
  if (file.endsWith(".tsv")) {
    const target = path.join(home, "ssa-v2", path.relative(ledger, file));
    assert.equal(fs.realpathSync(file), fs.realpathSync(target), file);
    tables++;
  } else if (file.endsWith(".md")) {
    check(file);
    const { links, anchors } = page(file);
    const [guide, ...rest] = links;
    assert(guide && canonical.has(guide.target) && !guide.fragment, file);
    for (const { target, fragment } of rest) {
      assert.equal(target, guide.target, file);
      assert(anchors.has(fragment), `${file} is missing #${fragment}`);
    }
    redirects++;
    sections += rest.length;
  }
}
assert(redirects >= 211 && tables >= 20, "Missing earlier SSA guide or table");
console.log(`Checked ${reached.size} guides, ${redirects} old pages, ${sections} section links and ${tables} table aliases.`);
