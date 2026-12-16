// Check the SSA documentation with the Explorer's Markdown parser and heading IDs.
// Run from the repository root. No network, Lean build or npm install is needed.
const assert = require("node:assert/strict");
const { execFileSync } = require("node:child_process");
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
function page(file, text) {
  if (pages.has(file)) return pages.get(file);
  const links = [], anchors = new Set(), seen = new Map();
  text ??= fs.readFileSync(file, "utf8");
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

function check(file, { target, fragment }) {
  assert(fs.existsSync(target), `${file} links to missing ${target}`);
  if (fragment && target.endsWith(".md")) {
    assert(page(target).anchors.has(fragment), `${file} links to missing ${target}#${fragment}`);
  }
}

// Follow local links from the index. This also checks references to public
// headers and notices, without recursively visiting unrelated projects.
const canonical = new Set([...files(home)].filter(p => p.endsWith(".md")));
const reached = new Set([index]);
for (const file of reached) {
  for (const link of page(file).links) {
    check(file, link);
    if (canonical.has(link.target)) reached.add(link.target);
  }
}
for (const file of canonical) assert(reached.has(file), `No path from ${index} to ${file}`);

// Check links into SSA from project guides, notices and module READMEs.
// Catch relative links to the former guide locations without storing a second index.
const guideNames = new Set(fs.readdirSync(path.join(home, "guides")));
guideNames.delete("README.md");
const markdown = execFileSync("git", ["ls-files", "-z", "--", "*.md"], { encoding: "utf8" });
let incoming = 0;
for (const file of markdown.split("\0")) {
  if (!file || canonical.has(file)) continue;
  const text = fs.readFileSync(file, "utf8");
  if (!text.includes("ssa")) continue;
  for (const link of page(file, text).links) {
    const { target } = link;
    const parent = path.dirname(target);
    const projectGuide = (parent === "docs/projects" || parent === "docs/projects/compilers")
      && guideNames.has(path.basename(target));
    if (projectGuide || target.startsWith("docs/projects/") && target.includes("/ssa-v2/")) {
      assert.fail(`${file} links to ${target}. Use a path under ${home}.`);
    }
    if (!target.startsWith(home + "/")) continue;
    check(file, link);
    incoming++;
  }
}
console.log(`Checked ${reached.size} SSA pages and ${incoming} incoming links.`);
