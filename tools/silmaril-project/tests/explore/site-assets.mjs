// The files a copy of a generated site needs besides index.html and the database: the shell,
// the view runtime and the pinned libraries (explore-assets/), the precomputed data
// (explore-data/ and data/; the page ignores them when the copied database is not the one they
// describe), the service worker and the Mermaid bundle.
import fs from "node:fs";
import path from "node:path";

export function copyPageAssets(site, dst) {
  for (const d of ["explore-assets", "explore-data", "data"]) {
    const src = path.join(site, d);
    if (fs.existsSync(src)) fs.cpSync(src, path.join(dst, d), { recursive: true });
  }
  for (const f of ["explore-sw.js", "explore-mermaid.js"]) {
    const src = path.join(site, f);
    if (fs.existsSync(src) && !fs.existsSync(path.join(dst, f))) fs.copyFileSync(src, path.join(dst, f));
  }
}
