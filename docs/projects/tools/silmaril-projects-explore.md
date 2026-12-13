# Exploring a project database

`sil project explore` writes a static site, `.lake/silmaril/explore.html` and the files next to it,
that opens a silmaril project's database in the browser. It complements
[silmaril-projects.md](silmaril-projects.md), which describes the database itself (`sil project sqlite`).

```
sil project sqlite [--httpvfs [--page-size 4096]]   # writes .lake/silmaril/project.sql and .lake/silmaril/project.sqlite (with its indexes)
sil project explore [--dir .] [--db .lake/silmaril/project.sqlite] [--out .lake/silmaril/explore.html]
                    [--source-url https://github.com/<owner>/<repo> --source-rev <commit>]
```

The page holds no data. Project databases can grow large, so the page never embeds the database
or its SQL text; it opens a separate `.sqlite` file. Everything the page loads is written next to it,
so it makes no request to another origin (the one exception is the optional Lean source view, which
reads a declaration's file from `raw.githubusercontent.com` at the pinned commit, below):

| path | what it is |
|---|---|
| `explore.html` (`index.html` on the published site) | the page: about 3 kB, the shell's skeleton and what `explore` knew about the database |
| `explore-assets/app.js`, `app.css` | the app shell (`tools/silmaril-project/explore-app`, below); it uses the system's fonts and loads none |
| `explore-assets/legacy.js` | the view runtime, bundled from the files of `explore/` |
| `explore-assets/vendor/…` | the pinned sql.js, sql.js-httpvfs, cytoscape, dagre and cytoscape-dagre ([vendor/README.md](../../../tools/silmaril-project/src/project/explore/vendor/README.md)) |
| `data/` | the published collections of the default database ([DATA_CONTRACT.md](../../../tools/silmaril-project/src/project/explore/DATA_CONTRACT.md): the manifest of views with their counts, and first-viewport collections) |
| `explore-data/` | the exact first-rendering results and the full problem index for the default database (below), and the source links' module map |
| `explore-sw.js`, `explore-mermaid.js` | the range cache and the Mermaid bundle |

`explore-assets/` and `explore-data/` belong to `sil project explore`, which replaces them on every
run; like `_docs/`, a directory of either name that it did not make is refused and left alone.

## How the page finds the database

It tries these sources in order:

1. `?db=<url>`, a query parameter (relative to the page, or absolute);
2. `--db`, written into the page at generation time, relative to the page (by default the
   page and the database are both in `.lake/silmaril/`, so this is `project.sqlite`);
3. `project.sqlite` next to the page;
4. a file chosen with **open a project.sqlite**, or dropped onto the page.

Over `file://`, browsers block a page from reading other files, so only the fourth source works.
The page says so and shows where `sil project sqlite` wrote the database. A chosen file is read
into memory in the browser; nothing is uploaded.

The header shows how many bytes have been read so far and a compact source button (the file name,
`lazy`, `whole file` or `local file`, and `!` when something needs attention). The button opens a
dialog with the source, how it is read, the schema version and the transfer counts, and with a file
picker and a URL field to open another database.

## The shell, its data and its speed

The page is an app shell (Preact, `@preact/signals`, TypeScript, Tailwind CSS, built by Vite) around
the view runtime. The shell owns the chrome and the routing: a grouped sidebar (a drawer on narrow
screens), breadcrumbs, the command palette (⌘K, Ctrl+K or `/`: every view, every problem, the
registries, the tables, the docs and a few actions), the theme menu, and `#main`, where each route
renders. Summary, Browse, Problems, Lean instances, the status codes and the SQL console are the shell's
own views; every other view is the runtime's (`views/*.js`, registered as before) and renders into
the same place, so a view another task registers needs nothing from the shell.

**Its look** is the Hiloop workspace design that otto and the staff console (admin.hiloop) share
(hiloopai/hiloop `libs/ts/ui/src/workspace-theme.css`, `apps/admin/src/styles.css` and
`apps/admin/src/ui.tsx`): the same warm neutral tokens (canvas, surface, popover, sunken, hover,
selected, line, ink; link, good, warning and critical with their soft tints), each one value with its
light and dark pair by `light-dark()`, the system sans and mono fonts, and the console's grammar:
a page title over its description, sections whose headings sit over a fine rule with their tables on
the page itself (quiet small column headings, compact rows), figures with their labels above them,
thin meters, soft rounded status badges, flat tinted notices, monochrome primary buttons, and
popovers (the palette, menus, dialogs) one step above the page. The sidebar carries autoresearch's
mark beside the project's name, and the page's icon is autoresearch's favicon (inline, so no
request). The theme is the viewer's `prefers-color-scheme` unless the theme menu picks Light or Dark
(kept in `localStorage`); a script in the page's head applies it before the first paint, so a chosen
theme never flashes the other, and the browser's `theme-color` follows it. The runtime's own view
styles (`views/*.js`) are redrawn in the same tokens, so every view reads the same in both themes.

**Names in tables.** A problem's or a namespace's name in the Summary and Browse tables wraps
between its segments, after a `.`, `/`, `_` or `:` (`ui/ident.tsx` puts a soft break there), and
never inside one unless a single segment is wider than its column; its text, its copy and its
accessible name stay the whole name. A title column keeps a floor of 8rem (and about two fifths of
the Summary's table), so a narrow screen wraps the name over more lines rather than squeezing the
title to a few letters a line, and neither table scrolls sideways.

**Precomputed data.** `sil project explore` has the whole database in front of it, so it answers
what the first views would otherwise read over HTTP (`explore_data.rs`):

- `bootstrap.json`: the database's identity (size, SHA-256, its 100-byte SQLite header), its tables
  and views with their columns and row counts, its indexes, the project and meta rows, and the name
  lists of the small registries;
- `problems.json`: every problem, columnar, with exactly what the status semantics read and the
  title, module and detachment the lists show (16,488 problems: 30 kB gzipped);
- `q/<view>.json`: the results of the statements each view runs on its first rendering, listed in
  `explore/hot-queries.json`. `tests/explore/record-hot-queries.mjs SITE_DIR` records that list from
  the page; it holds statements only, which `explore` runs on the database it writes the page for
  (statements for tables a database lacks are skipped), and each result is what SQLite returns for
  that statement on those bytes.

The navigation lists the views the collection manifest (`data/bootstrap.json`, DATA_CONTRACT.md)
says have records, with their counts, so a project without Wasm, ELF or WAST files shows none of
those views; another database (a `?db=` URL, a chosen file) is read for its tables instead.

The page uses `explore-data/` only for the file it describes: it reads the served file's length and
first 100 bytes (the Range request that opens it, made in parallel with `bootstrap.json`) and
compares them. For any other
file (a `?db=` URL, a chosen file, a rebuilt database) every view reads SQLite as before, and
`?data=off` turns the data off. On silmaril's own 880 MB database the first view is drawn in about
0.3 s from a cold browser, before SQLite has opened, where the earlier page read 19 MB in 293 range
requests first.

**Queries.** Every statement goes through one layer (`explore-app/src/data/query.ts`) that keeps the
results of the open snapshot in memory (a lazily read database never changes under the page), so a
view, tab, filter or page seen before is answered at once; answers from `explore-data/` first; and
queues statements for the single SQLite worker, dropping those whose route was superseded before
their turn, so rapid navigation and typing never pile up stale work. Views keep showing their previous
content while the next loads, and filters, searches, sorting and pages are in the URL.

**Prefetching.** A link that is hovered or focused gets its data ready (precomputed results, or a
background rendering of the views whose rendering only reads), and once the page is idle the listed
views' precomputed results and the small files the Wasm, ELF, compiler and container views read are
fetched.

**Building the shell.** `npm ci && npm run build` in `tools/silmaril-project/explore-app` writes
`dist/` (committed); `explore.rs` embeds it, so `cargo build` and `sil project explore` need no Node.
`app.js` is a classic script (not a module), so a page opened from a file still loads it and offers
the file picker. The build is deterministic: rebuilding from `package-lock.json` reproduces `dist/`
byte for byte (`npm run verify` checks it; CI runs it and fails if `dist/` differs).

**Performance and walkthrough gates.** `tests/explore/perf.mjs SITE_DIR [OUT_DIR]` serves the site
with a round trip on every request (`pages_server.py --latency-ms 30`), loads it in a fresh
Chromium, then times every view in the navigation (first visit and again), the interactions people
repeat (search, status filter, sort, paging, a SQL query, the palette), drill-downs and Back/Forward.
Each must settle within 300 ms (the cold first view within 1 s; WAST, whose report is a 9 MB file,
within 1.5 s), with no console or page error, no failed or 4xx/5xx request and no request to another
origin; it writes `perf.json` and `perf.md`. A measurement over budget is measured again in a second
fresh browser, and only one that is over budget both times fails the gate (CI runners share their
CPUs); `COLOR_SCHEME=dark` runs it in the dark theme. `tests/explore/walkthrough.mjs SITE_DIR
[SHOTS_DIR]` opens every view at 1440, 1280, 768 and 390 px wide (two sizes in each theme; no error,
nothing wider than the screen) and checks the palette, the theme menu, the drawer, the SQL console and
Back/Forward. `tests/explore/theme.mjs SITE_DIR [SHOTS_DIR]` checks the design in both themes: the
first frame is drawn in the right theme (the viewer's, or a stored choice over it) and never changes
after; the workspace tokens are on screen (canvas, sidebar, header, selected row, ink, the mark) with
the system fonts and no font file; the theme menu applies a choice at once, keeps it across a reload
and returns to the viewer's preference; the problem graph is drawn in the tokens of the theme on
screen, with no filter over its canvas, and the theme menu restyles the same graph in place; and
every text of every view in the navigation, a problem page, the command palette, the SQL console
and the narrow-screen drawer meets the WCAG AA contrast (4.5:1, 3:1 for large text) against what is
behind it, in light and in dark. The three run in the Explorer workflow
(`.github/workflows/pages.yml`) on the site it builds, before it publishes (the `experience`
browser-test group).

## Graph, evidence and sources

**The graph** does not draw every problem by default. Below each parent, leaves (problems with no
children of their own) are stacked by status code: `16 × OPN` is one node. Clicking a stack lists
its problems in the side panel, and **Expand** draws them one by one (for that parent). **every
problem** draws all of them. Problems that need attention (an unexplained failure, an unmet
expectation), the focus and the root are never stacked. The count line says how many problems
the neighbourhood has, how many are drawn and how many are in stacks. Nodes are neutral, and are
marked red when they need attention (a status contrary to the expected one, or a genuine error),
grey when deprecated and with a dashed border when detached.

The graph is drawn in the workspace tokens of the theme on screen (`problemGraphStyle` in
`views/graph.js` resolves them from the page, with its system font), so its canvas is never
inverted for the dark theme, and a change of theme restyles the graph already drawn in place.
A box is the surface with ink text, a group a link-tinted box with its title (cut at a word to
fit) and the holds / fails / unknown tally of its children, and a label wraps between the segments
of a name, as the tables' names do. The legend, a disclosure (open on wide screens, closed on
phones), shows each mark as a swatch in the same tokens: group, stack, root, focus, detached,
needs attention, and the proved, refutation and instance edges. When a level is too wide for
**Fit** to be readable, the graph opens on the focus at a size its labels read at, with the focus's
parents and children from the top of the canvas when they fit.

**Evidence.** A problem's page says what its summary status rests on. These are the statuses with
that code and how each was obtained: an answer or a solving theorem (with its axioms and tier), a
refutation, an instance, a decomposition. An open problem says that nothing is recorded.

**Sources.** With `--source-url` (a GitHub repository) and `--source-rev` (a commit, 7 to 40 hex
digits), `sil project explore` writes into the page the file of each module the database names
that exists under the project's source directories. Problems and answers then link to their
modules at that commit. **view** fetches the file from `raw.githubusercontent.com` (at most 1 MiB)
and shows the lines where a text search finds the declaration, escaped. The dialog says that the
line was found by a text search. That the declaration was kernel-checked is what the database's
tier says, not the source view. `make pages PAGES_SOURCE_REV=<commit>` passes the repository and
that commit (the Explorer workflow passes the pushed commit). The commit is never guessed from a
checkout, whose HEAD may be one GitHub does not have.
Without these options the page has no source links.

**Bytes.** An artifact of the local package has a **view** button. It reads at most 64 KiB of the
file from the repository at that commit, shows it as text (when it is UTF-8) or hex, and, when it
read the whole file, says whether its SHA-256 matches the registry's. A Wasm module or component
page shows its WAT highlighted, and its bytes. Viewers are registered (`Explorer.registerViewer`),
so a view for another format is one more entry.

`tests/explore/provenance.mjs` checks these in Chromium on a `make pages` output: stacks and their
counts, expanding, "every problem", that no problem needing attention is stacked, evidence links
pinned to the commit, the source view, the byte viewer with its SHA-256 check, and the WAT
highlighting.

## The published explorer

`.github/workflows/pages.yml` ("Explorer on Hosted CAS") publishes silmaril's own project to
Hosted CAS: <https://silmaril.autoresearch.inc/> (production) and
<https://silmaril.staging.hiloop.ai/> (staging). GitHub Pages no longer serves it. The workflow
runs on every push to `main` (and by hand: a dispatched run builds and tests its site without
publishing it), and builds on hiloop's prove service (`make pages-archive`). It is not a `workflow_run`
of CI, because the prove service refuses OIDC tokens of `workflow_run` events. Its file name and
path are fixed: hiloop authz (`services/authz/src/github.rs`, `release_publisher`) admits the
Hosted CAS publish tokens only for a `push` to `main` from
`hiloopai/silmaril-lean/.github/workflows/pages.yml@refs/heads/main`.

The worker restores main's build from the shared Lake pool. `make pages-archive` runs
`make pages` with a fresh temporary `_site`, leaving any existing `_site` in the checkout
untouched. It runs `sil project dump`, `check`, `sqlite --httpvfs` and `explore` and packs
the site and the Explorer binary into `pages-site.tar.gz`. The runner extracts `_site/` and
runs a final `sil project explore` pass in its exact-revision checkout so `_site/_docs/` and
`_site/index.html` carry the pushed commit's tracked `docs/` tree (which the prove worker's
Lake-only checkout omits). The browser tests (below) run on that `_site`; then, for each
environment, `silmaril-project cas pack-site` packs it as a `vc.hiloop.site.v1` record and
`silmaril-project cas publish-site --cas-current` uploads the verified closure, moves the
namespace's `refs/site` to the record by compare-and-swap, and reads the ref back: it must name the
record's raw BLAKE3 CID (`silmaril-project cas ref-cid <site CID>` prints it; `--no-verify` skips
the read-back). The site holds only what the public repository already contains.

The gateway serves the current release at the site's paths and every release, immutably, under
`/_cas/releases/<release>/`; each response names them in `x-cas-release` and
`x-cas-release-root`. The page pins its database reads to the release it was loaded from (see
"Versions and caching" below), and the range cache keeps no copies of immutable release URLs.
`tests/explore/cas-smoke.sh` checks each publication: the published release is the one served;
the page, its assets, data, docs and compiler payloads answer; the release root is `immutable`;
and the database answers a Range request with 206, a `Content-Range` total and the SQLite header,
both at `/project.sqlite` and under the release root.

The page can be written under any name: `--out SITE/explore.html` (beside a site's own
`index.html`) puts `explore-assets/`, `explore-data/`, `data/`, `explore-sw.js`,
`explore-mermaid.js` and `_docs/` next to it, exactly as for `index.html`, and every URL the page
uses is relative to it, so the same files work from a host's root, a subdirectory or a Hosted CAS
release. `tests/explore/entry.mjs BINARY` checks both names, at the root and in a subdirectory,
served as Hosted CAS serves a release (`pages_server.py --release-root`).
For a host landing page, pass `--home-href ./` or another relative path or HTTPS URL to add
a header link. The link label defaults to `Home` and can be set with `--home-label`. It is a quiet
control at the head of the breadcrumbs, with the icon buttons' height, radius and hover in the
muted ink, divided from them by a fine rule, and it keeps its label as the header narrows: first
the search button drops its label (at 1280 px or less), then the compact brand drops its name and
Help its label (below 1024 px), then the breadcrumbs and the rule give way and the link's label is
held to 8.5rem (at 720 px or less), while the source chip shortens with an ellipsis throughout.
`tests/explore/entry.mjs` checks the control and that the header fits with no label cut short at
1280, 768 and 375 px.

When the project directory contains `docs/`, `sil project explore` packages the tracked
Markdown guides and content-validated local raster image assets (`.png`, `.jpg`/`.jpeg`, `.gif`,
`.webp`) from `docs/` into `_docs/` next to
the output page (and writes `explore-mermaid.js`, a local pinned Mermaid 11.17.2 bundle loaded
on demand with no runtime CDN dependency) and links **Project documentation** on the Summary
page to the inline `#/docs/…` view (with a secondary link to the file on GitHub at the
configured source commit when the source repository is `hiloopai/silmaril-lean`). The
`#/docs/<path>` view renders standards Markdown (headings, GitHub-compatible anchors,
reference-style links, tables, code blocks) and strict Mermaid flowcharts inline, resolves
relative cross-doc links and section fragments inside the explorer, and resolves repository
source links at the pinned revision.

To view a local build instead:

```
make project-tool && build/bin/silmaril-project dump && build/bin/silmaril-project check
build/bin/silmaril-project sqlite --httpvfs && build/bin/silmaril-project explore
npx http-server -p 8080 .lake/silmaril   # then open http://localhost:8080/explore.html
```

## Serving it over HTTP

Serve the project directory and open the page, for example:

```
npx http-server -p 8080 .lake/silmaril   # in the project directory
# then open http://localhost:8080/explore.html
```

`http-server` supports Range requests but sends a weak ETag, and `python3 -m http.server` does
not support Range requests, so with either the page reads the whole database (see below).
Hosted CAS, and `tests/explore/pages_server.py`, allow lazy reads.

### Lazy loading (HTTP Range)

The page first requests the 100-byte SQLite header with `Range: bytes=0-99` (never from the cache).

- **206 Partial Content, identity bytes, `Content-Range: bytes 0-99/<length>` and a strong
  `ETag`.** SQLite runs in a worker using [sql.js-httpvfs](https://github.com/phiresky/sql.js-httpvfs).
  Each miss requests one aligned chunk. This bounds the bytes fetched for
  sparse requests such as the corpus landing page.
- **Other responses.** When lazy loading is unavailable, plain sql.js opens the database
  from a single full response. The fallback caps downloads at 256 MiB unless the reader
  chooses **Read it whole anyway** or uses `?load=full`. When the page was generated next to the
  database, it checks the SHA-256 of the downloaded bytes and reports the result.

**The GET probe supplies length and identity.** The pinned VFS adapter uses the validated
`Content-Range` length directly and skips the worker's synchronous HEAD. A static host can
serve compressed representation metadata on HEAD, while the probe describes the raw file.
An in-database UUID is available only after a read and cannot attest to the remaining ranges.
A source commit identifies bytes only when all build inputs are pinned and the artifact URL
serves immutable bytes, as a Hosted CAS release root does. At a mutable URL the strong ETag is
checked on every read.

**Versions and caching.** Tagged range requests carry the strong ETag and length.
`explore-sw.js` caches exact ranges in Cache Storage by source URL, version and range. It
keeps the original strong validator when it reconstructs a cached 206. When it caches a new
version of a source, it drops previous versions. The initial 100-byte probe always goes to
the server. `?cache=off` skips registration, so use a fresh browser context or block service
workers to compare without an existing controller. The VFS caches blocks in memory during
the visit. For cross-origin databases, the server must expose `Content-Range`, `ETag`, and
`Content-Encoding` via CORS.

**Demand reads.** Explorer uses one SQLite page per request unless configured.
The published Explorer is generated with `explore --vfs-chunk 65536` for its default
database. Direct Corpus links use single-page reads to limit bandwidth. Tab
switches retain the chunk size chosen when the database opened. Pass a
page-aligned byte count up to 4 MiB to override the setting in
the browser, for example `?vfs-chunk=1048576` for 1 MiB. The loader reduces the block size for
databases that would otherwise fit in one block, down to one SQLite page, and trims the
last block at EOF. `?vfs-chunk=page` and invalid choices use one SQLite page.
The worker fetches only on demand. Changing this setting leaves the physical SQLite page
size intact.

To inspect reads, open with `?vfs-profile=1`, then use the browser console:

```js
const trace = await window.explore.vfsProfile();
console.table(trace.events.filter(event => event.type === "fetch"));
```

Each call drains the worker's trace of up to 8192 events. `dropped` reports additional
events since the previous drain. A `read` event is a SQLite request for bytes. A `fetch`
event records the requested block, returned range, status, acceptance, byte count and
duration. Byte offsets are zero-based with exclusive ends. Page numbers are one-based
and inclusive. Times are milliseconds relative to the worker's `timeOrigin`.
`cache-storage` marks an explorer service worker hit. `http` is the HTTP path, which can
include browser and CDN caches. The trace starts with the worker and excludes the initial
probe. Profiling is local and off by default.

`tests/explore/range_cache.mjs` exercises default partial reads without HEAD, chunk overrides,
EOF, profiling, warm cache, and replacements in Chromium against `pages_server.py`.

### One snapshot per open database

Every range read is checked in the worker, before SQLite sees its bytes: it must be a `206` of
exactly the requested bytes, of a file with the length and the strong ETag that the database was
opened at. Lazy reads need a strong ETag: a `Last-Modified` date has a one-second resolution, and a
weak ETag does not promise the same bytes, so a file replaced by another of the same size within a
second would pass for the same version. Without a strong ETag the page reads the whole file instead
(above). The first read that fails the check fails its query
(it is not retried), the source button is marked `!`, and the view says that the database changed
and offers to open the new version or another file. A query on a database that has not changed but
is damaged reports SQLite's own error (for example "database disk image is malformed"), saying that
the version is unchanged so the file itself is damaged. Before this check, a database rebuilt while
a page had it open lazily gave "database disk image is malformed" on later graph or problem
views: the page read pages of the new file under the old version's URL.

`sil project sqlite` builds the database in a temporary file next to it and renames it into place,
so a server never serves a half-written database. The service worker caches a page only for the
version its URL names, and keeps its validators so cached pages are checked like fresh ones.
`tests/explore/snapshot.mjs` replaces the served file while a page reads it. It covers a longer
file during graph navigation, a file of the same length, a replacement during a query, recovery
through a chosen file, and a damaged but unchanged file. It also checks servers with a weak ETag,
with only `Last-Modified` and with no validator (`pages_server.py --validators`). For each, the page
reads the whole file, and a same-size replacement with the same mtime leaves the opened snapshot
intact. Run against the earlier lazy reading, that case showed the new file's titles for all 12
problems not yet read. It also checks the size limit and the explicit **Read it whole anyway**.

`tools/silmaril-project/tests/explore/shell.mjs` checks the shared shell in Chromium: the
navigation built from the registered views, the source button and its dialog (keyboard, Escape,
focus), neutral status badges in one status column, rapid graph navigation (the last route wins)
and repeated switches between a local file and the lazy URL while views load: `node shell.mjs
_site [screenshots-dir]`.

`tools/silmaril-project/tests/explore/wasm_cfg.mjs` checks the Wasm function pages in Chromium
on a small and a large block CFG: the legend's edge counts against the page data, may-edges kept
but drawn only on selection, hover or request without moving any node, the inspector's exact
edges, keyboard navigation, direct links to a node, the stated dominator basis and its agreement
with the kernel-checked table, and that module call graphs and machine pages still draw. Run it on
a `make pages` output: `node wasm_cfg.mjs _site [screenshots-dir]`. `wasm_cfg_variants.mjs` checks graph variants and named dominator
bases (issue #231) on synthetic fixtures built from that output: the data's default variant, links,
relations shown as unchecked metadata, outcomes as marks rather than edges, instruction-level graphs
boxed by block with links between the two granularities, and that a kernel table is shown as evidence only for exactly
the same nodes, entry and edges.

Requirements on the server for lazy loading:

- It must answer `Range: bytes=a-b` with `206`, the identity bytes and
  `Content-Range: bytes a-b/<length>`.
- For a database on another origin, CORS must allow the page's origin and expose
  `Content-Range`, `Content-Encoding` and `ETag`.

### Indexes and `sil project sqlite --httpvfs`

Lazy loading pays off only when queries can use indexes. Primary keys and `UNIQUE` constraints do
not cover, for example, `edges(parent)`, so without more indexes following an edge reads all of
`edges`. The canonical schema therefore creates the indexes of `schema::INDEXES` in the SQL text
itself, so every project database has them, whether it is read lazily, downloaded whole, or
queried with `sqlite3`:

- edges by parent, child and kind; `summary(verdict, summary)`; `problems(detached, name)`;
  `objects(kind)` (a narrow index for counts by kind);
- reverse lookups by declaration, problem, value, CID and format (`problems(decl, name)`, `answers(problem)`,
  `problem_inputs(value)`, `value_sources(cid)`, `formats(base)` and so on).

`write_db` checks that the built file has exactly these indexes. They make the file about 30%
larger (9.97 MB instead of 7.52 MB on the large project measured below).

`--httpvfs` tunes the file using `PRAGMA page_size` (`--page-size`, 4096 by default),
`journal_mode = DELETE`, and `VACUUM`. It also runs `ANALYZE edges` so SQLite can
estimate how many rows match an edge kind and choose selective indexes for registry joins.
The browser chooses its transport block size when it opens the file.

sql.js-httpvfs supports fixed-size server files through `serverMode: "chunked"`.
The explorer describes a single server file and requests byte ranges within it.
Hosts without Range use the bounded whole-file fallback.

### Bounded queries

Every query the page issues is bounded, so a lazy read touches only part of the file:

- **Summary:** aggregates over indexes (counts by kind, verdicts, SZS codes), the first 100 groups
  by name, the first 100 problems that do not hold, and `meta`.
- **Lists:** 100 rows a page. The filter is a case-insensitive substring match, and the query
  stops once a page of matches is found.
- **Details:** each list is cut at 300 rows.
- **Graph:** one query per level for the edges out of that level, cut at 4 × *max nodes* edges.
  Node data comes from `IN (…)` lookups over the drawn nodes. A group's tally looks up at most
  500 children that are not drawn; the rest are labelled *unchecked*.
- **Cross-links:** cells are looked up by name with `IN (…)` (per column kind, or every string
  cell on the SQL page), never by loading every name.
- **SQL:** free-form, so it is unbounded. A query without `LIMIT` or an index can read the whole
  file.

### Measurements (a large project)

The database of a large project (3,550 problems, 6,322 edges) was built by `sil project sqlite` and
served from `127.0.0.1` by a small Range-capable server. The *no indexes* row is the same file
with every index dropped and `VACUUM`ed, for comparison. Headless Chrome loaded the summary and
then visited the root graph, the problem list, one problem page and a second graph. These are the
database bytes read with the earlier page-sized VFS and its sequential read-ahead. The
table excludes HTML and CDN assets.

| database | mode | after the summary | after all five views |
|---|---|---|---|
| canonical, 4096 B pages (9.97 MB) | whole file | 9.97 MB | 9.97 MB |
| canonical, 4096 B pages | lazy | 0.75 MB (111 requests) | 2.36 MB (258 requests) |
| `--httpvfs --page-size 1024` (10.6 MB) | lazy | 0.54 MB (185 requests) | 2.01 MB (401 requests) |
| no indexes, 4096 B pages (7.52 MB) | lazy | 3.28 MB (97 requests) | 4.65 MB (360 requests) |

Time to the first summary was 0.6–1.2 s in every mode on loopback, so time does not tell the
modes apart there. Over a real network, fewer bytes should load faster, while many small
requests add latency.

## What it shows

- **Summary:** the local project row, object counts by kind, and derived verdicts
  (holds/fails/unknown by summary code). It also shows statuses by SZS code with their
  coarsening, the root, the groups, the first problems that do not hold, and `meta`.
- **Progress** (`#/progress`, `views/progress.js`): every family of the project (the children of
  its root group), with each problem reachable through `children` edges counted once per family in
  exactly one of holds, fails and open, and apart from those: deprecated, expected open, findings,
  **axiomatic** (an answer uses an axiom beyond `propext`, `Classical.choice`, `Quot.sound`), **not
  kernel** (settled at another tier) and detached. A project classifies its problems into
  **dimensions** with groups named `<prefix>.dimension.<d>`, `d` one of `inventory` (what the
  artifacts are), `decomposition` (where the functions are) and `semantic` (what the code does);
  the page cross-tabulates families and dimensions, lists problems in no dimension group as
  unclassified, and reads nothing from names or titles. Unit tests: `tests/explore/progress.test.mjs`.
- **Graph:** the problem DAG from `edges`, with the root on top (dagre layout).
  - Problems are coloured green, red or grey by their derived verdict. Groups are boxes labelled
    with their counts of children that hold, fail or are unknown.
  - Refutation routes are dashed, instance edges are dotted, and proved edges (`via`) are thick.
  - The graph starts at the root and shows whole levels below the focus, up to *depth*, while
    the total stays within *max nodes* (300 by default). A node with children that are not
    drawn shows `(+N hidden)`; `(+ more, not read)` marks a node whose edges were not read
    because of the edge cap.
  - The focus box suggests up to 30 problem names that contain the typed text.
  - Click a node to see its details in the side panel. Double-click a node to refocus on it.
- **Problems, Artifacts, Values, Formats:** paged, filterable tables. Each problem, value, format
  and artifact (CID or sid) has a detail page:
  - a problem's judgement, arguments, inputs, answers with their axioms, statuses, edges in and
    out (children with their verdicts), and the value sources it is the obligation of;
  - a value's sources (CID, format, obligation and its verdict) and the problems over it;
  - a format's laws, families, derived formats and values;
  - an artifact's paths, tool facts, and the values and problems that read it.
- **Lean instances** (`#/lean-instances`) lists classes from the project and its imports.
  Search by class or defining module. Select a target such as `#/lean-instances/Add`,
  then search its rules, defining and registering modules, or scoped namespaces. A rule
  link shows all its registrations. The [registry](silmaril-projects.md#lean-classes-and-instance-registrations)
  records persisted registrations. It does not run instance search or track which rules are active.
  Project problem instances remain under Problems.

  The generated class directory includes distinct rule and registration counts. When precomputed
  data is unavailable, the browser caches the class names and modules in indexed batches and
  shows counts for the current registration page only. Each page seeks by target and registration
  key. A submitted substring search may read all registrations for that target. Databases without
  the three Lean registry tables omit this sidebar entry.
- **WAST:** the commands of the spec test suite slice of [wasm-wast.md](../wasm-wast.md), one row
  per command: the input, the expected outcome, the interpreter's observation, the claim (row
  and strength), its answer in the open database, the reason a command is unsupported or
  undetermined (with counts) and the oracle's result. It reads `wast/report.json` and
  `wast/oracle.json` next to the page (`python3 -I tools/wasm-wast/gen.py site DIR`).
- **SQL:** a free-form query box with example queries. Results link every cell that names a
  known problem, value, format or artifact.

## Pinned scripts

The page loads these exact versions from `explore-assets/vendor/`, each checked against an SRI hash
(the hashes the page used to pin them on the CDNs; the files are byte-identical). The worker and the
WASM files are fetched with `fetch(…, {integrity})`. The VFS worker is adapted after integrity
verification and runs with its WASM from `blob:` URLs. Review the exact-match adapter
against the upstream source when changing the VFS version. The SQL and graph libraries load when a
view needs them, not with the page.

| library | version | files |
|---|---|---|
| sql.js-httpvfs | 0.8.12 | `index.js`, `sqlite.worker.js`, `sql-wasm.wasm` |
| sql.js | 1.12.0 | `sql-wasm.js`, `sql-wasm.wasm` (and `sql-wasm.wasm.js`, the same bytes for a page opened from a file) |
| cytoscape | 3.30.2 | `cytoscape.min.js` |
| dagre | 0.8.5 | `dagre.min.js` |
| cytoscape-dagre | 2.5.0 | `cytoscape-dagre.js` |

The template is `tools/silmaril-project/src/project/explore.html`. `explore.rs` fills in the title and
the database URLs, and bundles the view runtime (`explore-assets/legacy.js`) from the files of
`explore/` in the order of its `SCRIPTS` list:

| file | what it holds |
|---|---|
| `core.js` | constants, page state, small helpers |
| `ui.js` | shared components: links, status badges, the dialog, the byte viewer and WAT highlighting |
| `table.js` | tables and definition lists that link the names they show |
| `vfs-transport.js` | HTTP probe, snapshot guard and service worker registration |
| `vfs.js` | demand block policy, pinned worker adapter and opt-in trace |
| `db.js` | opening a database (lazy, whole, local file) and the source button and dialog |
| `schema.js` | decoders for stored JSON values, with missing and malformed input represented explicitly |
| `data.js` | bounded SQLite queries and row adapters shared by answer and formal views |
| `axioms.js` | dependency profiles, chips and accessible details |
| `view-registry.js` | route IDs, renderers and parent tabs |
| `navigation.js` | the runtime's view groups (the shell draws the navigation) |
| `router.js` | per-route query context, `renderView` (the shell routes) and the `Explorer` API |
| `graphs.js` | dominators and dominator trees shared by graph views |
| `docs.js` | sanitized Markdown and strict Mermaid SVG renderer for packaged project guides |
| `views/*.js` | the views, each registering itself |
| `main.js` | the bridge to the shell (`window.ExploreLegacy`) |

### Views

A view is a route `#/<id>/<arg>`. A file in `explore/views/` registers its views, and one line in
`SCRIPTS` (`script!("views/<file>.js")`, before `main.js`) adds the file to the page:

```js
Explorer.registerView({
  id: "languages",          // the route: #/languages/<arg>; [a-z][a-z0-9-]*, unique
  title: "Languages",       // shown in the navigation
  nav: 75,                  // include in navigation; orders views under More
  tab: "languages",         // the navigation entry to highlight (default: id)
  async render(arg, ctx) {  // HTML, or { html, init, dispose }
    const rows = await ctx.q("SELECT name FROM problems ORDER BY name LIMIT 20");
    return { html: await Explorer.ui.table(rows), init() { /* wire controls */ } };
  },
});
```

The shell groups the navigation (`explore-app/src/nav.ts`: Overview, Problems & proofs, Logic &
models, Programs & binaries, Project data) and lists a view only when the database has its tables,
or, for the views that read files next to the page, when the collection manifest lists records.
A registered top-level route outside the listed groups appears under More. A detail route
highlights its `tab` and keeps its own hash. Narrow screens open the same navigation with the
**Browse views** button.

### Axiom profiles

The **Lean standard** chip means the recorded dependency list is a nonempty subset of the
project checker's standard axioms. **None** means the exporter recorded an empty dependency
list. **Unaudited** means dependency data is missing or unreadable. **Outside profile** means
one or more named dependencies are outside the standard set. A file with both outside
dependencies and incomplete data shows both. The ELF **kernel ✓** chip additionally requires
the exporter's checked status and a complete in-profile list. Focus, hover, or tap a chip to
read the exact names and their classifications. Escape dismisses the details.

The profile describes axiom dependencies. A future decision-procedure display can use a
separate, explicit evidence field to identify the checker, its trust basis and what it checked.
The axiom classifier continues to use the recorded names and the checker's standard list.

### Route context

`ctx` belongs to one rendering of one route over one database: `ctx.q`, `ctx.tq` (empty when a
table is missing), `ctx.first` and `ctx.exec` query it, `ctx.alive()` says whether it is still
current, and `ctx.onDispose(fn)` releases resources when the route changes. Once the reader has
moved on or opened another database, every query of the old rendering rejects (and the router
ignores it), so a slow query can never write into the current page.

`Explorer.ui` holds the shared components: `esc`, `href`, `link`, `table(rows, cols, opts)`
(opts: `hints`, `render` for computed columns, `badges`, `nowrap`, `label`, `limit`), `tableOf`,
`dl`, `axiomChip(recordedDependencies)`, `statusBadge(nameOrStatus)` and `statusInfo`, `dialog({ title, body, actions })` (a modal
`<dialog>`), `viewer(bytes, { name, total, lang, limit })` (bounded text/hex/WAT views;
`Explorer.registerViewer` adds views), `highlightWat` and `hexDump`. Everything they show is
escaped.

Status badges show a problem's summary as a three-character code (THM, OPN, SAT, UNS, CSA, UNK, and
NOC for the stored code `contingent`) in a neutral style. A closed proposition (arity 0) also
shows its truth value: `THM·true`, `UNS·false`. SAT counts as true and CSA as false there; there is
no CTH or TAU relabelling. A problem may have an expected status (`problems.expect`). The badge
compares it as `sil project check` does (W1): the expectation is met when it is the summary, or
one of the problem's established statuses (the `statuses` table, which holds the arity-0 closure
THM ⇒ SAT, UNS ⇒ CSA), or the summary is `contingent` and SAT or CSA is expected.
`Explorer.ui.statusInfo(s).outcome` is one of:

| outcome | when | badge |
|---|---|---|
| `none` | no expected status | neutral, whatever the verdict: a refutation is not a failure by itself |
| `pending` | an expected status, and the summary is not known (OPN, UNK) | neutral; the title names the expectation |
| `match` | the expectation is met | a quiet green ✓ |
| `mismatch` | a known summary that does not meet the expectation | an error: `!` |
| `error` | a finding classifies the problem as a genuine `error` | an error: `!` |

Statuses that hold together vacuously (THM and UNS over an empty carrier) are not an error by
themselves. `Explorer.ui.expectationSummary(list)` counts a group's outcomes. Its `allMet` is
true only when every problem has an expectation and meets it; a missing or unknown one is not a
pass. It counts expectations and is not a claim about the problems' conjunction. Deprecated
problems are struck through. The badge's title spells out the code with its SZS name, the stored
code when it differs, the closed truth value, the established statuses, the verdict, the
expectation and the markings. `contingent` (SAT and CSA both hold) is shown as
NOC, SZS's NoConsequence: "some interpretations are models of Ax, some models of Ax are models of
C, and some models of Ax are models of ~C" (current: [SZS Success ontology](https://szs.tptp.org/success);
historical: [Sutcliffe, The SZS Ontologies for Automated Reasoning Software (2008)](http://tptp.org/cgi-bin/SeeTPTP?Category=BibTeX&File=Sut08-KEAPPA)).
The display is one-to-one. The database keeps `contingent`, and its meaning is the SZS catalogue's
to define. THM is kept as stored and not shown as TAU. With no axioms THM and TAU coincide, but
the project's name for a proved problem is THM, "all models of Ax are models of C". The display
depends only on the stored code; the verdict shown is the database's (UNS fails a closed
proposition only). Over an empty domain no witness exists, so SAT, and therefore `contingent`,
cannot be established there; such problems show their stored code unchanged. A
deprecated problem's page links its replacements, and a replacement's page links what it
replaces.

### Sections

Other tasks add blocks to existing pages without editing their views:

```js
Explorer.registerSection({
  id: "acceptors",                       // unique, [a-z][a-z0-9-]*
  title: "Acceptor interpretations",
  on: ["wasm-component", "wasm-module", "artifact"],
  order: 10,
  async render(subject, ctx) {           // HTML, or "" to add nothing
    // subject: { kind, cid, sha256, name, ... } of the page's registered blob
    const rows = await ctx.tq("some_table", "SELECT ... WHERE cid = ?", [subject.cid]);
    return rows.length ? await Explorer.ui.table(rows) : "";
  },
});
```

Subjects: `artifact` is `{ kind, cid, sid, name, type, sha256, size }`. `wasm-component` and
`wasm-module` are `{ kind, slug, title, cid, cidVia, sha256, name, path }`, the registered blob
(`cid` is null for an embedded module). A module that wasm-pages built from a Lean value has no
CID, only the SHA-256 of its encoded bytes. When exactly one registered artifact has that SHA-256,
its CID becomes the subject's, with `cidVia: "sha256"`. Registrations keyed by CID, such as a
language under an interpretation (`op := artifact`), then show on the module's page. Sections render after the page's identity block. One that throws
shows its error in its own block, and the page still renders. If the route or the database changes
while a section renders, that is not caught: it goes to the router like any query of the view. Link
a language with `Explorer.ui.href("languages", key)`.

## Limitations

- The Lean source view reads the declaration's file from `raw.githubusercontent.com` at the pinned
  commit; everything else the page loads is next to it.
- sql.js-httpvfs opens one database per worker. When a file is opened afterwards, the old
  worker stays until the page is closed.
- A lazily read database stays on the version it was opened at. When the file on the server is
  replaced (rebuilt, redeployed), the next read of a page not yet in memory fails its query and the
  page says that the database changed, with a button to open the new version; it never mixes the
  two. Two versions are told apart by the strong ETag and the length of range responses. A server
  without a strong ETag gets whole-file reads, up to 256 MB unless the reader asks for more. The
  check trusts the server's strong ETag to name the bytes, as HTTP requires.
- On a large project, dagre stays responsive only for a few hundred nodes, so the graph shows
  only a neighbourhood. A wide level, such as 3,400 problems at one depth, is cut off.
- A child that belongs to several groups is drawn once, with an edge from each group. Groups
  are drawn as box nodes, not as enclosing compound boxes.
- The page targets schema `silmaril.project-db.v0.1` and warns about any other schema. Queries
  against missing tables may fail.
