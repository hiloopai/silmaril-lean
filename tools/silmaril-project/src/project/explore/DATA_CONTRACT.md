# Explorer static data, version 1

`sil project explore --db SITE/project.sqlite --out SITE/index.html` (or any other page name, such as `SITE/explore.html`: `data/` is written next to the page) reads the SQLite snapshot and any public sidecar inventories already in SITE. `make pages`, whose site `.github/workflows/pages.yml` publishes to Hosted CAS, invokes it after producing those inventories. A page built without a database opens through the usual source picker or HTTP Range backend.

## Reading a snapshot

The generated HTML's `db-meta` JSON element carries `url`, `size`, `sha256` and `buildId`. Given the page directory, the two HTTP resources are `data/bootstrap.json?v=<buildId>` and `data/views/<id>.json?v=<buildId>`. Serve these as ordinary cacheable, compressible JSON. The query parameter separates HTTP cache entries. The **body** must also match the page's version and build ID. The build ID covers the database digest, the projections, the packaged inventories and the project metadata. Two builds of identical inputs can differ in generation time.

```js
const b = await window.ExplorerShards.bootstrap();
const initial = b?.views.systems.available && await window.ExplorerShards.view("systems");
if (initial) renderSystems(initial.rows, initial.facets, initial.series);
else openSystemsThroughSQLite();
```

The loader shares in-flight and successful reads for the lifetime of the default source. It returns `null` on a missing resource, a failed validation or a file/overridden source. Failed fetches can be retried. Source changes invalidate pending reads. Never combine a cached page's counts with rows from a different snapshot.

The app shell (`tools/silmaril-project/explore-app`) reads the manifest for its navigation (which
views are listed, and their counts). It draws the views themselves from `explore-data/` (the exact
results of their first renderings and the full problem index; docs/projects/tools/silmaril-projects-explore.md),
so nothing in the page paints these first viewports: they are for views and tools that want a
collection's first rows without SQLite.

## Wire types

```ts
type Scalar = string | number | null
type Row = Record<string, Scalar>
type Count = { value: Scalar, count: number }
type Entry = { title: string, group: string, available: boolean, total: number }
type SearchHit = {
  kind: "view" | "system" | "language" | "problem" | "machine" | "target"
  label: string, route: string, arg: string, filter?: { target: string }
}
type Bootstrap = {
  version: 1, buildId: string, generatedAt: string, dbSha256: string, dbSizeBytes: number
  projectMeta: {
    name: string | null, description: string | null, root: string | null,
    revision: string | null, schemaVersion: string | null, corpusOnly: boolean
  }
  views: Record<string, Entry>, quickSearch: SearchHit[], summary: Summary
}
type View = {
  version: 1, buildId: string, id: string, total: number,
  rows: Row[], facets: Record<string, Count[]>, series: Record<string, unknown>
}
type Summary = {
  problems: number, activeProblems: number, groups: number, deprecated: number,
  holds: number, fails: number, open: number, answers: number, artifacts: number,
  objectsByKind: {kind: string, count: number}[],
  edgesByKind: {kind: string, count: number}[],
  storedStatuses: {status: string, count: number, problems: number}[],
  statusGroups: {
    summary: string, verdict: string, closed: 0 | 1, expect: string | null,
    established: string | null, deprecated: 1 | null, finding: string | null,
    expected_open: 0 | 1, count: number
  }[],
  highlights: {problem: string, classification: string, note: string | null}[]
}
```

`generatedAt` is UTC ISO 8601. `revision` uses the supplied source revision, the local project row, then the corpus receipt. Unrecorded revisions and schema versions are null. `activeProblems` excludes groups and deprecated problems. `holds + fails + open = activeProblems`. `open` in this equation counts active problems whose verdict is unknown. The open *attention list* uses the badge semantics and can have a different count. The grouped inputs to `StatusSemantics.problemStatus` retain simultaneous established codes (comma-separated), closed versus parameterized arity and exclusions. The JS loader adds three maps to `summary` on read: `displayStatuses`, `attention` and `excluded`, each keyed by the same strings as the live dashboard. Highlights are the first eight recorded findings in problem-name order. The database has no chronological finding timestamp.

Quick search can filter the array in memory. Build links as `#/<route>/<encodeURIComponent(arg)>`, omitting the last slash for an empty argument. Apply a target hit's structured filter in the Corpus view. Treat all record text as text when rendering.

## Collections

All 24 sidebar routes plus the Docs and Schema index routes have a manifest entry. `available` means the published initial collection has records. Missing optional registries or sidecars yield `total: 0, available: false`. Fetch only available entries. Total always counts the whole collection in the units below. Pages carry at most 40 rows. Facets cover the full collection and contain up to 32 values per field, ordered by descending frequency, then value. A missing facet key means that dimension has no precomputed facet. SQL ordering uses SQLite's default collation unless an explicit sort column is listed.

| ID | Rows, order and units of total | Facets or additional series |
|---|---|---|
| summary | metric, count, in dashboard order | The bootstrap supplies all breakdowns |
| browse | name, problems, one top-level namespace per row, by name | Dots inside Lean guillemets stay in the name |
| progress | family, problems, holds, fails, open, by family | families repeats the plotted rows. A shared leaf counts once per family |
| problems | name, kind, title, module, arity, expect, summary, verdict, by name | kind, summary, verdict |
| graph | parent, child, kind, outgoing local-root edges, by child and kind | kind, nodes with name, kind, title, summary, verdict |
| formal | name, title, variant, institution, row_order, by row_order then name | variant |
| logics | name, title, decl, kind, all institutions, rooms and three edge kinds, by kind and name | kind |
| systems | name, title, op, reading, interpretation, room, by name | op, reading, byOperation |
| interpretations | name, decl, input, abi, environment, kind, by kind and name | kind distinguishes language and system records |
| languages | name, title, domain, op, decl, semantics, by name | domain, op |
| corpus | id, project, version, target, optimization, stripping, name, sha256, configuration, lean_status, sorted by project/version/target/optimization/stripping/name/id | All six filter dimensions, plus metadata as key/value records |
| compiler | declaration, function_symbol, status, statements in the published compiler corpus index order | integration contains the published fixture-problem and obligation counts |
| ir | family, subset, syntax, model, semantics, institution, by family/subset/model | family |
| c-artifacts | path, sha256, size, C entries of the compiler artifact catalog in catalog order | SHA-256 identifies the detail page |
| elf | slug, title, path, size, type, machine, sections, functions, theorems, sha256, in file index order | type |
| wasm | kind, slug, title, size, imports, exports, components followed by modules in index order | kind |
| containers | name, title, expect, summary, verdict, pos, children of containers.examples by pos and name | verdict |
| component-tests | name, wasm, size, sha256, lean, strength, in report order | Each row describes one binary |
| machines | name, n_states, n_labels, n_edges, deterministic, module, by name | deterministic |
| artifacts | name, cid, type, size, registry, by name and CID | type |
| formats | name, input, value_type, base, printer, module, by name | input |
| values | name, format, parses, module, by name | format |
| sql | name, type, SQLite tables and views, by name | type, including SQLite statistics tables |
| wast | id, file, line, type, status, invoke, problem, in report order | file, status, counts from the pinned report |
| docs | path, bytes, packaged Markdown only, index first then path | index is the relative default document path |
| schema | name, type, user tables and views, by type and name | type |

Sidecar projections omit absent or non-scalar fields. Read an explicit `null` as an unrecorded value. The bootstrap budget is 150,000 raw bytes. Each encoded view has a 96 KiB budget, with up to 48 KiB for its row array. Use the full SQLite backend for later pages of database collections and the original published inventories for deeper sidecar records.

## Benchmark

Serve the generated directory and run Chromium against the actual routes. The delay applies per HTTP response, including JSON and SQLite Range responses.

```sh
T=tools/silmaril-project/tests/explore
python3 "$T/pages_server.py" --root _site --port 8766 --log /tmp/pages-requests.jsonl --latency-ms 20
# In another shell:
node "$T/shard-latency.mjs" http://127.0.0.1:8766/ --cold
node "$T/shard-latency.mjs" http://127.0.0.1:8766/ --full
node "$T/shard-latency.mjs" http://127.0.0.1:8766/ --cold --no-sqlite
```

Set `CHROME` and `PLAYWRIGHT_CORE` to local installations if needed. Each JSONL row records elapsed time to visible populated data across a rendering opportunity, its source, and observed SQLite bytes and requests. `--cold` creates a fresh browser context for each direct URL. The default measures first and repeat visits in one context. `--full` also waits for the existing view's controls and queries to settle. `--legacy` measures the pre-shard renderer without enforcing the new first-viewport budget. Add `--audit=/tmp/trace.jsonl --drill` to record actual SQL and bindings from the available landing and sampled detail routes.

For a schema audit, run `python3 tools/silmaril-project/tests/explore/query-audit.py /tmp/project.sqlite /tmp/trace.jsonl > /tmp/plans.json`. It indexes expanded statements and their bound query plans, maps the SQL literals in all view modules and shared readers to the trace, and plans the remaining literal queries locally. The trace includes whichever filters and detail records were exercised. User-entered SQL is open-ended.

The shell uses manifest availability and counts when building the navigation. Opening a file or an overridden URL switches back to live schema discovery. If an unrelated SQLite schema reuses a registry table name with incompatible columns, generation keeps the standalone reader. A WAL-backed build projects only the main database file's contents, which are the bytes served at the public database URL.
