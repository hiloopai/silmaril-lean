# SQLite census explorer

A single-file HTML explorer for the SQLite 3.54.1 census measurements: filterable,
sortable tables with drill-down histograms, provenance, units and scope for each dataset.

`build.py` writes three deterministic files (sorted keys and rows, no timestamps):

| File | Schema | Contents |
|---|---|---|
| `census.v1.json` | `silmaril.sqlite-census-explorer.v1` | identity, cross-checks, datasets |
| `telemetry.v1.json` | `silmaril.sqlite-census-explorer.lean-telemetry.v1` | optional Lean build/import/proof timings |
| `index.html` | — | `viewer.html` with both JSON documents embedded; no network requests |

Telemetry is a separate document so it can be refreshed (`--telemetry new.json`) without
changing the census.

## Datasets and sources

| Dataset | Status | Source |
|---|---|---|
| `source_files` | open PR | #7433; rows re-derived from the public `sqlite-src-3540100.zip` Fossil F records |
| `elf_functions` | open PR | #7434 `scripts/hdd-bench/sqlite-functions/eligible-ranges.json` |
| `preprocessing` | merged | `corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/build-queries/` on main |
| `lean_store` | open PR | #7424 committed tree (source sizes), #7433 (per-module `.olean` sizes) |
| `c_declarations`, `clang_ast`, `basic_blocks` | pending | no verified artifact yet; no rows |
| telemetry | open PR | #7428 `scripts/hdd-bench/sqlite-one-leaf/timings.jsonl` |

Each source is pinned by commit in `build.py`. The build fails if a recomputed total
disagrees with the total the measurement states (the checks are listed in the page).
The explorer carries names, paths, counts, offsets, sizes and provenance only: no file
contents, bytes, logs or host details.

## Build and smoke-test

```sh
mkdir -p /tmp/sqlite-src && curl -fL -o /tmp/sqlite-src/sqlite-src-3540100.zip \
  https://sqlite.org/2026/sqlite-src-3540100.zip
git fetch origin docs/hdd-sqlite-source-sizes codex/hdd-sqlite-function-eligibility \
  codex/hdd-sqlite-integration codex/hdd-sqlite-one-leaf-bench
python3 -I tools/sqlite-census-explorer/build.py \
  --sqlite-src-zip /tmp/sqlite-src/sqlite-src-3540100.zip --out build/sqlite-census-explorer
NODE_PATH=$(npm root -g) node tools/sqlite-census-explorer/smoke.mjs \
  build/sqlite-census-explorer/index.html
```

`smoke.mjs` needs `playwright` or `playwright-core`; set `CHROME` to use an installed
Chromium.

## Publishing

Publish the single `index.html` as a staff-only share, without the shared assets:

```sh
d=$(mktemp -d) && cp build/sqlite-census-explorer/index.html "$d/"
hiloop share "$d" --name sqlite-census-explorer --no-assets
```

Never pass `--public` or `--allow`.
