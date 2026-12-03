# SQLite census explorer

A single-file HTML explorer for the SQLite 3.54.1 census measurements: filterable,
sortable tables with drill-down histograms, provenance, units and scope for each dataset.

| File | Schema | Written by | Contents |
|---|---|---|---|
| `blocks.v1.json` | `silmaril.sqlite-census-explorer.elf-blocks.v1` | `blocks.py` | #7438's all-size ELF function rows and static blocks: names, offsets, widths, counts |
| `census.v2.json` | `silmaril.sqlite-census-explorer.v2` | `build.py` | identity, cross-checks, datasets |
| `telemetry.v1.json` | `silmaril.sqlite-census-explorer.lean-telemetry.v1` | `build.py` | optional Lean build/import/proof timings |
| `index.html` | — | `build.py` | `viewer.html` with census and telemetry embedded; no network requests |

All output is deterministic (sorted keys and rows, no timestamps). Telemetry is a separate
document so it can be refreshed (`build.py --telemetry new.json`) without changing the census.

## Datasets and sources

| Dataset | Status | Source |
|---|---|---|
| `source_files` | merged | #7433 (main `32f14702`); rows re-derived from the public `sqlite-src-3540100.zip` Fossil F records |
| `elf_functions` | open PR | #7438 `measure.py` at `e4a9c67c`, rerun by `blocks.py`: 1,896 rows of every size. Its < 4096 rows must equal #7434's `eligible-ranges.json` |
| `basic_blocks` | open PR | #7438, same run: 52,473 static heuristic blocks (offset, length, instruction count) |
| `preprocessing` | merged | `corpus/sqlite/semantic-inputs/3.54.1/default/x86_64/O2/build-queries/` on main |
| `lean_store` | open PR | #7424 tree (source sizes), #7433 on main (per-module `.olean` sizes) |
| `c_declarations`, `clang_ast` | pending | no durable verified artifact; no rows, no Clang data |
| telemetry | open PR | #7428 `scripts/hdd-bench/sqlite-one-leaf/timings.jsonl` |

Each source is pinned by commit. The build fails if a recomputed total differs from what
the measurement states; the page lists every check. In #7438's terms, 852,589 B is the
union of the 1,617 distinct ranges; the 1,896 rows declare 914,851 B.

The explorer carries names, paths, counts, offsets, sizes and provenance only. `blocks.py`
decodes the ELF in memory; no ELF bytes, instruction text, assembly, logs or host details
are written.

## Build and smoke-test

```sh
mkdir -p /tmp/sqlite-src && curl -fL -o /tmp/sqlite-src/sqlite-src-3540100.zip \
  https://sqlite.org/2026/sqlite-src-3540100.zip
git fetch origin codex/hdd-sqlite-function-eligibility codex/hdd-sqlite-block-stats \
  codex/hdd-sqlite-integration codex/hdd-sqlite-one-leaf-bench
bash tools/hdd-sqlite/build.sh /tmp/sqlite-hdd-elf          # Docker; needs a fresh directory
python3 -I tools/sqlite-census-explorer/blocks.py /tmp/sqlite-hdd-elf/libsqlite3.so \
  --out build/sqlite-census-explorer/blocks.v1.json          # needs GNU objdump 2.44
python3 -I tools/sqlite-census-explorer/build.py \
  --sqlite-src-zip /tmp/sqlite-src/sqlite-src-3540100.zip \
  --blocks build/sqlite-census-explorer/blocks.v1.json --out build/sqlite-census-explorer
NODE_PATH=$(npm root -g) node tools/sqlite-census-explorer/smoke.mjs \
  build/sqlite-census-explorer/index.html
```

`smoke.mjs` needs `playwright` or `playwright-core`; set `CHROME` to use an installed
Chromium.

## Publishing

Publish only the single `index.html`, as a staff-only share, without the shared assets:

```sh
d=$(mktemp -d) && cp build/sqlite-census-explorer/index.html "$d/"
hiloop share "$d" --name sqlite-census-explorer --no-assets
```

Never pass `--public` or `--allow`. Re-sharing under the same name keeps the share's
existing access, so check `hiloop shares` still lists it as `staff` afterwards.
