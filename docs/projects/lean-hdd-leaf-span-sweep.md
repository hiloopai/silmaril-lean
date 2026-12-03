# Lean HDD leaf-span sweep

This benchmark keeps logical leaf span, sector width, declaration work and
proof work as separate inputs. It creates every store in a new output
directory, records the absolute source digest and ranges from `Store.toml`,
and uses GNU `time` for each generator process. Generated stores and caches
stay outside the repository.

## Run

The generator needs the pinned Python dependency in
`tools/lean-hdd/requirements.txt`. Use a real producer for the SQLite subset.

```sh
python3 scripts/hdd-bench/leaf_span_sweep.py \
  --generator tools/lean-hdd/lean_hdd.py \
  --input corpus/elf/sqlite/x86_64/libsqlite3.so \
  --output /work/out/hdd-leaf-sweep \
  --sectors 512,1024,4096 \
  --spans 32768,65536,131072,262144 \
  --fanout 4 --jobs 1 --timeout 120 \
  --source-id sqlite-3.54.1-linux-amd64 \
  --provenance artifact=libsqlite3.so \
  --provenance candidate=tools/hdd-sqlite/pilot.elf.json
```

Use `--synthetic-bytes` with `--synthetic-density 1.0` for deterministic dense
inputs, or a value such as `0.10` for a deterministic sparse input. The driver
records both source density and stored density, so a sparse run can be compared
with a dense run at the same logical size without importing a generated fixture.
Keep stress sizes bounded and require several populated leaf modules at the
largest span.

The existing matched slice driver in [`scripts/hdd-bench/bench.py`](../../scripts/hdd-bench/bench.py)
measures fresh import, first proof, proof import and named reuse. Point its
configuration at the generated modules and run it in a clean output directory.
Set `LEAN_NUM_THREADS=1` for the serial comparison or record the available
core count and selected `-j` value for a multicore run. Its GNU `time` wrapper
reports peak RSS for each Lean process.

## Urgent 4 KiB result

The first bounded run used the real pinned 1,208,128-byte SQLite ELF from the
landed fixture, fanout four, and Lean 4.37.0-nightly-2026-11-05. It ran in the
pinned Ubuntu development image on a 20-vCPU sandbox with serial Lean jobs.
The source SHA-256 was
`1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660`.

| logical leaf | generator wall | generator peak RSS | generated files | clean root build wall | clean root build peak RSS |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 KiB | 0.11 s | 23,624 KiB | 103 | 68.81 s | 1,127,372 KiB |
| 2 MiB | 0.10 s | 25,876 KiB | 5 | 70.08 s | 1,814,860 KiB |

The clean builds produced 2,752,959 source bytes and 2,639,048 `.olean` bytes
for 32 KiB leaves, and 2,993,798 source bytes and 2,048,352 `.olean` bytes for
2 MiB leaves. A direct full-tree kernel proof exceeded the bounded practical
window in this first pass and is recorded as incomplete. No generated output
or cache from that run is committed.

The comparison is a measurement of this source, topology, toolchain and
concurrency configuration. The broad generation sweep is complete for the
real input. Sparse and dense synthetic runs and matched slice phases are still
needed before selecting a sector-specific default.

## Generation-only sweep snapshot

The bounded real-input sweep covered all three sector widths and spans from 32
KiB through 256 KiB with fanout four and serial jobs. Occupancy was identical
for a given sector width across spans. For 4 KiB sectors, the generated module
count fell from 51 at 32 KiB to 27, 14 and 8 at 64, 128 and 256 KiB. Lean
source bytes were 2,758,158, 2,783,522, 2,819,760 and 2,863,822. Generator
wall time ranged from 0.09 s to 0.16 s and peak RSS from 23,576 KiB to 23,688
KiB. The 512-byte and 1 KiB cases had the same module counts by span, with
larger source inventories caused by wider numeral rendering at smaller sector
widths. The complete JSONL and generated stores are in
`/work/out/hdd-leaf-span-sweep/raw-pinned.jsonl` and
`/work/out/hdd-leaf-span-sweep/real-pinned` for this run.

## Lean composition subset

The serialized result file is
[`lean-hdd-leaf-span-results.json`](lean-hdd-leaf-span-results.json). A shared
`Silmaril.Machine.HDD.Thms` build took 2.84 s at one job with peak RSS of
1,157,584 KiB. Four balanced Lean cells were then measured, covering dense and
10% sparse inputs at 4 KiB sectors and 32 or 256 KiB leaves. Generated compile
wall times were 69.19–72.50 s for clean builds and 69.14–73.74 s for cache-hit
rebuilds. Leaf, route and root import-only phases were below 0.33 s. Near, late
and cross-branch matched range proofs were below 0.38 s. One-leaf edits rebuilt
four modules at 32 KiB and three modules at 256 KiB, including the leaf's route
ancestors and the recorded metadata files.

Each dense and sparse 12-cell generation matrix is serialized in that artifact.
The Lean phase subset is explicitly bounded at four of 24 density variants.
The remaining Lean cells are unmeasured because generated compilation is the
dominant cost. No whole-file or 2 MiB `decide` phase was run.

The bounded synthetic density runs used a 2 MiB deterministic input with the
same four spans and sector widths. At 4 KiB sectors, dense source bytes were
4,790,981, 4,834,513, 4,898,635 and 4,976,101 for 32, 64, 128 and 256 KiB
leaves. The corresponding 10% sparse source bytes were 4,778,869, 4,822,401,
4,886,523 and 4,963,989. Stored bytes were 2,097,152 for dense and 209,717
for sparse. Largest source modules grew from about 74 KiB to 621 KiB as the
logical span grew, while generator RSS stayed between 23,560 and 23,652 KiB.
All 12 cases completed. Raw JSONL is in
`/work/out/hdd-density-dense.jsonl` and `/work/out/hdd-density-sparse.jsonl`.

## Storage and compile-unit budgets

`leaf_bytes` is the logical storage-unit span. It determines which sectors a
read traverses and how many populated leaf modules the tree contains. Each
generated `.lean` file is an independent Lean compile unit. The driver records
the number of source modules, total source bytes and largest source module for
each case. These fields allow a large logical storage unit to be paired with a
separate source or compile-unit budget when the Lean import and proof phases
are run. A smaller logical span does not imply a smaller declaration budget
when sector numerals dominate the source.
