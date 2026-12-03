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

Use `--synthetic-bytes` for deterministic dense inputs that exercise larger
stress spans without adding a fixture. Keep stress sizes bounded and inspect
the recorded `stored_bytes` and `logical_bytes` density before comparing runs.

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
`fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8`.

| logical leaf | generator wall | generator peak RSS | generated files | clean root build wall | clean root build peak RSS |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 32 KiB | 0.12 s | 23,616 KiB | 103 | 68.81 s | 1,127,372 KiB |
| 2 MiB | 0.10 s | 25,772 KiB | 5 | 70.08 s | 1,814,860 KiB |

The clean builds produced 2,752,959 source bytes and 2,639,048 `.olean` bytes
for 32 KiB leaves, and 2,993,798 source bytes and 2,048,352 `.olean` bytes for
2 MiB leaves. A direct full-tree kernel proof exceeded the bounded practical
window in this first pass and is recorded as incomplete. No generated output
or cache from that run is committed.

The comparison is a measurement of this source, topology, toolchain and
concurrency configuration. A practical sector-specific choice requires the
remaining 512/1024/4096 KiB sweep, sparse and dense inputs, and the matched
slice phases before selecting a default.
