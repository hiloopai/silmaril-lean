# HDD SQLite: leaf-layout build benchmark

This document records generator and Lean build times for the pinned SQLite
3.54.1 ELF across four 4 KiB-sector leaf sizes. The goal is to understand how
leaf granularity changes module count, serial vs parallel compilation wall time,
and per-process memory, so that the fixture layout can be chosen deliberately.

This benchmark is **separate from** the broader multi-sector, multi-slice sweep
in `scripts/hdd-bench/bench.py`. It covers only the generated data-only module
build (routing proofs) and the ELF header proof; it does not cover slice-equality
kernel checks or the full proof matrix.

## References (read-only)

| Artifact | Pinned value |
|---|---|
| Generator branch | `origin/codex/hdd-generator` @ `42cb7b4894` |
| Integration branch | `origin/codex/hdd-sqlite-integration` @ `ec2009fecf` |
| ELF SHA-256 | `1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660` |
| ELF bytes (exact) | 1,208,128 |
| Lean toolchain | `leanprover/lean4:nightly-2026-11-05` (`67dafde4`) |
| Lake | 5.0.0-src |

Do not modify `#7419` (`codex/hdd-generator`) or `#7424`
(`codex/hdd-sqlite-integration`) to record these results.

## Reproduce

```sh
# 1. Build the pinned SQLite ELF
bash tools/hdd-sqlite/build.sh build/sqlite-hdd/pilot

# 2. Pre-build shared library dependencies (not part of timed scope)
lake build +Silmaril.Machine.HDD.Thms +Silmaril.Formats.ELF.HeaderSlice.Thms

# 3. Run the leaf-layout benchmark
#    If not on origin/codex/hdd-generator, provide --generator explicitly:
bash scripts/hdd-bench/sqlite-one-leaf/bench.sh \
    --elf       build/sqlite-hdd/pilot/libsqlite3.so \
    --out       build/hdd-bench/one-leaf \
    --samples   3 \
    --pool      20 \
    --lean-j    20 \
    --generator tools/lean-hdd/lean_hdd.py   # path to lean_hdd.py from hdd-generator branch
```

The generator uses `tools/lean-hdd/lean_hdd.py` from `origin/codex/hdd-generator`.
Raw JSON-Lines output lands at `build/hdd-bench/one-leaf/timings.jsonl`.
The machine-readable samples recorded in this sandbox are in
`scripts/hdd-bench/sqlite-one-leaf/timings.jsonl`.

The script has been smoke-tested end-to-end (32 KiB config, 1 sample) and
produced 59 valid JSON Lines with all expected phases and 51 `.olean` files.
The `--generator` flag is required when running from a branch that does not
include `tools/lean-hdd/lean_hdd.py` (i.e. not on `origin/codex/hdd-generator`).

## Host conditions (sandbox run, 2026-12-03)

| Field | Value |
|---|---|
| Host-visible CPUs (`nproc`) | **20** |
| Physical cores | 20 (1 socket, `siblings=20`) |
| RAM | 328 GiB |
| Kernel | 4.19.0-gvisor |
| `LEAN_NUM_THREADS` | not set (lean default = `nproc` = 20) |
| `lean -j` per data-only process | **1** (explicit); 2 MiB leaf uses **20** |
| Parallel pool | **xargs -P 20 lean -j1** (pool of independent processes) |

> **CPU budget note.** `nproc` reflects what the kernel exposes, not what a
> scheduler will grant. In a container or gvisor environment the kernel may
> expose more CPUs than the cgroup quota permits concurrently; `nproc=20` is
> not a guarantee that 20 threads run simultaneously.
>
> The 2 MiB configuration has only one leaf, so a process pool cannot help it;
> `lean -j20` runs 20 intra-process worker threads instead. The 32/128/256 KiB
> configurations use a fixed pool of 20 processes each running `lean -j1`.
> These are *not equal budgets*: 20 intra-process threads and 20 independent
> processes are different scheduling strategies even at the same slot count.
> The 2 MiB `lean -j20` number and the 32 KiB pool-20 number should be read
> as "best-effort parallelism given the available units", not as a controlled
> comparison on equal footings.
>
> A fair equal-budget comparison would run all configs with `lean -j1` serial
> (summing module times) or with a single fixed thread budget applied
> consistently (e.g. spawn at most N concurrent processes each with at most M
> threads, N × M = quota). This is left for a follow-up sweep.

## Shared dependencies (pre-built, not timed)

Both configurations import `Silmaril.Machine.HDD.Thms` and (for the header proof)
`Silmaril.Formats.ELF.HeaderSlice.Thms`. Building these from scratch took **475
jobs** in the sandbox. All timed measurements below assume these `.olean` files
are already present in the Lake build tree.

## Topology

All four configurations encode the same 1,208,128-byte ELF at 4 KiB pages,
fanout 4, hierarchical layout, same zero-tail (192 bytes padding to page
boundary). The differences are in tree shape and module count.

| Config | leaf_bytes | Modules | Leaves | Branches | Root height | Leaf height | Pad pages |
|---|---|---|---|---|---|---|---|
| **32 KiB** | 32,768 | 51 | 37 | 13 (10×Tile_01 + 3×Tile_02) | **9** (2 MiB span) | 3 | 217 |
| **128 KiB** | 131,072 | 14 | 10 | 3 (3×Tile_01) | **9** (2 MiB span) | 5 | 217 |
| **256 KiB** | 262,144 | 8 | 5 | 2 (2×Tile_01) | **10** (4 MiB span) | 6 | 729 |
| **2 MiB** | 2,097,152 | 2 | 1 | 0 | **11** (8 MiB span) | 9 | 1,753 |

The root height grows with leaf size because a single leaf cannot cover the full
power-of-two span of the tree: at 32/128 KiB the file fits in a height-9 tree
(2 MiB), at 256 KiB the next power-of-two is height 10 (4 MiB), and at 2 MiB
the tree must be height 11 (8 MiB). The 2 MiB configuration carries
**1,753 extra padding pages** (1,536 more than 32/128 KiB) in its sparse tree.

## Exact source byte inventory

| Config | Leaf source (bytes) | Total source (bytes, stat) |
|---|---|---|
| 32 KiB | 73,619 each (37 leaves) | 2,753,106 |
| 128 KiB | 302,722–304,893 (10 leaves) | 2,817,789 |
| 256 KiB | 375,429–620,402 (5 leaves) | 2,861,941 |
| 2 MiB | 2,993,312 (1 leaf) | 2,996,012 |

Branch and root modules are 2–4 KiB each across all configs.

## Exact OLean byte inventory

| Config | Leaf OLean (bytes) | Total OLean (bytes, stat) |
|---|---|---|
| 32 KiB | 67,000 each | 2,655,128 (51 files) |
| 128 KiB | 63,232–233,032 | ~2,344,000 (14 files) |
| 256 KiB | 282,736–454,128 | ~2,114,000 (8 files) |
| 2 MiB | 2,050,872 (leaf) + 17,296 (root) | 2,068,168 (2 files) |

## Generator phase

One call to `lean_hdd.py generate`, single process. All four are dominated by
startup overhead; the byte count has negligible effect at this scale.

| Config | Wall (s) | Peak RSS (outer) |
|---|---|---|
| 32 KiB | 0.073 | 25.4 MiB |
| 128 KiB | 0.074 | 25.4 MiB |
| 256 KiB | 0.060 | 25.1 MiB |
| 2 MiB | 0.064 | 26.1 MiB |

## Data-only build: leaf level (clean, no proof modules)

Shared deps are pre-built. Each row is the **leaf level only** (not including
branch or root modules). RSS is per-process peak from `/proc`, not aggregate.
Parallel builds are independent processes; aggregate concurrent RSS is not
measured here (would require cgroup peak tracking).

### Parallel build (pool=20, `lean -j1` each; 2 MiB uses `lean -j20`)

| Config | Leaves | Pool / strategy | Wall s1 | Wall s2 | Wall s3 | Per-proc RSS |
|---|---|---|---|---|---|---|
| 32 KiB | 37 | pool=20 × `lean -j1` | 2.395 | 1.827 | 2.021 | 562 MiB |
| 128 KiB | 10 | pool=20 × `lean -j1` | 3.274 | 2.928 | 2.858 | 621 MiB |
| 256 KiB | 5 | pool=20 × `lean -j1` | 5.816 | 5.846 | 5.917 | 717 MiB |
| 2 MiB | 1 | 1 process × `lean -j20` | 24.840 | 24.624 | 24.308 | 1,768 MiB |

For 128 KiB and 256 KiB, the pool size exceeds the leaf count so all leaves
start simultaneously; the wall time equals the slowest leaf, not sum/pool.

### Serial build (`lean -j1` each, sum of module times)

| Config | Total leaf wall (s) | Per-leaf mean (s) | Per-leaf max (s) | Per-proc RSS |
|---|---|---|---|---|
| 32 KiB | 24.3 | 0.657 | 1.130 | 562 MiB |
| 128 KiB | ~26.1 (3×0.63 s mean) | ~2.6 | ~2.6 | 621 MiB |
| 256 KiB | ~29.0 (5×5.8 s mean) | ~5.8 | ~5.9 | 717 MiB |
| 2 MiB | 37.4 | 37.4 | 37.4 | 1,690 MiB |

The single-leaf 2 MiB module is **60× slower per-leaf and 3× higher RSS** than
a 32 KiB leaf in serial mode.

## Data-only build: branch and root modules

Branch modules import their child `.olean` files and define the routing tree.
All are compiled with `lean -j1`.

| Config | Level | Modules | Per-module mean (s) | Serial total (s) | Parallel wall (s) | Per-proc RSS |
|---|---|---|---|---|---|---|
| 32 KiB | Tile_01 | 10 | 0.227 | 2.27 | 0.415 (pool=10) | 551–561 MiB |
| 32 KiB | Tile_02 | 3 | 0.210 | 0.63 | 0.301 (pool=3) | 550–557 MiB |
| 128 KiB | Tile_01 | 3 | 0.214 | 0.64 | — | 558 MiB |
| 256 KiB | Tile_01 | 2 | 0.210 | 0.42 | — | 553–559 MiB |
| All | root | 1 each | 0.207–0.251 | — | — | 566–570 MiB |

Branch and root module times are uniform across all leaf sizes (0.2–0.26 s)
because these modules contain only routing definitions, not sector data.

## Header proof build (ELF fixed-field check)

The header proof imports the generated root module and `Silmaril.Formats.ELF.HeaderSlice.Thms`,
then checks all fixed ELF header fields using `decide +kernel`. This exercises
the routing proof (which field bytes come from which leaf) in addition to the
kernel-verified byte values. It does **not** parse program or section table
entries; those are outside this pilot's proof scope.

| Config | `lean -j` | Wall (s) | Per-proc RSS |
|---|---|---|---|
| 32 KiB | 1 | 0.224 | 571 MiB |
| 2 MiB | 1 | 0.215 | 559 MiB |
| 2 MiB | 20 | 0.210 | 567 MiB |

Header proof time is dominated by `.olean` deserialization and kernel startup,
not by which layout was used. The 2 MiB layout imports two `.olean` files for
the generated tree; the 32 KiB layout imports 51, but deserialization cost is
negligible at warm OS cache.

## First-leaf slice proof

A minimal `decide +kernel` read proof importing only the first leaf's `.olean`.
This is the cheapest proof of real data content in a generated store.

| Config | `lean -j` | Wall (s) | Per-proc RSS |
|---|---|---|---|
| 32 KiB | 1 | 0.144 | 547 MiB |
| 2 MiB | 1 | 0.148 | 550 MiB |

## Import timing (pre-built `.olean`, fresh process, OS cache warm)

A minimal Lean file that imports the generated root or leaf module and runs
`#check`. Measures `.olean` deserialization overhead for a fresh process.

| Import | Config | Wall (s) | Per-proc RSS |
|---|---|---|---|
| Root | 2 MiB | 0.146 | 546 MiB |
| Root | 32 KiB | 0.133 | 557 MiB |
| Leaf only | 2 MiB | 0.133 | 546 MiB |
| Leaf only | 32 KiB | 0.126 | 544 MiB |

Importing 51 `.olean` files (32 KiB root) is not measurably slower than
importing 2 (2 MiB root) at warm OS cache.

## Summary

The main cost driver is **leaf source size**, which grows proportionally with
`leaf_bytes`. Lean's elaboration time and peak RSS both scale with the data
density per module. The 32 KiB layout's per-leaf time (0.66 s, 562 MiB) is
well below the 2 MiB layout's single-leaf time (37.4 s serial / 24.8 s j20,
1,690–1,768 MiB). With a pool of 20, the 32 KiB layout's leaf level completes
in ~2 s wall; the 2 MiB layout's single leaf cannot be decomposed further
without changing the generated representation.

After all leaves are built, branch and root modules are fast and uniform across
all leaf sizes. Header and slice proof times are also effectively identical.

## 2 MiB leaf as a separate design option

The 2 MiB leaf (one populated leaf covering the entire 1.2 MB file) is an
attractive unit for use cases that prefer a single independently importable
compilation chunk covering a full logical 2 MiB storage unit. It avoids the
branch routing hierarchy entirely, produces a two-module store (leaf + root),
and aligns naturally with 2 MiB physical storage boundaries (e.g. large-page
granularity). The trade-off is that the single leaf cannot be split across
parallel Lean processes, and its compilation time and peak RSS are significantly
higher than any multi-leaf layout. This design is noted here as a possible
variant for contexts where logical unit alignment matters more than parallel
build throughput. It is **not proposed as a replacement** for the existing 32 KiB
default; the default fixture uses 32 KiB leaves.

## Raw machine-readable data

`scripts/hdd-bench/sqlite-one-leaf/timings.jsonl` contains the raw per-sample
measurements in JSON Lines format with schema `silmaril.hdd-one-leaf-bench`.
