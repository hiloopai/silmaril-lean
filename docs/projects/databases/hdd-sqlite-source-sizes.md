# SQLite 3.54.1 and Lean HDD store source size inventory

Read-only size measurements for two related questions:

1. **SQLite 3.54.1 full source tree** — file-size distribution of the official
   upstream source, census of Fossil-tracked `F`-record files, with the vendored
   amalgamation identified separately.
2. **Lean HDD store sizes** — per-leaf Lean source and `.olean` byte counts for
   the pinned 4 KiB-sector SQLite ELF at the 32 KiB (37-leaf) and 2 MiB (1-leaf)
   baselines. Source sizes from the committed Git tree at
   `origin/codex/hdd-sqlite-integration`; `.olean` sizes reproduced in this
   sandbox using bench.sh at `740e01bb` with the pinned generator and narrow
   pre-built shared deps (HDD.Thms + ELF.HeaderSlice.Thms).

This document records existing measurements; it makes no changes to source, build
configuration, or the baseline. All sizes are raw `stat` bytes unless noted.

---

## Part 1 — SQLite 3.54.1 source tree

### Identity and verification

SQLite uses **Fossil** as its upstream VCS. Fossil archives record a
`manifest.uuid` file containing the check-in hash, which also appears verbatim
in `SQLITE_SOURCE_ID`. The archive also includes an `F`-record manifest listing
every tracked file with its content hash; this is the authoritative file list.

The Fossil check-in hash is the release identifier used here. The
`manifest` itself uses SHA3-256 (64 hex chars) for newer files and SHA1 (40 hex
chars) for older ones; all 2,287 `F`-record files pass checksum verification
against the extracted archive.

| Field | Value |
|---|---|
| Version | 3.54.1 |
| `SQLITE_SOURCE_ID` | `2026-10-16 14:45:20 555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` |
| Fossil check-in hash (`manifest.uuid`) | `555e07ef33f69a0957d24d8e555b702464a131d6f1607f4c3c1e4551e8e6ca76` |

The two entries above are identical, confirming the archive is the genuine 3.54.1
Fossil check-in snapshot.

### What this repository vendors

The corpus pins only the **amalgamation** — a generated single-file merge that
does **not** appear in the full source tree:

| File | Bytes | SHA-256 |
|---|---:|---|
| `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c` | 9,582,521 | `0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52` |
| `corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.h` | 695,729 | `d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c` |
| `corpus/sqlite/upstream/sqlite-amalgamation-3540100/shell.c` | 1,270,623 | `00c5cba13701f8c02771f147190aca4faacdf6f6b0def48246fc6c2af656e9ee` |
| **Archive** `sqlite-amalgamation-3540100.zip` | — | SHA-256 `0a9c8e34352dad46006aa82836d5383bff9dc6bc9ce5a60553c05aa30e6ad1f9` |
| Archive SHA3-256 (published on `sqlite.org/download.html`) | — | `92281c86e2957f9b9305890f9ac04204caa7b677cc868dc326d942689df28e30` |

Pins are in [corpus/sqlite/releases.toml](../../../corpus/sqlite/releases.toml).

### Full source archive

The full source tree, including all tests and extensions, is distributed as a
separate archive that is **not** vendored here:

| Field | Value |
|---|---|
| Archive | `sqlite-src-3540100.zip` |
| URL | `https://sqlite.org/2026/sqlite-src-3540100.zip` |
| Compressed size | 14,899,528 bytes |
| SHA-256 (measured) | `387e7f6cad4797b17848c07d453dc6606917bb356a6cfe5a3abafd38c240c71b` |
| SHA3-256 (measured) | `877c6f4996ce7adb368686bce21638de9e3d91534832ad3d9d119037d1bc22ad` |

> **Note:** `sqlite.org/download.html` publishes SHA3-256 for the amalgamation
> and autoconf bundles but **not** for `sqlite-src-3540100.zip`. The measured
> hashes above are the first published record for this archive; identity is
> independently verified via `manifest.uuid` = `555e07ef…` matching the
> vendored `SQLITE_SOURCE_ID`.

### Manifest `F`-record census (tracked files only)

The `manifest` file inside the archive lists every Fossil-tracked file via
`F` records. Three files in the archive are **not** `F`-listed (they are added
by the Fossil export process itself):

| File | Bytes | Note |
|---|---:|---|
| `manifest` | 192,242 | Fossil artifact manifest (the file list itself) |
| `manifest.tags` | 66 | Fossil tag metadata |
| `manifest.uuid` | 65 | Fossil check-in hash (= `SQLITE_SOURCE_ID`) |

| Metric | Value |
|---|---|
| `F`-record files total | 2,287 |
| Regular (no permission bit) | 2,263 |
| Executable (`x` permission) | 24 |
| Symlink (`l` permission) | 0 |
| Total bytes (`F`-listed) | 112,957,738 |
| Hash algorithm | SHA3-256 (64 hex, 1,831 files) or SHA1 (40 hex, 456 files) |
| Checksum verification | **All 2,287 files pass** |

The archive has 2,290 regular files total: 2,287 `F`-listed + 3 Fossil metadata
files above. No symlinks in the archive; no submodules (Fossil, not Git).

#### Size-bucket distribution — `F`-listed files (2,287; 112,957,738 bytes)

This is the authoritative count for the tracked source tree.

| Bucket | Count | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 37 | 1.6% | 11,019 | 0.01% |
| `512 B – < 4096 B` | 1,022 | 44.7% | 2,253,189 | 1.99% |
| `4 KiB – < 32 KiB` | 1,018 | 44.5% | 11,340,903 | 10.04% |
| `32 KiB – < 128 KiB` | 151 | 6.6% | 9,135,653 | 8.09% |
| `128 KiB – < 1 MiB` | 46 | 2.0% | 14,080,672 | 12.47% |
| `>= 1 MiB` | 13 | 0.6% | 76,136,302 | 67.40% |
| **Total** | **2,287** | | **112,957,738** | |

**Cumulative strict thresholds (tracked files):**

| Threshold | Files | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 37 | 1.6% | 11,019 | 0.01% |
| `< 4096 B` | 1,059 | 46.3% | 2,264,208 | 2.00% |
| `>= 4096 B` | 1,228 | 53.7% | 110,693,530 | 98.0% |

Summary: **46.3% of tracked files are smaller than 4 KiB** but account for
only 2.0% of tracked bytes. The `< 512 B` class has 37 files totalling 11,019
bytes (0.01%).

The two files dropped from the `< 512 B` class relative to the full archive are
`manifest.uuid` (65 B) and `manifest.tags` (66 B), which are Fossil export
metadata and not `F`-listed.

#### Size-bucket distribution — `F`-listed, excluding test fuzz `.db` files (2,277 files)

The 10 `.db` binary files in `test/` (`test/fuzzdata{1–8}.db`,
`test/dbfuzz2-seed1.db`, `test/sessionfuzz-data1.db`) are `F`-listed with
Fossil and are part of the tracked repository. They account for 65,627,648 bytes
(58.1% of `F`-listed bytes) but are irrelevant to compile-time analysis. Removing
them gives a cleaner picture of the textual source:

| Bucket | Count | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 37 | 1.6% | 11,019 | 0.02% |
| `512 B – < 4096 B` | 1,021 | 44.8% | 2,249,605 | 4.75% |
| `4 KiB – < 32 KiB` | 1,018 | 44.7% | 11,340,903 | 23.96% |
| `32 KiB – < 128 KiB` | 151 | 6.6% | 9,135,653 | 19.30% |
| `128 KiB – < 1 MiB` | 45 | 2.0% | 13,822,624 | 29.20% |
| `>= 1 MiB` | 5 | 0.2% | 10,770,286 | 22.76% |
| **Total** | **2,277** | | **47,330,090** | |

**Cumulative (excl. fuzz DB):**

| Threshold | Files | % files | Bytes | % bytes |
|---|---:|---:|---:|---:|
| `< 512 B` | 37 | 1.6% | 11,019 | 0.02% |
| `< 4096 B` | 1,058 | 46.5% | 2,260,624 | 4.78% |
| `>= 4096 B` | 1,219 | 53.5% | 45,069,466 | 95.2% |

The 5 largest files in the excl.-fuzz view:
`test/window3.test` (5.2 MB), `test/randexpr1.test` (1.8 MB),
`ext/fts3/unicode/UnicodeData.txt` (1.4 MB), `test/joinD.test` (1.2 MB),
`ext/fts5/test/fts5corrupt3.test` (1.2 MB).

### Vendored representation vs full source

| Dimension | Amalgamation (vendored) | Full source (not vendored) |
|---|---|---|
| Files in repo | 3 (`.c`, `.c`, `.h`) | 2,287 tracked + 3 Fossil metadata |
| Origin | Generated from `src/` | Fossil check-in snapshot, the "urtext" |
| Compile input | Yes (single TU) | No (not built directly) |
| Hash pinned here | Yes (`releases.toml`) | No (measured above) |
| `sqlite.org` hash | SHA3-256 on download page | Not published on download page |
| VCS | — | Fossil (no Git tag, no submodule path) |

### Source tree directory and file-type census

All counts are from `F`-listed files only (2,287 total). Top-level directories
are mutually exclusive; every `F`-listed file belongs to exactly one row.

| Directory | Files | Bytes | % files | % bytes |
|---|---:|---:|---:|---:|
| `test/` | 1,303 | 87,948,787 | 57.0% | 77.9% |
| `ext/` | 654 | 13,187,650 | 28.6% | 11.7% |
| `src/` | 154 | 8,641,510 | 6.7% | 7.7% |
| `autosetup/` | 22 | 1,140,484 | 1.0% | 1.0% |
| `tool/` | 95 | 1,028,041 | 4.2% | 0.9% |
| `art/` | 6 | 471,575 | 0.3% | 0.4% |
| `.` (root-level) | 15 | 234,902 | 0.7% | 0.2% |
| `doc/` | 13 | 140,069 | 0.6% | 0.1% |
| `autoconf/` | 15 | 87,262 | 0.7% | 0.1% |
| `mptest/` | 6 | 58,620 | 0.3% | 0.1% |
| `contrib/` | 1 | 18,818 | <0.1% | <0.1% |
| `.fossil-settings/` | 3 | 20 | 0.1% | <0.1% |
| **Total** | **2,287** | **112,957,738** | | |

**Binary DB contribution:** 10 `.db` files, all in `test/`
(`test/fuzzdata{1–8}.db`, `test/dbfuzz2-seed1.db`, `test/sessionfuzz-data1.db`),
account for 65,627,648 bytes — **58.1% of all `F`-listed bytes**. These are
AFL/libFuzzer corpus databases. Excluding them reduces the tracked byte total to
47,330,090 B (see the excl.-fuzz bucket table
above).

### C and header source counts by directory

The 2,287 `F`-listed files include 317 `.c` files and 42 `.h` files.

| Directory | `.c` files | `.h` files | Note |
|---|---:|---:|---|
| `src/` (all) | 125 | 24 | Includes 44 `test*.c` helpers and `tclsqlite.c` |
| `src/` (non-`test*` names) | 81 | 24 | Excludes the 44 `test*.c` helpers |
| `src/` (non-`test*`, non-`tclsqlite`) | 80 | 24 | Also excludes the Tcl binding |
| `ext/` (all, 14 subdirs) | 120 | 18 | `ext/misc/` alone holds 60 of the 120 |
| `tool/` | 36 | 0 | Standalone developer utilities |
| `autosetup/` | 1 | 0 | `jimsh0.c` (Jim Tcl bootstrap) |
| `mptest/` | 1 | 0 | Multi-process test driver |
| **Total** | **317** | **42** | |

`ext/` subdirectory `.c` breakdown:

| Subdirectory | `.c` files | Bytes |
|---|---:|---:|
| `ext/misc/` | 60 | 1,107,666 |
| `ext/fts3/` | 16 | 685,574 |
| `ext/fts5/` | 15 | 838,585 |
| `ext/wasm/` | 5 | 729,289 |
| `ext/session/` | 5 | 368,749 |
| `ext/expert/` | 3 | 73,613 |
| `ext/rbu/` | 3 | 194,131 |
| `ext/recover/` | 3 | 128,476 |
| `ext/rtree/` | 3 | 206,667 |
| `ext/vec1/` | 2 | 400,791 |
| `ext/intck/` | 2 | 34,953 |
| `ext/jni/` | 1 | 210,050 |
| `ext/icu/` | 1 | 18,847 |
| `ext/qrf/` | 1 | 99,502 |
| **Total** | **120** | **5,096,893** |

#### Claims of 111 C files or 133 "main files"

The following filters were checked against the `F`-listed 3.54.1 tree; none
yields 111 `.c` files or 133 "main files":

| Combination | Count |
|---|---:|
| `src/` non-`test*` `.c` | 81 |
| `src/` non-`test*` `.c` + `src/` `.h` | 105 |
| `src/` non-`test*` `.c` + all `.h` | 123 |
| `src/` all `.c` | 125 |
| `ext/` all `.c` | 120 |
| `src/` all `.c` + `src/` `.h` | 149 |
| `src/` all `.c` + all `.h` | 167 |
| `src/` + `ext/` all `.c` | 245 |
| All `.c` + all `.h` | 359 |

None of the tested filters yields 111 or 133; the original scope of any such
claim is unknown.

#### Generated amalgamation vs full source

The vendored amalgamation is a **generated product** that does not appear in
the `F`-record manifest:

- `sqlite3.c` (9.6 MB) concatenates most `src/` and selected `ext/` `.c`
  files into a single translation unit. It has no corresponding `F`-listed
  file.
- `shell.c` (1.3 MB) is a generated CLI driver. There is no `F`-listed
  `tool/shell.c` or top-level `shell.c` in the full source tree.
- None of the 3 vendored amalgamation files appear anywhere in the `manifest`
  `F`-records.

Counting files in or measuring the size of the amalgamation is a separate
exercise. This document counts only the `F`-listed Fossil source tree.

---

## Part 2 — Lean HDD store: per-leaf source sizes

### Authoritative source: committed Git tree

The 4 KiB-sector 32 KiB-leaf generated Lean store is committed on
`origin/codex/hdd-sqlite-integration` (PR #7424). Per-leaf source byte counts
are read directly from the Git tree at commit `8dcc5007f085da832f91dd5289e45cf3fb6a4123`
using `git ls-tree -r --long`. These are exact `stat` sizes and require no build.

### Pinned inputs

| Input | Value |
|---|---|
| ELF artifact | SQLite 3.54.1 `libsqlite3.so`, 1,208,128 bytes |
| ELF SHA-256 | `1efaf671514d15be08b5670868438c3f5b22c9a140d3cac9b39c6d9cf439d660` |
| Integration branch | `origin/codex/hdd-sqlite-integration` @ `8dcc5007f085da832f91dd5289e45cf3fb6a4123` |
| Generator | `origin/codex/hdd-generator` @ `42cb7b489459d17adf0f68f653e5465a50a4ec84` |
| Lean toolchain | `leanprover/lean4:nightly-2026-11-05` (`67dafde4`) |
| Sector size | 4 KiB |
| Fanout | 4 |
| Layout | Hierarchical |
| Shared pre-built | `+Silmaril.Machine.HDD.Thms` and `+Silmaril.Formats.ELF.HeaderSlice.Thms` only |

Machine-readable timing data: [`scripts/hdd-bench/sqlite-one-leaf/timings.jsonl`](../../../scripts/hdd-bench/sqlite-one-leaf/timings.jsonl) on branch `origin/codex/hdd-sqlite-one-leaf-bench` (PR #7428).

### Tree topology — 32 KiB and 2 MiB baselines

Both baselines encode the same 1,208,128-byte ELF at 4 KiB pages, fanout 4,
hierarchical layout. All results for 32 KiB come from the committed tree; 2 MiB
results come from `timings.jsonl` `generator` records.

| Config | leaf_bytes | Modules | Leaves | Branches | Root height | Nonzero pages | Pad pages |
|---|---|---:|---:|---:|---:|---:|---:|
| **32 KiB** | 32,768 | 51 | 37 | 13 | 9 | 295 | 217 |
| **2 MiB** | 2,097,152 | 2 | 1 | 0 | 11 | 295 | 1,753 |

For completeness, `timings.jsonl` also covers 128 KiB (10 leaves, 14 modules)
and 256 KiB (5 leaves, 8 modules); those have only range data, noted below.

### 32 KiB baseline — exact per-leaf source sizes (from Git tree `8dcc5007`)

The leaves are **not uniform**. The table below summarises all 37 leaf
`.lean` files at `examples/lean-hdd-sqlite/stores/4096/`.

| Statistic | Leaf `.lean` bytes |
|---|---:|
| Min | **64,873** |
| p25 | 73,619 |
| p50 | **73,670** |
| p75 | 73,679 |
| Max | **73,680** |
| Mean | 73,259 |
| **Sum (37 leaves)** | **2,710,577** |

Full sorted list (37 values):

```
64,873  70,461  71,575  72,712  73,582  73,619  73,637  73,654  73,657
73,657  73,660  73,660  73,660  73,663  73,665  73,667  73,668  73,669
73,670  73,671  73,672  73,672  73,672  73,673  73,673  73,674  73,676
73,676  73,676  73,677  73,678  73,679  73,679  73,680  73,680  73,680
73,680
```

Three leaves are notably smaller than the main cluster: 64,873 B, 70,461 B,
and 71,575 B. These correspond to leaves near the end of the file or leaves
with fewer nonzero pages (sparse sectors that generate no `Nat` declarations).

Branch and root sizes (also from `git ls-tree`):

| Module kind | Count | Sum bytes | Min | Max |
|---|---:|---:|---:|---:|
| Branch (Tile modules) | 13 | 38,786 | 2,025 | 3,216 |
| Root (`SqliteS4096.lean`) | 1 | 3,743 | — | — |
| **All non-leaf** | **14** | **42,529** | | |

**Grand total (51 `.lean` files):** 2,710,577 + 42,529 = **2,753,106 bytes**
(consistent with the `timings.jsonl` `generator` record for the 32 KiB config).

### 2 MiB leaf (single leaf, from `timings.jsonl` generator record)

| Module | Source (B) |
|---|---:|
| Leaf (1 module) | 2,993,312 |
| Root (1 module) | 2,700 |
| **Total (2 modules)** | **2,996,012** |

### 128 KiB and 256 KiB (partial data from `timings.jsonl`)

| Config | Leaves | Leaf source min (B) | Leaf source max (B) | Total source (B) |
|---|---:|---:|---:|---:|
| 128 KiB | 10 | 302,722 | 304,893 | 2,817,789 |
| 256 KiB | 5 | 375,429 | 620,402 | 2,861,941 |

Exact per-leaf sizes and p50 for these configs are not in `timings.jsonl`; the
min/max are from the benchmark narrative on `origin/codex/hdd-sqlite-one-leaf-bench`.

### `.olean` individual sizes — 32 KiB baseline (reproduced, 2026-12-03)

Exact `.olean` sizes reproduced in this sandbox using bench.sh at `740e01bb1d`
with `--leaf-bytes 32768 --samples 1`. The module name used by bench.sh is
`S4096L32768` (derived from the config key); the integration-branch name is
`SqliteS4096`. The sizes below are from the benchmark module set only.

#### Reproduction inputs

| Input | Value |
|---|---|
| bench.sh | `scripts/hdd-bench/sqlite-one-leaf/bench.sh` at `740e01bb1d` |
| ELF | SHA-256 `1efaf671...` = 1,208,128 B (verified before build) |
| Generator | `tools/lean-hdd/lean_hdd.py` from `origin/codex/hdd-generator` @ `42cb7b48` |
| Lean toolchain | `leanprover/lean4:nightly-2026-11-05` commit `67dafde4` (repo pin) |
| Pre-built deps | `+Silmaril.Machine.HDD.Thms` + `+Silmaril.Formats.ELF.HeaderSlice.Thms` |
| Source total | 2,753,106 B (matches `generator` record — same ELF and generator) |
| Smoke check | 59 JSON lines valid; 51 oleans produced; all phases pass |

#### 32 KiB `.olean` statistics

| Statistic | Value |
|---|---:|
| Leaves | 37 |
| Leaf min | **61,056 B** |
| Leaf p50 | **67,000 B** |
| Leaf max | **67,000 B** |
| Leaf sum | **2,469,968 B** |
| Branches (13) sum | **166,504 B** |
| Root (1) | **18,656 B** |
| **Grand total (51 modules)** | **2,655,128 B** |

The grand total **exactly matches** `olean_bytes_total = 2,655,128` in the
historical `timings.jsonl` from `origin/codex/hdd-sqlite-one-leaf-bench`,
confirming the reproduction is consistent with #7428.

#### Full per-leaf `.olean` inventory (37 leaves)

| Leaf | `.olean` bytes | 4 KiB sectors | Sector bytes |
|---|---:|---:|---:|
| `Leaf_00000000` | 67,000 | 17 | 69,632 |
| `Leaf_00000001` | 65,984 | 17 | 69,632 |
| `Leaf_00000002` | 67,000 | 17 | 69,632 |
| `Leaf_00000003` | 67,000 | 17 | 69,632 |
| `Leaf_00000004` | 67,000 | 17 | 69,632 |
| `Leaf_00000005` | 67,000 | 17 | 69,632 |
| `Leaf_00000006` | 67,000 | 17 | 69,632 |
| `Leaf_00000007` | 67,000 | 17 | 69,632 |
| `Leaf_00000008` | 67,000 | 17 | 69,632 |
| `Leaf_00000009` | 67,000 | 17 | 69,632 |
| `Leaf_00000010` | 67,000 | 17 | 69,632 |
| `Leaf_00000011` | 67,000 | 17 | 69,632 |
| `Leaf_00000012` | 67,000 | 17 | 69,632 |
| `Leaf_00000013` | 67,000 | 17 | 69,632 |
| `Leaf_00000014` | 67,000 | 17 | 69,632 |
| `Leaf_00000015` | 67,000 | 17 | 69,632 |
| `Leaf_00000016` | 67,000 | 17 | 69,632 |
| `Leaf_00000017` | 67,000 | 17 | 69,632 |
| `Leaf_00000018` | 67,000 | 17 | 69,632 |
| `Leaf_00000019` | 67,000 | 17 | 69,632 |
| `Leaf_00000020` | 67,000 | 17 | 69,632 |
| `Leaf_00000021` | 67,000 | 17 | 69,632 |
| `Leaf_00000022` | 67,000 | 17 | 69,632 |
| `Leaf_00000023` | 67,000 | 17 | 69,632 |
| `Leaf_00000024` | 67,000 | 17 | 69,632 |
| `Leaf_00000025` | 67,000 | 17 | 69,632 |
| `Leaf_00000026` | 67,000 | 17 | 69,632 |
| `Leaf_00000027` | 67,000 | 17 | 69,632 |
| `Leaf_00000028` | 66,520 | 17 | 69,632 |
| `Leaf_00000029` | 67,000 | 17 | 69,632 |
| `Leaf_00000030` | 67,000 | 17 | 69,632 |
| `Leaf_00000031` | 67,000 | 17 | 69,632 |
| `Leaf_00000032` | 67,000 | 17 | 69,632 |
| `Leaf_00000033` | 65,416 | 16 | 65,536 |
| `Leaf_00000034` | 66,992 | 17 | 69,632 |
| `Leaf_00000035` | 67,000 | 17 | 69,632 |
| `Leaf_00000036` | 61,056 | 15 | 61,440 |

Outlier leaves (smaller source → fewer nonzero pages → smaller olean):
`Leaf_00000036` (61,056 B, 15 sectors), `Leaf_00000033` (65,416 B, 16 sectors),
`Leaf_00000001` (65,984 B, 17 sectors like the main cluster but slightly smaller).

#### Branch and root `.olean` inventory (13 branches + 1 root)

| Module | Level | `.olean` bytes | 4 KiB sectors |
|---|---|---:|---:|
| `Tile_01_00000000` | L1 | 12,984 | 4 |
| `Tile_01_00000001` | L1 | 12,984 | 4 |
| `Tile_01_00000002` | L1 | 12,984 | 4 |
| `Tile_01_00000003` | L1 | 12,984 | 4 |
| `Tile_01_00000004` | L1 | 12,984 | 4 |
| `Tile_01_00000005` | L1 | 12,984 | 4 |
| `Tile_01_00000006` | L1 | 12,984 | 4 |
| `Tile_01_00000007` | L1 | 12,984 | 4 |
| `Tile_01_00000008` | L1 | 12,984 | 4 |
| `Tile_01_00000009` | L1 | 11,680 | 3 |
| `Tile_02_00000000` | L2 | 13,016 | 4 |
| `Tile_02_00000001` | L2 | 13,016 | 4 |
| `Tile_02_00000002` | L2 | 11,936 | 3 |
| `S4096L32768` (root) | root | 18,656 | 5 |

#### 4 KiB sector footprint summary

| Kind | Count | `.olean` bytes | Sector-aligned bytes |
|---|---:|---:|---:|
| Leaves | 37 | 2,469,968 | 2,564,096 |
| Branches | 13 | 166,504 | 204,800 |
| Root | 1 | 18,656 | 20,480 |
| **Total** | **51** | **2,655,128** | **2,789,376** |

#### Reproduction command

```sh
# From the repo root, with lean/lake on PATH (elan toolchain per lean-toolchain):

# 1. Build the pinned ELF
bash tools/hdd-sqlite/build.sh build/sqlite-hdd/pilot

# 2. Pre-build shared dependencies only (not timed; 475 modules)
lake build +Silmaril.Machine.HDD.Thms +Silmaril.Formats.ELF.HeaderSlice.Thms

# 3. Set PYTHONPATH to include generator sibling modules; run bench.sh at 740e01bb
#    (requires lean_hdd.py and its siblings from origin/codex/hdd-generator @ 42cb7b48)
export PYTHONPATH="<path-to-hdd-generator-tools>:$PYTHONPATH"
bash scripts/hdd-bench/sqlite-one-leaf/bench.sh \
    --elf       build/sqlite-hdd/pilot/libsqlite3.so \
    --out       build/hdd-bench/one-leaf \
    --samples   1 \
    --leaf-bytes 32768 \
    --generator <path-to>/lean_hdd.py

# 4. Stat all 51 oleans
find build/hdd-bench/one-leaf/build/S4096L32768 -name "*.olean" | \
    sort | xargs stat --format="%s %n"
```

**Note:** `lean_hdd.py` at `42cb7b48` requires sibling modules `geometry.py`,
`render_lean.py`, and the `blake3` Python package. Set `PYTHONPATH` or run from
the generator directory; the installed `blake3` C extension satisfies the
dependency.

#### Status vs other configs

| Config | Total `.olean` (B) | Files | Per-leaf status |
|---|---:|---:|---|
| 32 KiB | **2,655,128** (reproduced) | 51 | ✓ **all 51 exact (above)** |
| 2 MiB | 2,068,168 (historical) | 2 | ✓ leaf=2,050,872; root=17,296 |
| 128 KiB | absent | 14 | ✗ not reproduced |
| 256 KiB | absent | 8 | ✗ not reproduced |

Pinned generator commit: `42cb7b489459d17adf0f68f653e5465a50a4ec84`
(branch `origin/codex/hdd-generator`). Do not modify branches #7419 or #7424.

### Notes on raw byte size vs other size concepts

- All sizes above are raw `stat` bytes.
- **Git packed size** will be smaller; Lean source files compress well (repetitive
  decimal literals). Do not substitute Git object sizes for `stat` sizes.
- **OLean files** contain compiled term representations. Their `stat` sizes are
  the relevant import-time cost; at 4 KiB sector granularity, the on-disk
  footprint is `ceil(olean_bytes / 4096) × 4096` bytes.
- **Warm vs cold**: the import timing in `timings.jsonl` measures OS-cache-warm
  deserialization. Cold import reads all `.olean` bytes from storage.

### Cheap entry path for small modules

Branch and root modules are individually importable after their leaf deps and are
small:

- **32 KiB**: 14 non-leaf modules, 42,529 B source total (branches 2,025–3,216 B;
  root 3,743 B). Every branch and root is well under 4 KiB source; no baseline
  change is needed to treat them as separate units.
- **2 MiB root**: 17,296 B `.olean` (exact). A first-leaf proof importing only
  one leaf's `.olean` and `HeaderSlice.Thms` completes in ≈ 0.14 s wall at ≈ 547
  MiB RSS (see `timings.jsonl` `firstleaf_proof` and `header_proof` records).

---

## Appendix: measurement provenance

| Item | Source |
|---|---|
| SQLite full source download | `https://sqlite.org/2026/sqlite-src-3540100.zip`, retrieved 2026-12-03 |
| Archive identity | `manifest.uuid` = `555e07ef…` matching vendored `SQLITE_SOURCE_ID` |
| Manifest `F`-record census | Python parse of extracted `manifest`, SHA3-256/SHA1 checksum verify |
| `F`-record checksum result | 2,287 / 2,287 pass |
| SQLite source tree buckets | `find -type f` sizes, Python bucket script |
| Lean per-leaf source sizes | `git ls-tree -r --long 8dcc5007 examples/lean-hdd-sqlite/stores/4096/` |
| Lean source totals | `timings.jsonl` `generator` records, `origin/codex/hdd-sqlite-one-leaf-bench` |
| 2 MiB `.olean` per-module | `docs/projects/hdd-sqlite-one-leaf.md`, same branch |
| ELF producer | `tools/hdd-sqlite/build.sh`; SHA-256 `1efaf671…` = 1,208,128 B confirmed |
| 32 KiB `.olean` per-leaf sizes | Reproduced 2026-12-03: bench.sh `740e01bb1d`, generator `42cb7b48`, toolchain `67dafde4`, ELF `1efaf671…`; 51 oleans; total 2,655,128 B matches historical |
