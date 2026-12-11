# BLAKE3 over page trees: `file => digest` proofs for 4 KiB, 1 KiB and 512-byte pages

This project proves concrete statements `hashFold compress32 file.toBytes = digest` for a file
held as a left-balanced tree of physical pages, and measures the end-to-end Lean time to get them
for the pinned SQLite HDD fixture. It follows #7012 (`blake3_pages_def`), #7021/#7126
(`compress1024`, one `Packed8192` per chunk, wide batches) and the `PackedNat`/`Sector` work, and
uses the module grouping of the Lean HDD generator (#7419) and its SQLite fixture (#7424).

The result: **staged certificates** win. Each leaf module certifies the chaining values of its
32 KiB groups with one wide batch each (`Wide.tree`), the root combines the certificates with
parent compressions only, and the root theorem is composed. With 128 KiB leaf modules and a flat
tree the SQLite fixture takes 7.4 s from bytes to checked theorem (4 KiB or 1 KiB pages; 8.6 s
for 512-byte pages), against 39.0 s for the existing checked-file loader and 66–69 s for one
direct kernel check. The proofs are
general theorems; the generated modules contain data, literal chaining values the kernel checks,
and proof terms that apply those theorems. Results are in [Results](#results).

## Three different sizes

| Term | Size | What it is | Where it appears |
|---|---|---|---|
| **Physical page** | 4096, 1024 or 512 bytes | One leaf of the storage tree: one bounded little-endian number `PackedLog h` (`h = 12, 10, 9`), the HDD `Sector h` type | `PagedBytes (PackedLog h)`, the tree leaves |
| **BLAKE3 chunk** | always 1024 bytes | The unit of the BLAKE3 algorithm: chunk `j` is bytes `[1024 j, 1024 j + 1024)` with counter `j` | the hash only |
| **Module grouping** | 32 KiB leaf modules, fanout 4 (as the HDD fixture); swept 32 KiB–2 MiB, fanout 4 and 16 | How a generator splits the tree into Lean modules (`Leaf_<i>`, `Tile_<l>_<i>`, root) | build scheduling only |
| **Certificate batch** | 32 KiB (at most the leaf module) | A full power-of-two group of pages checked by one wide batch | proof terms only |

The physical page decides the representation and its tree; the chunk is fixed by BLAKE3; grouping
and batching only decide where the kernel checks what. Each comparison of page sizes holds the
grouping and the 32 KiB batch fixed; the grouping is swept separately.

| Page | Pages of SQLite (1,208,128 B) | Chunks per page | Pages per chunk | HDD grouping: leaf / branch modules |
|---|---:|---:|---:|---:|
| 4096 | 295 | 4 | — | 37 / 13 |
| 1024 | 1180 | 1 | 1 | 37 / 13 |
| 512 | 2360 | — | 2 | 37 / 13 |

## Semantics kept across representations

All three layouts hash the same bytes the same way. The theorems below prove it for every input.

* **Bytes and order.** A page's number is little-endian: byte `i` of the page is
  `val / 256 ^ i % 256`. Pages are in file order. A 4 KiB page holds chunks `4 p … 4 p + 3`
  (chunk `j` of the page is `val >>> 8192 j`); a 512-byte page is half a chunk, and chunk `j` is
  `PackedLog.join` of sectors `2 j` and `2 j + 1`.
* **Tree shape.** The page tree is left-balanced (`LBTree`, `PageTree`). Because
  `leftLeaves (2 ^ g (n - 1) + k) = 2 ^ g leftLeaves n` (`1 ≤ k ≤ 2 ^ g`) and
  `leftLeaves ⌈n / 2⌉ = leftLeaves n / 2` (`n ≥ 3`), every node of a page tree is a node of the
  BLAKE3 chunk tree, so a page tree's shape is the chunk tree's.
* **Counters, flags, ROOT.** Chunk counters are chunk indices. Only the top node carries ROOT;
  a one-chunk file is the chunk's ROOT output with counter 0, not a parent.
* **End of file, empty file.** The file is `size` bytes. The last page may be partial; its
  number must be below `256 ^ k` for its `k` message bytes (`lastPadded`, one comparison), and
  those zero bytes are not message bytes: a partial chunk is compressed with its true length, and
  a chunk past the end of the file does not exist. The empty file has no pages and hashes as the
  one empty chunk.
* **No storage padding is hashed.** In particular a 4 KiB page with fewer than four chunks of
  message has fewer than four leaves, and a 512-byte trailing sector is a chunk of at most 512
  bytes.

## Theorems

`Silmaril.Crypto.Blake3.Layout` (headers `Defs`/`Thms`, proofs under
`Silmaril/Proofs/Crypto/Blake3/Layout/`):

| Theorem | Statement (for all inputs) |
|---|---|
| `hash_eq_hashFold` | `hash g x = hashFold compress32 x.toBytes` for `x : PagedBytes (PackedLog (g + 10))` (4 KiB: `g = 2`; 1 KiB: `g = 0`). Proved through the existing paged digest `PagedBytes.blake3HashSwar` and its theorem `blake3HashSwar_eq`. |
| `halfHash_eq_hashFold` | the same for `x : PagedBytes (PackedLog 9)`, through `PagedInput.hashSwar_eq_hashFold` on the paired chunks |
| `treeOutput_node`, `halfOutput_node` | a node's output is the parent (or ROOT parent) of its children's outputs; the right child starts `leftLeaves n` pages later. The premises are the children's certificates. |
| `treeOutput_wide`, `halfOutput_wide` | a full group of `2 ^ q` pages is `Wide.tree false (q + g) (2 ^ g * first) (chunkVals g t)`, one wide batch (proved `Wide.tree_eq`) |
| `hashFold_of_output`, `halfHashFold_of_output` | a certified root output and its 32 bytes give the digest statement |
| `ofPageTree`, `zero_suffix_of_lastPadded` | a page tree with a passing last page is a `PagedBytes` |

`Silmaril.Machine.HDD.Pages`: `File.toList_eq_of_pagesAgree` identifies an HDD `File`'s logical
bytes with the first `byteLength` bytes of a list of pages, given one comparison per page
(`Tree.pagesAgree`). This is the bridge to the HDD fixture's complete sparse trees.

Each digest path uses the proved backends: `Chunk1024.compress1024` for full chunks,
`Swar.chunkOutputNat` for a partial chunk, `Swar.parentNat` for parents and `Wide.tree` for
batches. All theorems, and every generated `hash_eq`, depend only on `propext`,
`Classical.choice` and `Quot.sound`. No chaining value is trusted: each literal is an equation the
kernel checks, and no `native_decide` or `sorry` is used.

## Generated modules

[`scripts/blake3-layout/blake3_layout.py`](../../../scripts/blake3-layout/blake3_layout.py) reads a file
and writes `Generated.Blake3Layout.<Name>` with the HDD generator's grouping and names (it
imports `tools/lean-hdd/geometry.py`). A leaf module defines `page_<i> : Nat` literals and
`sector_<i> : PackedLog h` exactly as the HDD leaves do, its left-balanced `tree`, and
`cv_eq : treeOutput false g size tree first = cv`. A leaf module larger than one certificate
batch names each batch's subtree `unit_<i>` and certifies it (`unit_<i>_eq`) first; `cv_eq` and
the root combine those certificates. Branch modules define their `tree` from their
children's and compose `cv_eq` from the children's. The root defines `file : PagedBytes …` and
proves `hash_eq : hashFold compress32 file.toBytes = digest`. With `--hdd-module`, a module
`<root>.Hdd` proves `hashFold compress32 <hdd root>.file.toList = digest` for the HDD store of
the same bytes.

Unlike the HDD store, every page is present (a zero page is the literal `0`) and every module is
emitted: zero pages are message bytes and are hashed. `--mode`:

| Mode | Leaf modules | Branch / root modules |
|---|---|---|
| `staged` | one wide batch per full power-of-two group of at most `--batch-bytes`; direct evaluation of a partial tail | compose children's certificates; check parents only |
| `staged-serial` | direct kernel evaluation of the group (`compress1024` per chunk) | as `staged` |
| `direct` | data only | the root checks the whole digest in one kernel evaluation |

`--literal-bytes 1024` writes each 4 KiB page as `PackedLog.join` of four 1 KiB literals (the page
value is the same); `--leaf-bytes`, `--fanout` and `--batch-bytes` change the grouping. The
defaults are the fastest measured grouping (128 KiB, 16, 32 KiB);
`--leaf-bytes 32768 --fanout 4 --layout hierarchical` gives the HDD fixture's modules.

## HDD's existing hashes

The HDD generator records BLAKE3 values in TOML metadata, computed in Python and not proved in
Lean: `Store.toml`'s `blake3` is the plain digest of the whole file (for SQLite
`bc000205…f6bd`, the digest proved here), and each leaf's and page's `blake3` is the plain digest
of that leaf's or page's own bytes. Those per-leaf digests are not BLAKE3 chaining values of the
file's chunk tree (they are ROOT outputs of separate messages, counted from chunk 0) and cannot be
combined into the file digest. This project does not change them; it proves the whole-file value
and certifies tree chaining values of its own.

## Results

Measured on 2026-12-03; raw JSON Lines in
[`scripts/blake3-layout/bench/`](../../../scripts/blake3-layout/bench/), method in its README.

All times are seconds of wall clock for the SQLite fixture (1,208,128 bytes), median of three
cold trials (ranges in the raw results), on one 24-vCPU gVisor host with 20 concurrent `lean -j1`
processes unless noted. **Total** is generation (`blake3_layout.py`, about 1.7–1.8 s, mostly its
Python BLAKE3 reference) plus the cold build of every generated module; shared library modules
were prebuilt. Every row ended in a kernel-checked `hash_eq` for the same digest.

| Configuration | Modules | 4 KiB pages | 1 KiB pages | 512 B pages |
|---|---:|---:|---:|---:|
| **Staged, 128 KiB leaf modules, fanout 16 (fastest)** | 11 | **7.4** | **7.4** | **8.6** |
| Staged, 64 KiB leaves, fanout 16 | 22 | 9.2 | 8.8 | 10.3 |
| Staged, 256 KiB leaves, fanout 16 | 6 | 9.0 | 10.0 | 12.0 |
| Staged-serial (no wide batch), 128 KiB, fanout 16 | 11 | 12.0 | 11.6 | 12.5 |
| Staged, HDD grouping (32 KiB leaves, fanout 4) | 51 | 17.6 | 15.1 | 17.2 |
| Staged-serial, HDD grouping | 51 | 16.7 | 18.5 | 20.9 |
| Direct (one kernel check in the root), HDD grouping | 51 | 68.7 | 65.8 | 68.9 |
| Staged, 128 / 512 KiB leaves, fanout 4 | 14 / 4 | 10.5 / 12.9 | 10.2 / 14.2 | 10.7 / 19.1 |
| Staged, one 2 MiB leaf module (`lean -j1`; `-j20`) | 2 | 23.6; 21.4 | 26.6 | 44.9 |
| Existing loader `blake3_pages_def` (4 KiB `ChunkPage`, one module, `-j1`) | 1 | 39.0 | — | — |

| Incremental and bridge | 4 KiB | 1 KiB | 512 B |
|---|---:|---:|---:|
| Root module alone, children built (staged / direct) | 1.3 / 51.6 | 1.3 / 49.2 | 1.3 / 50.2 |
| HDD `File` bridge module (`<root>.Hdd`) | 1.8 | 3.9 | 7.0 |
| HDD store itself (`lean_hdd.py`, 51 modules, built first, not in the totals) | 4.2 | 7.6 | 15.8 |

A smaller input (102,523 random bytes, 5 modules at the HDD grouping) took 3.9 / 3.6 / 4.4 s
staged, 4.1 / 4.3 / 4.7 s staged-serial and 6.3 / 6.7 / 6.4 s direct, against 4.3 s for the
existing loader.

**Reading.**

* **Fastest verified path.** Staged certificates with wide leaf batches and a flat module tree:
  ten 128 KiB leaf modules in parallel, then the root. 7.4 s end to end for 4 KiB or 1 KiB pages,
  5.3× faster than the existing loader and 9× faster than one direct kernel check. After a change
  confined to the leaves, re-checking the root takes 1.3 s.
* **Wide batches.** A 32-chunk wide batch replaces 32 `compress1024` checks: a 32 KiB leaf module
  needs 1.71 s of CPU instead of 2.45 s (4 KiB pages). With 128 KiB leaves this is 7.4 s against
  12.0 s end to end. At the HDD grouping it is lost in per-process overhead (below).
* **Direct evaluation** of the whole digest costs about 50 s in the root alone (8.5–8.9 GiB) for
  every layout, far more than the sum of its chunk compressions; it does not parallelize.
* **Per-process overhead decides the grouping.** Every module pays about 1.2 s of user time to
  import the BLAKE3 headers (Mathlib, below), and under 20 concurrent processes the host adds
  more system time than user time (77–92 s user, 81–107 s system summed over the 51 modules of the
  HDD grouping). Fewer, larger modules win until a module becomes the critical path: 128 KiB is
  the optimum here; 512 KiB and one 2 MiB module are slower. Within one process, `lean -j20`
  saved only 2.3 s of 21.9 s: the checks run serially. A flat tree (fanout 16: the root directly over
  the leaves) saves one module level, about 3 s.
* **Layouts.** 4 KiB and 1 KiB pages are within noise of each other at the fastest groupings;
  with larger modules 4 KiB pages are 1–3 s faster. 512-byte
  pages cost more as modules grow (twice the declarations, deeper trees: 2.09 s against 1.71 s of
  CPU per 32 KiB leaf; 44.9 s against 23.6 s for one module) and in the bridge (twice the pages).
  Writing 4 KiB pages as four 1 KiB literals did not change the HDD-grouping total (17.1 s against
  17.6 s).
* **Budget.** With 8 processes instead of 20 the HDD grouping took 19.9–21.4 s: less system time
  (39–43 s), less parallelism.
* **Memory.** Each process peaks at 3.8–4.8 GiB (6.3–6.8 GiB for a 2 MiB module, 8.5–8.9 GiB for
  the direct root); the schedule's estimated peak is 40 GiB for the fastest configuration and
  76 GiB for the HDD grouping at 20 processes.

**Confounders.** One host, a gVisor sandbox whose system time grows with the number of concurrent
`lean` processes; the 1.2–1.4 s import cost of `Silmaril.Crypto.Word`'s public
`import Mathlib.Tactic`, shared by every BLAKE3 path including the baseline; and noise of up to
about 35 % between trials at 20 processes (all three trials are in the raw results). Details are
in the [benchmark README](../../../scripts/blake3-layout/bench/README.md).

**Follow-ups.** Removing the Mathlib import from the BLAKE3 headers' public closure would cut the
per-module cost most. The bridge checks all pages in one module and could be split per leaf.
Generation could use a native BLAKE3 for its (untrusted) reference values.

## Reproduce

```sh
out=build/sqlite-hdd/pilot
bash tools/hdd-sqlite/build.sh "$out"
lake build Silmaril.Crypto.Blake3.Layout.Thms Silmaril.Machine.HDD.Pages.Thms
python3 -I scripts/blake3-layout/blake3_layout.py "$out/libsqlite3.so" build/b3/sqlite4k \
  --name SqliteP4096 --page-size 4096          # fastest: 128 KiB leaves, fanout 16
# The HDD fixture's grouping: add --leaf-bytes 32768 --fanout 4 --layout hierarchical
lake env python3 -I scripts/blake3-layout/build_store.py build/b3/sqlite4k build/b3/sqlite4k-olean --jobs 20
bash scripts/blake3-layout/bench/run.sh "$out/libsqlite3.so" build/b3/bench 3
lake env python3 scripts/blake3-layout/regression.py --kernel
```
