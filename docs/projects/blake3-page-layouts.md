# BLAKE3 over page trees: `file => digest` proofs for 4 KiB, 1 KiB and 512-byte pages

This project proves concrete statements `hashFold compress32 file.toBytes = digest` for a file
held as a left-balanced tree of physical pages, and measures the end-to-end Lean time to get them
for the pinned SQLite HDD fixture. It follows #7012 (`blake3_pages_def`), #7021/#7126
(`compress1024`, one `Packed8192` per chunk, wide batches) and the `PackedNat`/`Sector` work, and
uses the module grouping of the Lean HDD generator (#7419) and its SQLite fixture (#7424).

The result: **staged certificates** win. Each 32 KiB leaf module certifies its group's chaining
value with one wide batch (`Wide.tree`), branch and root modules combine their children's
certificates with parent compressions only, and the root theorem is composed. The proofs are
general theorems; the generated modules contain data, literal chaining values the kernel checks,
and proof terms that apply those theorems. Results are in [Results](#results).

## Three different sizes

| Term | Size | What it is | Where it appears |
|---|---|---|---|
| **Physical page** | 4096, 1024 or 512 bytes | One leaf of the storage tree: one bounded little-endian number `PackedLog h` (`h = 12, 10, 9`), the HDD `Sector h` type | `PagedBytes (PackedLog h)`, the tree leaves |
| **BLAKE3 chunk** | always 1024 bytes | The unit of the BLAKE3 algorithm: chunk `j` is bytes `[1024 j, 1024 j + 1024)` with counter `j` | the hash only |
| **Module grouping** | 32 KiB leaf modules, fanout 4 (as the HDD fixture) | How a generator splits the tree into Lean modules (`Leaf_<i>`, `Tile_<l>_<i>`, root) | build scheduling only |
| **Certificate batch** | up to the leaf module, 32 KiB here | A full power-of-two group of pages checked by one wide batch | proof terms only |

The physical page decides the representation and its tree; the chunk is fixed by BLAKE3; grouping
and batching only decide where the kernel checks what. The main comparison holds grouping and
batching at the HDD fixture's 32 KiB / fanout 4 and varies the page size; a separate sweep varies
the grouping.

| Page | Pages of SQLite (1,208,128 B) | Chunks per page | Pages per chunk | Leaf modules | Branch modules |
|---|---:|---:|---:|---:|---:|
| 4096 | 295 | 4 | — | 37 | 13 |
| 1024 | 1180 | 1 | 1 | 37 | 13 |
| 512 | 2360 | — | 2 | 37 | 13 |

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

[`tools/blake3-layout/blake3_layout.py`](../../tools/blake3-layout/blake3_layout.py) reads a file
and writes `Generated.Blake3Layout.<Name>` with the HDD generator's grouping and names (it
imports `tools/lean-hdd/geometry.py`). A leaf module defines `page_<i> : Nat` literals and
`sector_<i> : PackedLog h` exactly as the HDD leaves do, its left-balanced `tree`, and
`cv_eq : treeOutput false g size tree first = cv`. Branch modules define their `tree` from their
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
value is the same); `--leaf-bytes`, `--fanout` and `--batch-bytes` change the grouping.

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
[`benchmarks/blake3-layout/`](../../benchmarks/blake3-layout/), method in its README.

RESULTS_PLACEHOLDER

## Reproduce

```sh
out=build/sqlite-hdd/pilot
bash tools/hdd-sqlite/build.sh "$out"
lake build Silmaril.Crypto.Blake3.Layout.Thms Silmaril.Machine.HDD.Pages.Thms
python3 -I tools/blake3-layout/blake3_layout.py "$out/libsqlite3.so" build/b3/sqlite4k \
  --name SqliteP4096 --page-size 4096 --leaf-bytes 32768 --fanout 4 --layout hierarchical
lake env python3 -I tools/blake3-layout/build_store.py build/b3/sqlite4k build/b3/sqlite4k-olean --jobs 20
bash benchmarks/blake3-layout/run.sh "$out/libsqlite3.so" build/b3/bench 3
lake env python3 tests/tools/blake3-layout/test_blake3_layout.py --kernel
```
