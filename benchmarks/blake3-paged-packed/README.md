# BLAKE3 over paged bytes: one `Packed8192` per chunk vs two sectors per chunk

Kernel benchmark for `PagedBytes.blake3HashPacked`
(`Silmaril.Crypto.Blake3.Page.Packed`), which hashes a `PagedBytes Packed8192`: one bounded
8192-bit number per 1024-byte chunk, in an `LBTree` of chunks. It is compared with the existing
`PagedBytes.blake3HashSwar` on `PagedBytes Blake3Page` (two 4096-bit sectors per chunk).

## What is proved

The proofs cover all inputs, with axioms `propext`, `Classical.choice` and `Quot.sound` only.

* **`blake3HashPacked_eq`**: `x.blake3HashPacked = x.blake3HashSwar`, the existing paged hash on
  the same `PagedBytes Packed8192`. Through the existing theorems this gives:
  * `blake3HashPacked_eq_hashFold` and `hash?_blake3HashPacked` (sizes within `validSize`): the
    BLAKE3 spec on `x.toBytes`;
  * `blake3HashPacked_ofBytes`: the digest of any byte list packed with `PagedBytes.ofBytes`.
* **`blake3HashPacked_toPackedChunks`**: the relation to the two-sector representation. Converting
  `PagedBytes Blake3Page` page by page (`Blake3Page.toPacked`, one shift and one add) and hashing
  with the new path gives `blake3HashSwar` of the original. `toBytes_toPackedChunks` says the
  bytes are unchanged.
* **Cases.** These theorems cover:
  * canonical chunk grouping: chunk `i` is leaf `i`, the `LBTree` leaves in order;
  * chunk counters `first + leftLeaves n` down the tree, the same split as `BinTree.balanced`;
  * a partial last chunk: length `min 1024 (size - 1024 i)`, zero padding by `PagedBytes.zero_suffix`;
  * the empty message: `pagesRoot` on `PageTree.empty` is the empty-input root;
  * the one-chunk root: the leaf is compressed with ROOT;
  * trees whose leaf count is not a power of two: the `LBTree` index decides the split.
* **Split, the other way:** `toSectorChunks` splits each chunk with the canonical
  `Packed8192.toSectors` (`Blake3Page.ofPacked`). `blake3HashSwar_toSectorChunks` says the
  existing hash of the split chunks is `blake3HashPacked`, and the two conversions are mutually
  inverse (`toSectorChunks_toPackedChunks`, `toPackedChunks_toSectorChunks`).
* **Short tails do not hash padding:**
  * `PackedPage.leafOutput_spec`: a leaf of logical length `len ≤ 1024` is the spec on exactly
    `KBytes.unpack len v`;
  * `leafOutput_mod`: the bits above `len` bytes do not matter;
  * `leafOutput_padTo`: a zero-padded tail hashes as the tail;
  * `toListLE_ofListLEWrap_padTo`: the bytes are the tail, then zeros;
  * `toSectors_snd_eq_zero`: a tail of at most 512 bytes has a zero high sector.
* **Kernel tests** (`Tests.lean`, `decide +kernel`):
  * the official digests at 0, 1, 1024, 1025, 3073 and 4097 bytes;
  * 1025 bytes through `toSectorChunks` and the existing path;
  * a 100-byte tail with nonzero bits above byte 100 gives the same leaf, and differs from
    hashing the 1024 padded bytes as a full chunk.

**Hot path.** Recursion runs directly over the `LBTree`, building no list, with `Nat.log2` for
`leftLeaves`.
* Full chunks use `Chunk1024.compress1024` (blocks are constant right shifts).
* The partial last chunk uses `Swar.chunkOutputNat`.
* Parents use `Swar.parentNat`.
* The digest is formatted with `KBytes.unpack 32`. `digestBytes_eq_unpack` proves it equal to the
  existing `digestBytes`, which costs about 22 ms in the kernel.

## Method

`bench_tree.py`.
* Each message is a checked constant: an explicit `LBTree` literal of seeded random bytes, with
  its zero-padding proof checked at declaration.
* The timed checks are kernel-only `decide` against the digest from the independent Python
  reference (`../blake3-kernel/bench.py`).
* The six backends run in one `lean` process, with 2 repetitions in alternating order and
  3 checks each.

| Backend | What it measures |
|---|---|
| new packed | `blake3HashPacked` on `PagedBytes Packed8192` |
| existing sectors | `blake3HashSwar` on `PagedBytes Blake3Page` |
| existing generic on packed | `blake3HashSwar` on the same `PagedBytes Packed8192` (generic `ChunkView`) |
| convert sectors->packed + new | `toPackedChunks` then `blake3HashPacked`, conversion inside the check |
| new packed, root only | `pagesRoot` as a number, digest formatting excluded |
| existing sectors, root only | `pageTreeRootSwar` as a number, digest formatting excluded |

Commit `4d8d1cf036`, a pre-rebase commit of #7126. Its hash and tree functions are the ones #7126 merges; #7126 later added the split bridge, short-tail theorems and scoped instances without changing them. Raw output, with environment and every repetition:
[`results-tree-2026-12-02.tsv`](results-tree-2026-12-02.tsv). Midway through the run, the
benchmark process was pinned to one core while an unrelated small build used other cores.
Backends are interleaved within each repetition, so the ratios compare like with like.

## Results

Medians over the two repetitions, in ms (per chunk in parentheses). The speedup is existing
sectors ÷ new packed.

| Message | Chunks | New packed | Existing sectors | Speedup | Convert + new | Root only: new | Root only: existing |
|---|---:|---:|---:|---:|---:|---:|---:|
| 0 B | 0 | 4.7 | 25.4 | 5.4× | 4.9 | 1.8 | 2.3 |
| 100 B | 1 (partial) | 6.2 | 27.8 | 4.5× | 6.5 | 3.3 | 4.1 |
| 1024 B | 1 | 14.4 | 49.6 | 3.5× | 15.9 | 11.4 | 23.2 |
| 1500 B | 2 | 27.8 (13.9) | 61.9 (31.0) | 2.2× | 28.1 | 24.3 | 36.5 |
| 4096 B | 4 | 59.4 (14.8) | 135.0 (33.8) | 2.3× | 58.4 | 51.7 | 106.6 |
| 5000 B | 5 | 83.2 (16.6) | 162.1 (32.4) | 1.9× | 88.0 | 78.7 | 131.3 |
| 13412 B | 14 | 219 (15.7) | 525 (37.5) | 2.4× | 228 | 205 | 447 |
| 16384 B | 16 | 259 (16.2) | 586 (36.6) | 2.3× | 263 | 256 | 568 |
| 64 KiB | 64 | 1460 (22.8) | 3173 (49.6) | 2.2× | 1396 | 1344 | 3112 |
| 100 KiB | 100 | 2466 (24.7) | 5284 (52.8) | 2.1× | 2410 | 2409 | 5269 |
| 256 KiB | 256 | 7116 (27.8) | 16462 (64.3) | 2.3× | 7109 | 7060 | 16550 |

"Existing generic on packed" splits each chunk into two sectors (`Blake3Page.ofPacked`, the
same split as `toSectorChunks`) and runs the existing path. It was within 3% of "existing sectors" at every size; the TSV has
those figures.

## Reading

* **No crossover in 0–256 chunks.** The new path is faster at every size measured:
  * 3.5–5.4× for empty and one-chunk messages, where the existing path pays about 22 ms of
    `digestBytes`;
  * 1.9–2.4× from two chunks up.
* **Root only, without digest formatting.**
  * 2.0× for one full chunk; 2.1–2.3× at 4 and at 14–256 chunks.
  * 1.5× at 2 chunks and 1.7× at 5, where a partial last chunk takes the same
    `chunkOutputNat` on both paths.
  * 1.25× for empty and partial-only messages, which do no full-chunk work.
* **Where the gain comes from.** Mostly the chunk compression: `compress1024` takes about 10.5 ms
  against 21 ms for `chunkOutputNat`. Traversal adds to that: the new path walks the `LBTree`
  directly, while the existing path builds the chunk list and runs `BinTree.balanced` over list
  indexing.
  * The representation is not the source. The existing hash on the same `Packed8192` pages costs
    the same as on two sectors.
* **Conversion is cheap.** Converting two-sector pages to `Packed8192` (`toPackedChunks`) inside
  the check costs at most about 6% at any size (+1.5 ms at 1024 B, +4.8 ms at 5000 B; negative
  at 4, 64 and 100 chunks), which is noise level. The representations are interchangeable at the
  page level.
* **Per-chunk cost rises with message size, on both paths.**
  * New path: about 14–16 ms per chunk up to 16 chunks, 23 ms at 64 and 28 ms at 256.
  * Existing path: 31–37 ms, rising to 64 ms.
  * The ratio stays about 2.2×. The cause was not isolated: the large literal constant and
    kernel caches are candidates, the 8192-bit chunk numbers are not.
* **Noise.** Repetitions differed by up to about 10%, for example the 14-chunk existing path at
  582 vs 469 ms. Every speedup above is at least 1.9×, well outside that.

## How to run

```
lake build Silmaril.Crypto.Blake3.Page.Packed.Thms
python3 -I benchmarks/blake3-paged-packed/bench_tree.py --runs 3 --reps 2 > results.tsv
python3 -I benchmarks/blake3-paged-packed/bench_tree.py --sizes 0 1024 5000 --backends "new packed (blake3HashPacked)"
```

The whole default run (11 sizes, up to 256 chunks) took 14 minutes here.
