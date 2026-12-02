# 4096-byte storage pages: three representations, kernel vs compiled

This benchmark compares three `Silmaril.StoragePage` representations of a 4096-byte page:

| tag | type | layout |
|---|---|---|
| `chunk` | `Silmaril.ChunkPage` | four `Blake3Chunk`s, i.e. eight 512-byte `Sector` numbers (`< 2 ^ 4096`) |
| `lane` | `Silmaril.Machine.PageStorage.LanePage` | a perfect binary tree of height 7 with 128 `O256` (`BitVec 256`) lanes, little-endian within a lane |
| `tree` | `Silmaril.Machine.Page.Page 12` | a height-12 tree of bytes whose `uniform` nodes compress constant runs |

All three representations are proved lawful over the same byte view (`toListLE`), so every case
below computes the same bytes. Two kinds of measurement are reported, and they are not
comparable with each other:

- **Kernel** (`bench.py`). Each claim is proved as `of_decide_eq_true _ _ (Eq.refl true)`, the
  term `decide +kernel` builds. Only `addDecl` is timed, i.e. the kernel type checker evaluating
  the claim. Elaboration, imports and the type checking of the literal definitions are excluded.
  Every expected value comes from a Python model of the same bytes.
- **Compiled** (`Native.lean`). A native executable runs each operation `count` times with
  inputs that depend on the loop index.

## Inputs

- **Dense data.** Byte `i` is `(i + i / 1024) % 256`: no two neighbouring bytes are equal, and
  the four chunks differ. `tree` therefore has no compression (4096 leaves).
- **Zero page with one write.** `setByte zero 3000 1`. Here `tree` stays at 25 nodes.
- **Literal vs list.**
  - `lit_<rep>` is the representation's normal form written out as a term (four chunk numerals;
    128 lane numerals; 8191 tree nodes). It measures access *after* materialization.
  - `ofListLE data` starts from the 4096-byte list computed in the kernel. It measures
    materialization together with the access. The `baseline` rows give the cost of the list
    itself.
- **Full observation.** `sum` is an order-sensitive checksum, `foldl (acc * 257 + b) % p`. It
  reads every byte and is cheaper than list equality on `UInt8` (`data_eq`).

## Reproduce

```sh
lake build Silmaril.Machine.PageStorage.Thms Silmaril.Machine.PageStorage.Lanes.Thms \
  Silmaril.Prelude.Sector.ChunkPage.Thms
python3 -I benchmarks/page4k-kernel/bench.py --runs 3 > kernel.tsv
```

The compiled timings need an executable target. These modules import `Silmaril.Prelude.Defs`,
which imports Mathlib, so linking by hand (as `benchmarks/sector-kernel` does) is impractical.
The measured binary was built from a **temporary, uncommitted** `lakefile.toml` entry:

```toml
[[lean_exe]]
name = "page4k-native"
root = "Native"
srcDir = "benchmarks/page4k-kernel"
```

Then run `lake build page4k-native && .lake/build/bin/page4k-native 1000` three times. The first
build compiles about 9,600 C objects, mostly Mathlib.

## Provenance

The source is commit `b27963f4a7` plus the files in this directory, built with Lean
`nightly-2026-11-05` on 2026-12-02. It ran once, in an 18-core gVisor Linux sandbox, with nothing
else running during the timed runs. The raw outputs are
[`kernel-2026-12-02.tsv`](kernel-2026-12-02.tsv) (three runs per case) and
[`native-2026-12-02.csv`](native-2026-12-02.csv) (three runs, `count = 1000`). The tables give
medians. They come from a single host, and the run-to-run spread is up to about 15%.

## Kernel (median of 3, ms)

| case | `chunk` | `lane` | `tree` | what is evaluated |
|---|---:|---:|---:|---|
| `lit_read` | 0.65 | 1.30 | 1.50 | `getByte` at 3000 |
| `lit_write_read` | 0.61 | 1.63 | 3.72 | `setByte` at 3000, then read it |
| `lit_write16_read` | 1.74 | 4.05 | 15.1 | 16 `setByte`s, then read the last one |
| `lit_chunk_eq` | 0.67 | 2.30 | 118 | `chunk p 2` as a `Blake3Chunk`, compared with a numeral |
| `lit_chunk_sum` | 110 | 94.6 | 219 | checksum of chunk 2's 1024 bytes (hash-preparation bytes) |
| `lit_sum` | 643 | 589 | 660 | checksum of all 4096 bytes |
| `lit_write16_sum` | 615 | 593 | 812 | 16 writes, then the checksum of all bytes |
| `list_read` | 296 | 272 | 336 | `getByte (ofListLE data) 3000` |
| `list_chunk_eq` | 294 | 448 | 1,178 | `chunk (ofListLE data) 2` |
| `list_sum` | 1,562 | 2,597 | 5,570 | materialize from the list, then checksum every byte |
| `zero_write_read` | 0.69 | 2.04 | 3.65 | one write on `zero`, read it back |
| `zero_chunk_eq` | 0.89 | 2.64 | 73.3 | chunk 2 of that page |
| `zero_sum` | 626 | 307 | 331 | checksum of that page |
| `convert_to_chunk_sum` | — | 1,571 | 1,728 | `convert ChunkPage`, then checksum |
| `convert_to_lane_sum` | 2,728 | — | 2,722 | `convert LanePage`, then checksum |
| `convert_to_tree_sum` | 5,477 | 5,561 | — | `convert (Page 12)`, then checksum |

Baselines:
- `sum` of a 4096-element list numeral: 163 ms.
- `sum data`, which also computes the list: 523 ms.
- `data = data` (list equality): 576 ms.

The `*_sum` rows therefore include about 160 ms of checksum, and the `list_*` rows include about
360 ms of computing `data`.

What the table shows (for this data and these operations only):

- **Access and update on a materialized page take milliseconds or less in all three.** `chunk`
  is fastest: one division of the index, then digit arithmetic on one 8192-bit number. `lane`
  descends 7 levels to a 256-bit number. `tree` descends 12 levels to a byte; a write rebuilds the
  path with `mkBranch`, which is why 16 writes cost 15 ms against 1.7 ms for `chunk`.
- **Chunk extraction for hashing:**
  - `chunk` is a field projection, 0.7 ms.
  - `lane` packs 32 lanes into one number, 2.3 ms.
  - `tree` lists 1024 bytes and reads them back as a number, 118 ms; on the zero page, 73 ms.
  - Producing the chunk's *bytes* costs about 100–220 ms in every representation, because that
    is list work.
- **Materialization from a byte list and full serialization cost seconds.** They are dominated by
  list work: splitting, `leVal` and `unpack`. `tree` is the most expensive to build from a
  dense list (`list_sum` 5.6 s, `convert_to_tree_sum` 5.5 s). The likely cause is that each of
  its 4095 internal nodes goes through `mkBranch`'s uniform check; this was not profiled. `chunk` is the cheapest (1.6 s).
- **Zeros.** `lane` and `tree` serialize a zero page in about 310–330 ms, `chunk` in 626 ms,
  because `chunk` divides 8192-bit numbers to produce zero digits. A uniform page is one `tree`
  node, but this benchmark does not exercise sparse workloads beyond one write.
- **Caveats.** These are microexamples on one page. They do not predict whole-memory
  workloads, sharing across pages, or sparse pages with many writes. `ChunkPage` and `LanePage`
  have no uniform compression, so a mostly-zero memory of many pages would favour `tree`.

## Compiled (median of 3, `count = 1000`, µs per operation)

| phase | `chunk` | `lane` | `tree` |
|---|---:|---:|---:|
| `materialize` (`ofListLE` of a 4096-byte list, read byte 0) | 1,715 | 1,083 | 878 |
| `getByte` | 0.78 | 0.83 | 1.05 |
| `setByte`, then `getByte` | 3.2 | 2.5 | 2.2 |
| 1,000 chained `setByte`s (per write) | 2.3 | 1.6 | 1.2 |
| `setByte`, then `chunk` (`toNat % 251`) | 5.3 | 23.7 | 519 |
| `setByte`, then `toListLE` and a byte sum | 533 | 431 | 415 |

In compiled code `chunk` is still the cheapest chunk extraction and `tree` the most expensive.
Byte access and update cost a few µs in all three. Materialization favours `tree` and `lane`,
because `chunk` folds 1024 bytes into one big number per chunk. No compiled-code tuning was
done; `KBytes.unpack` runs as its `@[csimp]` replacement `unpackFast`.
