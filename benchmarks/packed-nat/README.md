# Fixed-width bounded numbers in the kernel: shifts vs division, one `Nat` vs split

This benchmark backs the representation choices of `Silmaril.PackedNat`
(`Silmaril/Prelude/PackedNat/Defs.lean`): one `Nat < 2 ^ bits`, read little-endian, with
shift/mask operations. It compares:
- the shift forms against the division/modulo/power forms the theorems equate them with;
- one number against split representations of the same bits;
- the API against `BitVec` and the existing `Sector`/`Blake3Page`/`ChunkPage` types.

Only the **Lean kernel** is measured. No native (compiled) code is timed here.

## Method

- **What is timed.** `bench.py` elaborates each claim once, then adds it `--reps` times as a
  theorem proved by `Eq.refl true`. It times only each `addDecl`, i.e. one kernel check.
  Elaboration, imports, process start-up and the checking of the data definitions are excluded.
  - Every claim has the form `Nat.beq lhs rhs = true`, `T.beq lhs rhs = true` or
    `decide (a = b) = true`, so the kernel must evaluate `lhs` completely.
  - `rhs` comes from the Python model in `bench.py`, never from Lean. Every check passed, so the
    run also cross-checks every form against that model.
- **Control.** `control` (`Nat.beq 0 0 = true`) is the fixed cost of one `addDecl`, about 110 µs.
  The tables subtract it. `eq_only` compares the data with a copy of itself; it is within noise
  of `control`.
- **Data.** Width `W` has one dense pseudo-random number `X`: SHA-256 in counter mode, with the
  top bit set. Every workload at that width uses the same `X`. Split representations hold the
  same bits as a perfect binary tree of `L`-bit leaves (`L = 512` or `4096`), written as a
  literal, so they measure access only.
- **Construction kept separate.** `construct_*`, `promote/*` (one number to tree) and
  `demote/*` (tree to one number) measure building a representation.
  - The `PackedNat` (`PX`), `Sector`, `Blake3Page` and `ChunkPage` values are literals whose
    bound proofs are checked once, at definition.
  - `BitVec` rows use `BitVec.ofNat W X`, whose cost is `construct_bitvec` (about 40 µs).
- **Forms.**
  - `shift` is `PackedNat.slice` / `setSlice`, the API. `shift_raw` inlines
    `Nat.land (Nat.shiftRight X off) 255`.
  - `div_pow2` is `X / 2 ^ off % 2 ^ w`, `div_pow256` is `X / 256 ^ i % 256`, and `div_lit` divides
    by a precomputed literal. All three use the `Nat` primitives by name.
  - `div_inst` is the same with `/`, `^`, `%` notation, which unfolds instances.
  - `api_getByte` is `PackedNat.byte` (a `UInt8`). `base256_digit` / `base256_setDigit` are the
    existing `Base256` operations.
  - `bitvec` uses `BitVec.extractLsb'` for reads. For updates it uses `&&&`, `~~~` and `<<<`.
  - `arith_divmod` is the splice `X % 2^off + 2^off * (b + 2^8 * (X / 2^(off+8)))`, the right-hand
    side of `PackedNat.setSlice_eq`.
  - `treeL` reads or updates the tree.
  - `scan64` xors all `W / 64` 64-bit lanes:
    - `shift_walk` consumes `X` by `>>> 64`;
    - `indexed_*` reads lane `k` from the whole `X`;
    - `treeL_walk` walks each leaf.
    - `loop_overhead` runs the same recursion with no big-number work.
- **Repetition.** Five Lean processes per width, each running every case seven times
  back-to-back, give 35 samples per cell. The case order is shuffled per process with a fixed
  seed. Cells are medians. The control's interquartile range is about ±6 µs, so differences
  under about 10 µs are noise.
- **Cap.** 600 s wall per process. No process came near it: the slowest, at 65536 bits, took
  5.2 s. No case was capped.

## Reproduce

```sh
lake build Silmaril.Prelude.PackedNat.Sector.Thms Silmaril.Prelude.PackedNat.Named.Thms
python3 -I benchmarks/packed-nat/bench.py --runs 5 --reps 7 --raw raw.tsv > summary.tsv
python3 -I benchmarks/packed-nat/summarize.py raw.tsv > tables.md
```

`--widths`, `--only REGEX` and `--cap-s` narrow a run.

## Provenance

- **Data.** [`raw-2026-12-02.tsv`](raw-2026-12-02.tsv) holds every sample: one line per width,
  process and case, with the seven per-check times in µs. The tables below are
  `summarize.py` of that file.
- **Toolchain.** Lean `4.37.0-nightly-2026-11-05` (commit `67dafde474fb`), `x86_64-unknown-linux-gnu`,
  release build.
- **Platform.** An 18-core Linux sandbox under gVisor, kernel `4.19.0-gvisor`; the CPU model is not
  reported. Python 3.13.5.
- **Commit.** Run on 2026-12-02 against this branch's library code. Later commits changed only
  documentation and the raw-file format.
- **The 65536-bit column (8 KiB) is an experiment.** It is a one-off, not a supported size;
  `PackedNat` has no name for it.

## Results (median µs per check, minus `control`)

Rows are grouped by workload; `–` means the case does not apply at that width (a split needs
leaves smaller than the width; `repo_*` rows exist only at 4096, 8192 and 32768 bits).

| width (bits) | 128 | 256 | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | 32768 | 65536 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| control (µs, absolute) | 109 | 106 | 108 | 109 | 109 | 112 | 111 | 110 | 115 | 112 |
| samples per cell | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 |
| **byte_hi** | | | | | | | | | | |
| api_getByte | 56 | 68 | 60 | 56 | 55 | 53 | 54 | 63 | 52 | 60 |
| base256_digit | 72 | 74 | 70 | 65 | 69 | 67 | 67 | 65 | 62 | 76 |
| bitvec | 85 | 88 | 88 | 90 | 80 | 84 | 80 | 83 | 86 | 95 |
| div_inst | 87 | 92 | 93 | 88 | 88 | 85 | 87 | 92 | 86 | 93 |
| div_lit | 24 | 24 | 20 | 21 | 17 | 16 | 16 | 20 | 15 | 26 |
| div_pow2 | 27 | 31 | 31 | 30 | 28 | 26 | 27 | 27 | 23 | 28 |
| div_pow256 | 30 | 27 | 25 | 21 | 22 | 25 | 21 | 20 | 18 | 21 |
| shift | 27 | 28 | 26 | 26 | 23 | 21 | 18 | 24 | 19 | 19 |
| shift_raw | 26 | 26 | 22 | 23 | 22 | 16 | 17 | 18 | 17 | 18 |
| tree4096 | – | – | – | – | – | – | 82 | 103 | 123 | 148 |
| tree512 | – | – | – | 89 | 106 | 123 | 142 | 162 | 177 | 203 |
| **byte_lo** | | | | | | | | | | |
| api_getByte | 64 | 62 | 57 | 62 | 57 | 59 | 50 | 61 | 50 | 60 |
| base256_digit | 69 | 74 | 70 | 66 | 61 | 67 | 60 | 75 | 64 | 78 |
| bitvec | 83 | 85 | 78 | 88 | 84 | 78 | 78 | 83 | 77 | 91 |
| div_inst | 93 | 90 | 90 | 91 | 88 | 88 | 83 | 89 | 87 | 99 |
| div_lit | 16 | 22 | 18 | 20 | 16 | 15 | 12 | 15 | 16 | 23 |
| div_pow2 | 27 | 31 | 31 | 26 | 25 | 25 | 27 | 34 | 31 | 33 |
| div_pow256 | 23 | 27 | 25 | 24 | 25 | 20 | 19 | 21 | 21 | 28 |
| shift | 28 | 26 | 21 | 23 | 20 | 17 | 21 | 21 | 18 | 18 |
| shift_raw | 25 | 25 | 25 | 23 | 22 | 22 | 18 | 21 | 22 | 21 |
| tree4096 | – | – | – | – | – | – | 81 | 104 | 122 | 150 |
| tree512 | – | – | – | 84 | 105 | 126 | 142 | 160 | 171 | 196 |
| **byte_mid** | | | | | | | | | | |
| api_getByte | 52 | 64 | 66 | 61 | 58 | 59 | 54 | 57 | 53 | 56 |
| base256_digit | 69 | 75 | 69 | 70 | 70 | 70 | 69 | 75 | 91 | 150 |
| bitvec | 87 | 89 | 89 | 84 | 85 | 79 | 79 | 85 | 80 | 89 |
| div_inst | 92 | 95 | 89 | 93 | 91 | 86 | 83 | 97 | 112 | 169 |
| div_lit | 23 | 25 | 26 | 23 | 20 | 17 | 19 | 31 | 44 | 93 |
| div_pow2 | 28 | 33 | 26 | 30 | 27 | 27 | 24 | 32 | 49 | 104 |
| div_pow256 | 24 | 30 | 25 | 25 | 26 | 22 | 23 | 27 | 45 | 99 |
| shift | 24 | 26 | 28 | 26 | 23 | 18 | 19 | 26 | 23 | 26 |
| shift_raw | 25 | 25 | 25 | 25 | 24 | 19 | 22 | 23 | 16 | 25 |
| tree4096 | – | – | – | – | – | – | 82 | 107 | 122 | 139 |
| tree512 | – | – | – | 81 | 105 | 130 | 140 | 159 | 174 | 207 |
| **construct_bitvec** | | | | | | | | | | |
| construct_bitvec | 43 | 42 | 45 | 41 | 44 | 33 | 41 | 42 | 38 | 41 |
| **construct_packed** | | | | | | | | | | |
| construct_packed | 16 | 20 | 19 | 15 | 14 | 15 | 11 | 16 | 10 | 19 |
| **demote** | | | | | | | | | | |
| tree4096 | – | – | – | – | – | – | 66 | 120 | 208 | 412 |
| tree512 | – | – | – | 68 | 123 | 210 | 394 | 756 | 1490 | 3003 |
| **eq_only** | | | | | | | | | | |
| eq_only | -5 | -1 | -4 | -6 | -6 | -2 | -10 | -4 | -8 | -8 |
| **promote** | | | | | | | | | | |
| tree4096 | – | – | – | – | – | – | 166 | 309 | 558 | 1018 |
| tree4096_eq_only | – | – | – | – | – | – | 89 | 183 | 351 | 689 |
| tree512 | – | – | – | 169 | 316 | 556 | 1007 | 1891 | 3723 | 7253 |
| tree512_eq_only | – | – | – | 92 | 187 | 344 | 676 | 1314 | 2598 | 5137 |
| **repo_byte_hi** | | | | | | | | | | |
| packed | – | – | – | – | – | 64 | 63 | – | 61 | – |
| split_Blake3Page | – | – | – | – | – | – | 143 | – | – | – |
| split_ChunkPage | – | – | – | – | – | – | – | – | 185 | – |
| split_Sector | – | – | – | – | – | 107 | – | – | – | – |
| **repo_byte_lo** | | | | | | | | | | |
| packed | – | – | – | – | – | 65 | 67 | – | 63 | – |
| split_Blake3Page | – | – | – | – | – | – | 140 | – | – | – |
| split_ChunkPage | – | – | – | – | – | – | – | – | 173 | – |
| split_Sector | – | – | – | – | – | 120 | – | – | – | – |
| **repo_byte_mid** | | | | | | | | | | |
| packed | – | – | – | – | – | 65 | 63 | – | 59 | – |
| split_Blake3Page | – | – | – | – | – | – | 146 | – | – | – |
| split_ChunkPage | – | – | – | – | – | – | – | – | 181 | – |
| split_Sector | – | – | – | – | – | 114 | – | – | – | – |
| **repo_chunk2** | | | | | | | | | | |
| packed | – | – | – | – | – | – | – | – | 46 | – |
| split_ChunkPage | – | – | – | – | – | – | – | – | 138 | – |
| **repo_set_mid** | | | | | | | | | | |
| packed | – | – | – | – | – | 164 | 158 | – | 164 | – |
| split_Blake3Page | – | – | – | – | – | – | 409 | – | – | – |
| split_ChunkPage | – | – | – | – | – | – | – | – | 988 | – |
| split_Sector | – | – | – | – | – | 250 | – | – | – | – |
| **scan64** | | | | | | | | | | |
| indexed_bitvec | 162 | 203 | 300 | 471 | 795 | 1462 | 2847 | 5739 | 11850 | 29562 |
| indexed_div | 80 | 113 | 162 | 268 | 454 | 887 | 1810 | 4447 | 16624 | 72421 |
| indexed_shift | 82 | 118 | 164 | 274 | 452 | 838 | 1587 | 3184 | 6499 | 17077 |
| loop_overhead | 65 | 80 | 118 | 186 | 329 | 600 | 1148 | 2256 | 4532 | 9179 |
| shift_walk | 72 | 94 | 149 | 235 | 386 | 734 | 1417 | 2795 | 5733 | 12388 |
| tree4096_walk | – | – | – | – | – | – | 1278 | 2311 | 4392 | 8540 |
| tree512_walk | – | – | – | 273 | 458 | 813 | 1528 | 2903 | 5722 | 11436 |
| **set_hi** | | | | | | | | | | |
| arith_divmod | 52 | 57 | 53 | 53 | 54 | 45 | 50 | 52 | 50 | 62 |
| base256_setDigit | 103 | 103 | 103 | 109 | 105 | 103 | 99 | 103 | 101 | 117 |
| bitvec | 230 | 238 | 239 | 235 | 240 | 239 | 235 | 234 | 236 | 249 |
| tree4096 | – | – | – | – | – | – | 185 | 312 | 513 | 873 |
| tree512 | – | – | – | 193 | 310 | 513 | 874 | 1544 | 2865 | 5491 |
| xor_shift | 27 | 28 | 32 | 29 | 28 | 26 | 24 | 26 | 22 | 33 |
| **set_lo** | | | | | | | | | | |
| arith_divmod | 52 | 57 | 61 | 49 | 55 | 50 | 53 | 53 | 53 | 65 |
| base256_setDigit | 105 | 107 | 112 | 107 | 104 | 106 | 101 | 110 | 100 | 119 |
| bitvec | 235 | 244 | 237 | 238 | 232 | 224 | 246 | 236 | 230 | 239 |
| tree4096 | – | – | – | – | – | – | 174 | 316 | 510 | 874 |
| tree512 | – | – | – | 183 | 322 | 513 | 869 | 1540 | 2860 | 5532 |
| xor_shift | 28 | 26 | 26 | 26 | 23 | 22 | 17 | 21 | 18 | 30 |
| **set_mid** | | | | | | | | | | |
| arith_divmod | 54 | 57 | 56 | 55 | 54 | 54 | 57 | 68 | 94 | 183 |
| base256_setDigit | 107 | 112 | 109 | 110 | 107 | 108 | 108 | 123 | 157 | 241 |
| bitvec | 245 | 236 | 235 | 234 | 232 | 235 | 232 | 241 | 237 | 246 |
| tree4096 | – | – | – | – | – | – | 183 | 318 | 522 | 882 |
| tree512 | – | – | – | 192 | 318 | 518 | 863 | 1544 | 2896 | 5477 |
| xor_shift | 23 | 31 | 31 | 30 | 28 | 24 | 30 | 28 | 27 | 37 |
| **setget_mid** | | | | | | | | | | |
| tree4096 | – | – | – | – | – | – | 147 | 206 | 241 | 290 |
| tree512 | – | – | – | 156 | 221 | 240 | 292 | 337 | 376 | 419 |
| xor_shift | 35 | 40 | 39 | 40 | 37 | 31 | 34 | 38 | 30 | 38 |
| **setlane64_mid** | | | | | | | | | | |
| arith_divmod | 53 | 57 | 55 | 55 | 54 | 51 | 57 | 69 | 92 | 188 |
| xor_shift | 25 | 34 | 32 | 29 | 30 | 26 | 22 | 31 | 31 | 29 |
| **slice61_mid** | | | | | | | | | | |
| bitvec | 82 | 86 | 86 | 81 | 83 | 80 | 83 | 85 | 79 | 84 |
| div_pow2 | 36 | 35 | 35 | 35 | 31 | 27 | 29 | 34 | 53 | 103 |
| shift | 26 | 29 | 21 | 26 | 23 | 22 | 22 | 30 | 23 | 24 |

## Splitting and joining halves (second run)

A second run, with the same method, 35 samples per cell and the same data, times the split of a
`W`-bit number into two `W/2`-bit halves and the join back:

```sh
python3 -I benchmarks/packed-nat/bench.py --runs 5 --reps 7 \
  --only "split_lo|split_hi|join_halves" --raw raw-split.tsv > summary-split.tsv
```

The raw samples are in [`raw-split-2026-12-02.tsv`](raw-split-2026-12-02.tsv). Rows:

- **Low half.** `mask` is `Nat.land X (PackedNat.mask h)`; `mask_lit` uses a precomputed
  mask numeral. `mod_pow2` is `Nat.mod X (Nat.pow 2 h)`, `mod_lit` uses a precomputed `2 ^ h`
  numeral, and `mod_inst` is `X % 2 ^ h`.
- **High half.** `shift` is `Nat.shiftRight X h`. `div_*` are the same three division forms.
- **Join.** `lor_shift` is `Nat.lor LO (Nat.shiftLeft HI h)`. `add_mul_*` is
  `LO + 2 ^ h * HI` in the same three forms.
- **API.** `api_low`, `api_high` and `api_join` are `PackedNat.low`, `high` and `join` on
  structure values (including projections and the bound's structure).

Median µs per check, minus `control`:

| width (bits) | 128 | 256 | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | 32768 | 65536 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| control (µs, absolute) | 112 | 111 | 114 | 110 | 111 | 111 | 112 | 110 | 112 | 114 |
| samples per cell | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 |
| **join_halves** | | | | | | | | | | |
| add_mul_inst | 83 | 87 | 83 | 87 | 86 | 90 | 92 | 96 | 106 | 142 |
| add_mul_lit | 5 | 6 | 4 | 7 | 7 | 7 | 9 | 17 | 25 | 58 |
| add_mul_pow2 | 21 | 26 | 20 | 22 | 23 | 25 | 28 | 36 | 43 | 77 |
| api_join | 38 | 39 | 36 | 38 | 37 | 39 | 38 | 40 | 39 | 43 |
| lor_shift | 18 | 18 | 11 | 22 | 15 | 18 | 20 | 20 | 20 | 25 |
| **split_hi** | | | | | | | | | | |
| api_high | 35 | 33 | 33 | 38 | 38 | 36 | 35 | 42 | 34 | 44 |
| div_inst | 60 | 65 | 62 | 70 | 66 | 68 | 70 | 76 | 93 | 138 |
| div_lit | 1 | 1 | -2 | 0 | 2 | 2 | 2 | 7 | 26 | 80 |
| div_pow2 | 18 | 21 | 17 | 19 | 18 | 16 | 19 | 31 | 44 | 90 |
| shift | 13 | 9 | 9 | 10 | 9 | 10 | 11 | 15 | 9 | 8 |
| **split_lo** | | | | | | | | | | |
| api_low | 44 | 43 | 45 | 42 | 41 | 41 | 41 | 42 | 40 | 45 |
| mask | 14 | 15 | 11 | 14 | 13 | 14 | 16 | 18 | 17 | 18 |
| mask_lit | -0 | 6 | -2 | 2 | -1 | -1 | -3 | 3 | 0 | 3 |
| mod_inst | 67 | 69 | 62 | 65 | 63 | 65 | 68 | 79 | 69 | 74 |
| mod_lit | 0 | 3 | -3 | 2 | 1 | 0 | 2 | 4 | 4 | 5 |
| mod_pow2 | 18 | 20 | 15 | 21 | 17 | 22 | 22 | 25 | 21 | 24 |

What it shows:
- **High half.** The constant right shift costs 8–15 µs at every width. Division by `2 ^ h`
  ties with it up to 8 Kbit when the divisor is a numeral, then grows: 26 µs at 32 Kbit and
  80 µs at 64 Kbit. When the kernel also computes the power, it costs 18–90 µs. So the shift
  wins from about 16 Kbit, and always when the power must be computed.
- **Low half.** The mask and the remainder by a power of two cost the same. Both are at the
  noise floor once the mask or the power is a numeral. Computing it (`PackedNat.mask`,
  `Nat.pow`) adds 10–25 µs at any width.
- **Join.** `lor`/`shiftLeft` stays at 11–25 µs. `LO + 2 ^ h * HI` grows from 8 Kbit: 58 µs at
  64 Kbit with a numeral power, 77 µs when the power is computed.
- **Overheads.** Notation forms (`%`, `/`, `^`, `+`, `*`) add 60–90 µs of instance unfolding at
  every width. The structure API (`low`, `high`, `join`) adds a flat 20–30 µs over the raw shift
  forms.
- **Where this leaves `Packed8192.toSectors`.** It is `low`/`high` (mask, constant shift); its
  division views are the theorems `Packed8192.toSectors_val` and `PackedNat.val_low`/`val_high`.

## The public named API (third run)

A third run, with the same method and 35 samples per cell, times the public operations exactly as
a consumer writes them, on the named types `Packed128` … `Packed32768`. It covers the named halves
from `Silmaril.Prelude.PackedNat.Named`, `getByte`/`setByte` by dot notation (with a `UInt8`
value and a `Fin` index), and the byte-list encoding.

```sh
python3 -I benchmarks/packed-nat/bench.py --widths 128,256,512,1024,2048,4096,8192,16384,32768 \
  --runs 5 --reps 7 --only "named_" --raw raw-named.tsv > summary-named.tsv
```

The raw samples are in [`raw-named-2026-12-02.tsv`](raw-named-2026-12-02.tsv).

| width (bits) | 128 | 256 | 512 | 1024 | 2048 | 4096 | 8192 | 16384 | 32768 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| control (µs, absolute) | 109 | 115 | 114 | 111 | 108 | 114 | 112 | 110 | 110 |
| samples per cell | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 | 35 |
| **named_bytes** | | | | | | | | | |
| ofListLE?_roundtrip | 1371 | 2273 | 4088 | 7894 | 16017 | 32841 | 78012 | 182395 | 427976 |
| toListLE_leVal | 841 | 1514 | 2877 | 5659 | 11397 | 22626 | 52159 | 124097 | 290016 |
| **named_getByte_mid** | | | | | | | | | |
| api | 59 | 60 | 59 | 61 | 67 | 60 | 59 | 63 | 64 |
| **named_highHalf** | | | | | | | | | |
| api | 14 | 7 | 9 | 13 | 20 | 9 | 11 | 21 | 22 |
| **named_lowHalf** | | | | | | | | | |
| api | 18 | 13 | 17 | 23 | 20 | 14 | 23 | 22 | 25 |
| **named_ofHalves** | | | | | | | | | |
| api | 24 | 20 | 21 | 26 | 31 | 20 | 23 | 33 | 27 |
| **named_setByte_mid** | | | | | | | | | |
| api | 157 | 151 | 156 | 167 | 165 | 168 | 165 | 166 | 172 |

What it shows:
- **Halves.** `lowHalf`, `highHalf` and `ofHalves` cost 7–33 µs at every named width. That is
  the cost of the shift forms: the named layer adds nothing measurable.
- **Byte reads and writes.** `getByte` costs about 60 µs and `setByte` about 160 µs at every
  width, against 20–35 µs for the `Nat`-level `slice`/`setSlice` in the first table. The
  difference is the `UInt8` and `Fin` unfolding, not the width. Kernel-heavy code that touches
  many bytes should stay with `slice`/`setSlice` and convert once.
- **Byte lists.** `toListLE` costs the kernel 50–110 µs per byte: 0.8 ms for 16 bytes and
  290 ms for 4096 bytes, with `leVal` back. The checked round trip `ofListLE? x.toListLE = some x`
  costs 1.4 ms to 430 ms. Keep values as numbers in kernel proofs, and use byte lists for
  specifications and I/O.

## What the numbers say

**Single reads and updates: shifts are flat, and division starts to cost from 16 Kbit.**
- `slice`/`setSlice` cost 20–35 µs net at every width from 128 bits to 64 Kbit. That is within
  noise of the cheapest possible check; the kernel's per-check overhead dominates, not GMP.
- Division forms match them up to 8 Kbit, and at the low and high byte even at 64 Kbit: there the
  quotient or the divisor is small.
- At a mid offset, division grows with the width:

  | operation | 16 Kbit | 32 Kbit | 64 Kbit | shift form |
  |---|---:|---:|---:|---:|
  | byte read | 27–32 µs | 44–49 µs | 93–104 µs | about 25 µs |
  | update (`arith_divmod`) | 68 µs | 94 µs | 183 µs | `xor_shift` 27–37 µs |
  | 64-bit lane update | 69 µs | 92 µs | 188 µs | `xor_shift` 22–31 µs |

- So **shifts win at mid offsets from about 16 Kbit (2 KiB)**, by about 2× at 32 Kbit (4 KiB) and
  4–6× at 64 Kbit (8 KiB). Below that the two forms tie.
- The division-form splice (`arith_divmod`) costs about 2× the xor update at every width,
  because it runs more big-number operations.

**Instances and `BitVec` cost more than the arithmetic below 32 Kbit.**
- `div_inst` (notation), `Base256.digit` and `BitVec.extractLsb'` cost 60–95 µs where the
  primitive forms cost 20–30 µs. That extra 40–70 µs is unfolding: `HDiv`, `HPow`, `UInt8.ofNat`,
  `BitVec.ofNat` and `Fin`.
- `PackedNat.byte`/`getByte` (`api_getByte`) costs 50–68 µs. Its `UInt8` result adds about 30 µs
  of `UInt8.ofNat` unfolding to the 20–25 µs `slice`. Kernel-heavy code should keep `Nat` slices
  (`slice`, `getSlice`, `getLane`) and convert to `UInt8` once.
- A `BitVec` byte update costs about 235 µs at every width, eight times the xor update.
- This is why `PackedNat`'s operations call the `Nat` primitives by name. It is also why
  `PackedNat` is a structure over `Nat`, not `BitVec`; `toBitVec`/`ofBitVec` convert at no cost.

**Splitting does not help single accesses.**
- Recursive trees of 512- or 4096-bit leaves cost 80–210 µs per byte read; each tree level adds
  about 20 µs of kernel recursion.
- They cost 170–5530 µs per update checked in full, since the comparison walks every leaf. An
  update that only reads its byte back (`setget_mid`) costs 146–419 µs, against 30–40 µs for one
  number.
- The repository's fixed split types sit in between. Against the same width as one `PackedNat`
  (59–67 µs including `UInt8`/`Fin` unfolding):

  | type | byte read | byte update |
  |---|---:|---:|
  | `Sector` (4096 bits) | 107–120 µs | 250 µs |
  | `Blake3Page` (8192 bits) | 140–146 µs | 409 µs |
  | `ChunkPage` (32768 bits) | 173–185 µs | 988 µs |
  | `PackedNat` at the same width | 59–67 µs | 158–164 µs |

- Taking chunk 2 of a `ChunkPage` as a number costs 138 µs. As lane 2 of a `Packed32768` it
  costs 46 µs.

**Splitting helps whole scans, and its advantage grows with width up to 8 KiB.**
- A full 64-bit-lane scan is dominated by the kernel's recursion: about 9 µs per step
  (`loop_overhead`).
- Net of that, the big-number part of a scan is:

  | width | `shift_walk` | `indexed_shift` | `indexed_div` | `indexed_bitvec` | `tree4096_walk` | `tree512_walk` |
  |---|---:|---:|---:|---:|---:|---:|
  | 8 Kbit | 268 µs | 438 µs | 662 µs | 1698 µs | 130 µs | 380 µs |
  | 32 Kbit | 1.2 ms | 2.0 ms | 12.1 ms | 7.3 ms | ≈ 0 | 1.2 ms |
  | 64 Kbit | 3.2 ms | 7.9 ms | 63 ms | 20 ms | ≈ 0 | 2.3 ms |

- Consuming one number by shifts is quadratic in the width; reading 4096-bit leaves is not.
  - So the 4096-bit tree's whole scan beats the single-number shift walk by 9 % at 8 Kbit,
    17 % at 16 Kbit, 23 % at 32 Kbit and 31 % at 64 Kbit.
  - Promoting one number to that tree costs 77–329 µs net of the comparison (8 to 64 Kbit), so
    one scan repays it.
- 512-bit leaves are too small: more levels and more nodes, and promotion costs 0.3–2.1 ms
  between 8 and 64 Kbit.
- Indexed division is the worst form for scans: quadratic with a large constant, 63 ms at
  64 Kbit.

**Is there a crossover by 4 KiB, or diminishing returns?**
- For single reads and updates there is nothing to diminish. Shift forms on one number stay
  at the noise floor through 8 KiB, so splitting never pays for access. Only division forms
  start to grow, at 2 KiB.
- For whole scans, the gain from 4096-bit splitting keeps growing through 8 KiB; it does not
  level off by 4 KiB. In absolute terms it is small next to the recursion: 1.3 ms of 5.7 ms at
  4 KiB.
- These are measurements on one machine and one toolchain, for these workloads, up to 64 Kbit.
  They are not a general crossover rule.

## Caveats

- One sandbox, shared and virtualized, and one toolchain. The 35 samples of a cell come from
  five processes on the same host on the same day.
- Kernel time only. The elaborator (`decide` without `+kernel`, `whnf`) has its own
  `exponentiation.threshold` limits and costs, and compiled code behaves differently. Neither is
  measured.
- The tree rows use a generic recursive tree defined in `bench.py`. A fixed-arity structure
  (as `ChunkPage`) avoids recursion and is measured separately in the `repo_*` rows.
- Full-result comparison (`T.beq`, `decide (a = b)`) is part of every update row. It is cheap
  for one number (one GMP comparison) and linear in leaves for trees; `promote/*_eq_only` gives
  that cost for trees.
