# BLAKE3 kernel hot path: full chunks and chaining-value trees

This study asks how fast the Lean kernel can check BLAKE3 for full 1024-byte chunks held as
`Nat`s, and for trees over precomputed chaining values (CVs). The baseline is the proved SWAR
backend of #6961 (`Silmaril.Crypto.Blake3.Swar`: `compressNat`, `chunkOutputNat`, `parentNat`).

The result is the proved module `Silmaril.Crypto.Blake3.Wide`. It runs **independent**
compressions side by side in lane-major wide rows: the same block of many chunks, and the parents
of one tree level. It does not remove the dependent work. A chunk is still 16 chained block
compressions, and a tree still has one dependent parent level per height. Each of those steps
becomes one wide compression whose cost barely depends on the width up to 16 instances.

Everything else in `Candidates.lean` is **benchmark-only and unproved**. Each candidate is still
checked by the kernel against the independent Python reference on every run, so a wrong candidate
fails instead of reporting a time.

## `compress1024`: one full 1024-byte chunk (proved, about 2.0×)

`Silmaril.Crypto.Blake3.Chunk1024.compress1024 root chunk v` computes one full chunk.

**Arguments.**
* `v`: the chunk as a packed little-endian `Nat`; byte `i` is `v / 256^i % 256`.
* `chunk`: the explicit chunk counter.
* `root = false`: the chunk's chaining value.
* `root = true`: the root output of a one-chunk input. Blocks 0–14 use counter `chunk`; the last
  block uses counter 0 and ROOT, exactly as `Swar.chunkOutputNat true` does. For a real one-chunk
  hash the counter is 0.

**Theorems** (all inputs; axioms `propext`, `Classical.choice`, `Quot.sound`):

| Theorem | Statement |
|---|---|
| `compress1024_eq` | `compress1024 root chunk v = Swar.chunkOutputNat root chunk 1024 v` |
| `compress1024_unpack` | equals `(chunkOutput compress32 root ⟨chunk, unpack 1024 v⟩).toO256.toNat`: the bytes of the packed `Nat` |
| `compress1024_leVal` | for any `bytes` with `bytes.length = 1024`, `compress1024 root chunk (leVal bytes)` is the specification on those bytes |
| `hashSwar_eq_compress1024`, `hash_compress1024` | for a 1024-byte input, `hash? (some ∘ compress32) bytes` is the digest of `compress1024 true 0 (leVal bytes)` |

**Proof structure.** The inlined round is definitionally the proved wide round at width 1
(`Wide.stepW_eq`), so the proof reuses that theorem. The sixteen blocks follow the specification
chain and meet #6961's `chunkOutputNat` on both the CV and the ROOT path.

**Kernel tests** (`Chunk1024/Tests.lean`):
* the official 1024-byte digest (`42214739f095a406…`);
* a CV with counter 5;
* a counter above 2^32 against the library;
* ROOT ≠ CV for the same chunk.

**Measurement.** `bench1024.py`, raw output [`results-1024-2026-12-02.tsv`](results-1024-2026-12-02.tsv),
commit `10d04e3aba`:
* both backends run in the same `lean` process, with the same input and expected value from the
  Python reference;
* 4 repetitions in alternating order, each with 10 kernel checks per case.

| Case | #6961 `chunkOutputNat` (pooled median) | `compress1024` | Ratio (per-repetition range) |
|---|---:|---:|---:|
| pattern, CV, counter 5 | 20.58 ms | 10.38 ms | 1.98× (1.98–1.99) |
| pattern, CV, counter 2^32 + 0x23456789 | 20.53 ms | 10.41 ms | 1.97× (1.98–1.99) |
| pattern, singleton ROOT, counter 0 | 20.39 ms | 10.33 ms | 1.97× (1.94–2.12) |
| random, CV, counter 5 | 20.62 ms | 10.34 ms | 1.99× (1.97–2.04) |
| random, CV, counter 2^32 + 0x23456789 | 20.58 ms | 10.38 ms | 1.98× (1.97–2.01) |
| random, singleton ROOT, counter 0 | 20.53 ms | 10.35 ms | 1.98× (1.97–2.07) |

* Heartbeats fall from 208k to 113k.
* Two earlier full runs on the uncommitted tree gave 1.96–2.04× and 1.96–1.98×
  (per repetition 1.94–2.26×).
* The old single sample of the baseline was 20.8 ms; now it is 20.3–20.6 ms.

**Where the time went.** `variants1024.py` with `Variants1024.lean`, raw output
[`results-variants1024-2026-12-02.tsv`](results-variants1024-2026-12-02.tsv); median of the
per-case medians:

| Variant | ms |
|---|---:|
| #6961 library | 20.9 |
| proved generic `Wide.tree` at width 1 | 17.9 |
| `Wide.stepW` with literal width-1 constants (`B`) | 18.1 |
| no `Msg` structure: the 16 words passed in permuted order to each round (`C`, `D`) | 13.5 |
| one definition per round, both `G`s inlined (`E`) | 11.5 |
| gathers and lane rotations inlined too (`G1` = `compress1024`) | 10.1 |
| two rounds per definition (`G2`) / continuation passing (`G3`) | 11.3 / 11.1 |
| `G1` with continuation passing (`G4`, unproved) | 9.85 |

* The 16 dependent block compressions remain; the gain is removing kernel overhead around the
  roughly 800 `Nat` operations of each block.
* In the variant run itself, `G1` (10.1 ms) and `G4` (9.85 ms) differ by about 3%, under this
  study's 10% noise bar, so `G4` was not adopted.

## The whole chunk as one bounded 8192-bit number (`Packed8192`), and block extraction (proved)

**Wiring to the canonical API.** The one-number input uses `main`'s canonical `Packed8192`
(`Silmaril.PackedNat 8192`, owned by the `PackedNat` task); no local alias is added.

**Entry points and proofs** (all inputs; axioms `propext`, `Classical.choice`, `Quot.sound`):
* `compress1024Packed root chunk c` is `compress1024` on `c.val`. Block `t` is `val >>> 512 t`,
  a constant right shift. No mask is needed, because compression reads only words 0–15 of each
  block (`chunk16_congr`).
* `compress1024Packed_spec`: the full-chunk spec on `c.toListLE`.
* `compress1024Packed_toPacked` (two-sector page, `Blake3Page.toPacked`), `_eq_words` and
  `_eq_lines`: same bytes give the same output (CV or ROOT, any counter).
* `compress1024Div`: the same chunk with blocks `v / 2 ^ (512 t) % 2 ^ 512`, the arithmetic form
  for symbolic reasoning. `compress1024Div_eq` proves it equal to `compress1024`.
* `block_shiftRight_eq` (`v >>> 512 t = v / 2 ^ (512 t)`) and `block_slice_eq` (the masked slice
  is `/` then `%`, via `PackedNat.slice_eq`) relate shifts to the arithmetic form.

**Measurement.** Commit `73a99fbaec`, `bench1024.py`, two runs:
[`results-four-a-2026-12-02.tsv`](results-four-a-2026-12-02.tsv) and
[`results-four-b-2026-12-02.tsv`](results-four-b-2026-12-02.tsv).
* Each is 4 interleaved repetitions × 10 checks × 6 cases, with the same vectors as above.
* Medians are over cases; speedups are pooled ratios to #6961 (20.9–22.6 ms), over both runs.

| Input / extraction | Form | ms | Speedup |
|---|---|---:|---:|
| one `Packed8192` (`compress1024Packed`) | constant | 10.39–11.36 | 1.93–2.06× |
| one `Packed8192` literal (range proof re-checked) | literal | 10.58–11.47 | 1.90–2.11× |
| one `Nat` (`compress1024`) | constant | 10.39–10.88 | 1.99–2.11× |
| `Blake3Page` (two sectors) | constant | 10.40–10.82 | 1.98–2.11× |
| 16 `CacheLine`s | constant | 10.45–10.90 | 1.97–2.10× |
| `Vector O256 32` | constant | 11.27–11.68 | 1.82–1.98× |
| blocks by `/` and `%` (`compress1024Div`) | constant `Nat` | 10.62–11.36 | 1.91–2.10× |
| blocks by shift then mask (`PackedNat.slice`) | literal `Nat` | 10.38–10.95 | 1.98–2.16× |
| blocks by `/` only | literal `Nat` | 10.71–11.29 | 1.93–2.05× |
| blocks by peeling (`r >>> 512` chain) | literal `Nat` | 10.45–10.80 | 1.94–2.11× |
| blocks by balanced split (4096 → … → 512) | literal `Nat` | 10.40–10.86 | 1.95–2.09× |
| blocks by `/` and `%` with literal numeral divisors | literal `Nat` | 15.71–16.47 | 1.27–1.40× |

| Construction inside the check | ms | Cost |
|---|---:|---:|
| `Packed8192` from a page (`Blake3Page.toPacked`) | 10.67–11.15 | ≈ 0.3 ms |
| `Packed8192` from a 1024-byte `List UInt8` (`ofListLEWrap`) | 40.2–44.0 | ≈ 30 ms |
| `Nat` from a 1024-byte `List UInt8` (`leVal`) | 39.9–44.9 | ≈ 30 ms |

**Shifts vs `/` and `%`, controlled.** `extract_micro.py`, raw output
[`results-extract-2026-12-02.tsv`](results-extract-2026-12-02.tsv). It extracts the sixteen blocks
of 200 fresh 8192-bit numbers (3200 extractions per check); per-extraction cost is net of the
loop:

| Form | µs per extraction |
|---|---:|
| `Nat.shiftRight w (512 t)` | 1.03 |
| shift then `land` mask (`PackedNat.slice`) | 1.61 |
| shift then `% 2 ^ 512` | 3.88 |
| `w / 2 ^ (512 t)` | 4.70 |
| `w / 2 ^ (512 t) % 2 ^ 512` | 7.44 |
| `Nat.div` by a literal numeral | 2.98 |
| `Nat.div`, `Nat.mod` by literal numerals | 4.24 |

**Reading.**
* **Shifts are cheapest.** A constant shift is 3–7× cheaper than the `/` and `%` forms.
* **But extraction is not the bottleneck.** Sixteen extractions per chunk cost at most about
  0.12 ms, so every extraction form is within noise of the others in the full chunk.
* **One anomaly, not explained.** With literal numeral divisors written into the definition body,
  the chunk is 5 ms slower. The per-operation cost (4 µs × 16) does not account for that, and the
  `2 ^ k` form does not show it; avoid it.
* **The one-`Packed8192` input** costs the same as the other already-packed inputs, about 2.0×
  faster than #6961.
* **Byte lists** cost about 30 ms to convert, more than the hash.

## Split one `Packed8192` into two sectors, and concatenate (proved)

**Canonical bridge.** This reuses `main`'s `Packed8192.toSectors` and `Packed8192.ofSectors`
from the `PackedNat` topic:
* the low sector is `val &&& mask 4096`;
* the high sector is `val >>> 4096`, with no mask;
* concatenation is `lo ||| hi <<< 4096`.

Their inverse, zero and byte-order laws are proved there.

**Entry point and theorems** (all inputs):
* `compress1024Split root chunk c` is `compress1024Sectors` on `c.toSectors`.
* `compress1024Split_eq`: it equals `compress1024Packed`.
* `compress1024Packed_ofSectors`: the concatenated chunk hashes like its two sectors.
* `toListLE_eq_toSectors`: the bytes of `c` are the low sector's 512 bytes, then the high
  sector's (from `PackedNat.toListLE_join`).
* `compress1024Split_spec`: the full-chunk spec on those bytes.
* Kernel tests: the official digest through the split; split, then concatenate, is the identity.

**Measurement.** `bench1024.py` at `0380058a14`, two runs
([`results-split-a-2026-12-02.tsv`](results-split-a-2026-12-02.tsv),
[`results-split-b-2026-12-02.tsv`](results-split-b-2026-12-02.tsv)), pinned to cores 0–3. Each is
4 interleaved repetitions × 10 checks × the same 6 cases. Figures are medians over cases and
repetitions, in ms:

| Input | Run a | Run b |
|---|---:|---:|
| #6961 `chunkOutputNat` | 22.21 | 21.33 |
| one `Packed8192`, direct shifts (`compress1024Packed`) | 11.02 | 10.56 |
| one `Packed8192`, split to sectors (`compress1024Split`) | 10.89 | 10.54 |
| two sectors (`Blake3Page` constant) | 10.61 | 10.50 |
| one `Nat` (`compress1024`) | 10.82 | 10.56 |
| `Packed8192` built from two sectors (`ofSectors`) | 10.98 | 10.80 |
| `Packed8192` built from a page (`Blake3Page.toPacked`) | 10.84 | 10.87 |

**Reading.**
* Splitting costs one mask and one shift, about 3 µs. Split-based and direct extraction are
  within noise of each other, as are all the already-packed inputs, at about 2.0× over #6961.
* Concatenating two sectors inside the check adds about 0.2–0.3 ms.
* Either representation can be converted to the other at the chunk boundary for well under 3% of
  one compression.

## Three typed inputs side by side: `Sector`s, `O256` words, `CacheLine`s (proved)

**The `CacheLine` type.** `Silmaril.CacheLine` (`Silmaril/Prelude/CacheLine`, its own commit) is
a first-class 64-byte value: x86 cache-line size, AVX-512 register width.
* **Representation:** one transparent bounded `Nat` (`val`, `isLt : val < 2^512`), little-endian,
  like `Sector`.
* **Scope:** the name is a width only. It makes no alignment claim and contains nothing specific
  to BLAKE3.
* **Bytes and `BitVec 512`:** `ofBytesLE`, `ofListLE?`, `toListLE`, `toBytesLE`, `getByte`, and
  `toBitVec`/`ofBitVec`, with round trips both ways.
* **Lanes at any width dividing 512:** `LaneWidth` carries `bits ∣ 512`, with presets
  `b8 … b256`.
  * `getLane` and `setLane` are a constant number of `Nat` operations each; `ofLanes`,
    `mapLanes`, `zipLanes`.
  * Laws: extraction/update, `setLane_getLane`, `setLane_setLane`, `getLane_ofLanes`,
    `ofLanes_getLane`, `ext_lane`.
  * Bytes and halves are lanes (`toNat_getByte`, `halves_eq_lanes`); `ofHalves`/`halves` give the
    two-`O256` pack/split.
* **Whole-value operations:** `&&&`, `|||`, `^^^`, `~~~`, `<<<`, `>>>` and wrapping `+`, `-`,
  `*`, unary `-`, each proved equal to `BitVec 512` (`toBitVec_add`, …).
* **Whole-value vs per-lane arithmetic:** whole-value arithmetic carries across lanes. Per-lane
  arithmetic is `laneAdd`/`laneSub`/`laneMul` (`getLane_laneAdd`, …). Bitwise operations act lane
  by lane (`getLane_and`, `getLane_or`, `getLane_xor`). The kernel tests show `0xFF + 0x01 = 0x100`
  against `laneAdd b8` giving `0`.

**Entry points.** `compress1024Lines16` (sixteen `CacheLine` arguments) and `compress1024Lines`
(`Vector CacheLine 16`). Block `t` is `l_t.val` directly: the 512-bit block is fed as is, on the
same single-`Nat` core (`chunk16`), with no halves rebuilt.

**Equivalence proofs** (all inputs; axioms `propext`, `Classical.choice`, `Quot.sound`):
* **Same spec:** the three inputs equal the same full-chunk spec on their stream-order bytes, with
  identical counter and ROOT semantics (`compress1024Sectors_spec` / `compress1024Page_spec`,
  `compress1024Words_spec`, `compress1024Lines_spec`).
* **Pairwise:** `compress1024Page_eq_words`, `compress1024Lines_eq_page` and
  `compress1024Lines_eq_words` (same bytes give the same output), plus value forms.
* **Pack:** `compress1024Lines16_ofHalves` (`CacheLine.ofHalves` of adjacent `O256` pairs gives
  the word entry point's output).

**Measurement.** `bench1024.py` at commit `50d75e7610`, two runs:
[`results-three-a-2026-12-02.tsv`](results-three-a-2026-12-02.tsv) and
[`results-three-b-2026-12-02.tsv`](results-three-b-2026-12-02.tsv).
* Each is 4 interleaved repetitions × 10 checks × 6 cases (pattern / random × CV counter 5 / CV
  counter above 2^32 / singleton ROOT), with the same expected value for every backend.
* The machine was busier than in earlier runs: the baseline measured 20.8–22.5 ms. Ranges are the
  medians over the cases; speedups are pooled ratios to the library, over both runs.

Input forms:
* **constant:** a checked definition, so its literal and range proofs are not re-checked;
* **literal:** in the checked statement, range proofs included;
* **build:** constructed inside the check.

| Input | Form | ms (run b) | Speedup vs #6961 |
|---|---|---:|---:|
| one `Nat` (`compress1024`) | constant | 10.46–10.74 | 1.97–2.12× |
| `Blake3Page` (two sectors) | constant | 10.45–10.76 | 1.92–2.12× |
| **16 `CacheLine`s** (`compress1024Lines16`) | constant | 10.54–10.79 | 1.94–2.10× |
| `Vector CacheLine 16` | constant | 10.82–11.34 | 1.89–2.05× |
| `Vector O256 32` | constant | 11.29–11.65 | 1.79–1.94× |
| two `Sector` literals | literal | 10.65–11.02 | 1.93–2.06× |
| 16 `CacheLine` literals (16 range proofs) | literal | 11.33–11.73 | 1.77–1.95× |
| 16 `CacheLine.ofNatWrap` literals | literal | 10.64–10.87 | 1.92–2.06× |
| 32 `O256` literals | literal | 11.01–11.11 | 1.82–2.01× |

| Construction inside the check | ms (run b) | Cost over the existing input |
|---|---:|---:|
| page from the `Nat` (`Blake3Page.ofNatWrap`) | 10.56–11.10 | ≈ 0.1 ms |
| lines from the `Nat` (16 × `ofNatWrap` of shifts) | 11.40–11.96 | ≈ 0.6 ms |
| lines from adjacent `O256` pairs (`CacheLine.ofHalves`) | 11.18–11.41 | ≈ 0.2 ms over the 32 `O256` literals |
| words from the `Nat` | 12.44–12.89 | ≈ 1.1 ms |
| lines from sixteen 64-byte `List UInt8` (`ofListLE?`) | 65.2–68.3 | ≈ 55 ms |
| `Nat` from a 1024-byte `List UInt8` (`leVal`) | 39.3–42.8 | ≈ 29 ms |
| page from a 1024-byte `List UInt8` (`Blake3Page.ofList?`) | 59.8–66.3 | ≈ 50 ms |

**Reading.**
* **Already packed, the three representations cost the same.** Sixteen `CacheLine`s, a page and a
  `Nat` are within the noise of each other, about 2.0× faster than the baseline.
* **Containers.** `Vector CacheLine 16` costs about +0.3 ms; `Vector O256 32` about +0.9 ms.
* **Literals pay for their proofs.** Sixteen `CacheLine` literals re-check 16 range proofs, about
  +0.8 ms.
* **Byte lists dominate.** Any byte-list path costs more than the hash.

**Follow-up gaps** (not done):
* **Hot-path lane arithmetic.** SWAR implementations of `laneAdd`/`laneSub` (masked add with the
  top bit of each lane fixed up), proved equal to the lane-wise spec. Today they are defined lane
  by lane: correct, but O(lanes) kernel operations.
* **More lane operations:** lane-wise shifts and rotates, comparisons and masks, saturating and
  signed lane arithmetic, and lane permutations (shuffle, broadcast, interleave).
* **Lane-wise `BitVec` views:** `getLane` against `BitVec.extractLsb'` of `toBitVec`, and
  `ofLanes` against `BitVec` append.
* **Bytes:** a `setByte` with its laws, as for `Sector`, and big-endian views.
* **Modeling.** No x86 or AVX-512 instruction semantics yet, and no memory or alignment model:
  `CacheLine` is a value.

## Typed entry points: two `Sector`s and 32 `O256` words (proved)

**Shared core.** All entry points share `chunk16 root chunk b0 … b15`: one fixed straight-line
sequence of the sixteen block compressions, with the blocks as arguments.
* `chunk16_eq` proves for all inputs: if block `t` has words `16t … 16t+15` of `V`, the result is
  `Swar.chunkOutputNat root chunk 1024 V`.
* `compress1024` now uses this core too. It measures 10.4 ms as before, so the core is no slower
  than the original loop.
* Each entry point only decides where the blocks come from, in stream order. No entry point joins
  its pieces into one 8192-bit `Nat` or goes through a 1024-byte list on its hot path.

| Entry point | Input | Block `t` | Proved against |
|---|---|---|---|
| `compress1024Sectors`, `compress1024Page` | two `Sector`s, `s0` = bytes 0–511 | `s0.val >>> 512t` (t < 8), else from `s1` | spec on `s0.toListLE ++ s1.toListLE`; `compress1024` on `Blake3Page.toNat` |
| `compress1024Words32` | 32 `O256` arguments, word `k` = bytes `32k…32k+31` LE | `pair w_(2t) w_(2t+1)` (adjacent pair = 64-byte block) | spec on `wordsBytes [w0, …, w31]`; `compress1024` on `wordsVal` |
| `compress1024Tree` | `WordTree`: balanced tree of 32 words, `WordPair = O256 × O256` leaves | four projections per block | same, on `t.words` |
| `compress1024Blocks` | `Vector (O256 × O256) 16` | read front to back (`peel1`) | same, on the flattened pairs |
| `compress1024Words` | `Vector O256 32` | read front to back, two at a time (`peel2`) | same, on `ws.toList` |

**Representation equalities.**
* `compress1024Page_eq_words` (`p.toListLE = wordsBytes ws.toList`) and
  `compress1024Page_eq_words_of_toNat` (`p.toNat = wordsVal ws.toList`): a page and a word vector
  holding the same bytes give the same CV and the same ROOT, for every counter.
* Kernel tests check the official 1024-byte digest through both the page and the word vector,
  plus a CV with a counter above 2^32.

**Measurement.** `bench1024.py`, raw output
[`results-typed-2026-12-02.tsv`](results-typed-2026-12-02.tsv) (all backends) and a second
independent run [`results-typed-b-2026-12-02.tsv`](results-typed-b-2026-12-02.tsv) (hot paths),
commit `183bb8b23f`:
* both runs used the same inputs and the same expected value;
* each had 4 interleaved repetitions × 10 kernel checks × 6 cases (pattern / random × CV
  counter 5 / CV counter above 2^32 / singleton ROOT);
* inputs are literals of their own type in the checked statement ("materialized").

| Input (already materialized) | Median ms | Speedup vs `chunkOutputNat` (20.5–20.9 ms), run 1 / run 2 | Per-repetition range |
|---|---:|---:|---:|
| `Nat` (`compress1024`) | 10.36–10.44 | 1.97–2.01× / 1.98–2.00× | 1.83–2.08× |
| two `Sector`s | 10.53–10.62 | 1.94–1.98× / 1.94–1.97× | 1.70–2.10× |
| `Blake3Page` | 10.58–10.62 | 1.94–1.97× / 1.93–1.97× | 1.82–2.11× |
| 32 fixed `O256` arguments | 10.84–10.94 | 1.88–1.92× / 1.89–1.91× | 1.78–2.03× |
| `WordTree` (balanced pairs) | 11.00–11.09 | 1.86–1.89× / 1.86–1.88× | 1.72–1.99× |
| `Vector (O256 × O256) 16` | 11.86–12.02 | 1.72–1.76× / 1.72–1.75× | 1.66–1.86× |
| `Vector O256 32` | 12.10–12.27 | 1.67–1.73× / 1.69–1.70× | 1.58–1.80× |

| Conversion inside the check | Median ms | Cost over the materialized input |
|---|---:|---:|
| page from the `Nat` (`Blake3Page.ofNatWrap`) | 10.39–10.46 | none measurable |
| `Vector O256 32` from the `Nat` (list map) | 12.23–12.37 | ≈ 0.1 ms |
| `Nat` from a 1024-byte `List UInt8` (`leVal`) then `compress1024` | 37.3–38.5 | ≈ 27 ms |
| page from a 1024-byte `List UInt8` (`Blake3Page.ofList?`) | 56.7–58.6 | ≈ 46 ms (length check plus `leVal`) |

**Reading.**
* **Sectors cost almost nothing over one `Nat`** (+0.1–0.2 ms). The sector literals also carry a
  range proof the kernel checks. Building the page from a `Nat` inside the check costs nothing
  measurable.
* **Word organization matters through access, not hashing.** The compressions are identical:
  * 32 fixed arguments add 0.4–0.5 ms.
  * The balanced tree adds 0.6 ms: four projections per block.
  * Literal vectors add 1.5–1.8 ms. They are read front to back; indexing a literal vector
    instead walks the list per access and measured about 28 ms in the exploration.
  * Pairs (`Vector (O256 × O256) 16`) read slightly faster than single words.
* **Byte lists dominate.** From a 1024-element `List UInt8`, the conversion costs more than the
  hash. Keep chunks as `Nat`s, sectors or words, not lists.

## How to run

```sh
lake build Silmaril.Crypto.Blake3.Swar.Defs Silmaril.Crypto.Blake3.Wide.Defs Silmaril.Crypto.Blake3.Chunk1024.Defs
python3 -I benchmarks/blake3-chunk-perf/bench.py --runs 5 --tree-q 2 4 6 --cv-q 1 2 4 6 8   # candidates + baselines
python3 -I benchmarks/blake3-chunk-perf/bench.py --runs 5 --groups chunk tree --tree-q 2 4 6  # proved path
python3 -I benchmarks/blake3-chunk-perf/bench.py --runs 5 --groups setup --tree-q 0 2 4 6 --cv-q 1 2 4 6 8
python3 -I benchmarks/blake3-chunk-perf/micro.py --runs 5                                      # cost model
python3 -I benchmarks/blake3-chunk-perf/bench1024.py --runs 10 --reps 4                        # typed entry points vs #6961
python3 -I benchmarks/blake3-chunk-perf/variants1024.py                                        # compress1024 variant ladder
python3 -I benchmarks/blake3-chunk-perf/extract_micro.py --runs 5 --iters 200 --reps 4          # shifts vs / and %
```

`bench.py` reuses the kernel-only harness of `benchmarks/blake3-kernel` (`Harness.lean`) and its
Python reference, which is self-checked against the official vectors on load. The harness times
`Kernel.Environment.addDeclCore` on `decide (lhs = rhs) = true`, which is what `decide +kernel`
sends. Elaboration is not timed. Columns are the median and minimum wall clock in ms, and
**heartbeats** in thousands; heartbeats are deterministic.

Inputs come in two kinds:
* `pattern`: the official test pattern `i % 251`.
* `random`: seeded high-entropy bytes. One case uses a chunk counter above `2^32`.

**Provenance.** 2026-12-02, Lean `4.37.0-nightly-2026-11-05`, on an 18-vCPU x86_64 gVisor sandbox
(AMD family 25). One `lean` process ran at a time.

| File | Commit | Contents |
|---|---|---|
| [`results-candidates-2026-12-02.tsv`](results-candidates-2026-12-02.tsv) | `c349e9709c` | Baselines, all candidates, `Wide.cvTree` |
| [`results-proved-2026-12-02.tsv`](results-proved-2026-12-02.tsv) | `dc8c978dc5` | Proved `Wide.tree` against the baseline |
| [`results-setup-2026-12-02.tsv`](results-setup-2026-12-02.tsv) | | Transposition only |
| [`results-micro-2026-12-02.tsv`](results-micro-2026-12-02.tsv) | | Cost model |

Fast cases ran 5 times. Cases at 64 chunks and above, and the list-based baselines at those sizes,
ran **once**. Repeated runs moved by a few percent, with occasional outliers up to about 20%.
Read differences under about 10% as noise.

## Cost model (`micro.py`)

| Measurement | Result |
|---|---|
| One kernel `Nat` operation (GMP) on ≤ 4096-bit operands | ≈ 1 µs |
| One step of structural recursion (`brecOn`) vs direct `Nat.rec` | 9.2 µs vs 2.3 µs per step (1000 steps: 9.17 vs 2.34 ms) |
| One element of a literal list: structural / `foldl` / `foldr` / `List.rec` | 18 / 21 / 20 / 9 µs |
| 100 `G` steps on rows of `k` instances, `k` = 1, 4, 16, 64, 256, 1024 | 3.09, 3.08, 3.28, 8.58, 20.4, 82.7 ms (34k heartbeats each) |
| 100 `G`: library helpers / inlined / inlined with `x * (2^32+1)` rotation | 3.80 / 3.31 / 3.11 ms |

* **Width is nearly free up to 16 instances (4096-bit rows).** At 64 instances one step costs
  2.8×, and from 256 on the cost grows linearly. Throughput per instance therefore keeps
  improving up to about 256 instances.
* **Heartbeats do not see operand width.** They stay at 34k from 256-bit to 262144-bit rows, so
  they understate wide work. Use wall clock for wide cases.
* Inlining and multiply-based rotation save about 15–20% per `G`. Fewer operations alone barely
  help a whole compression: candidate `compress1` takes 1.47 ms against 1.38 ms for the library.
  The floor is roughly a microsecond per kernel operation.

## Results

`clean control` is the number of calls times the single-call median of the library:
`chunkOutputNat` 21.2 ms and `parentNat` 1.37 ms. The `lib` rows of the trees also include list
glue (`zipIdx`, `take`/`drop` over large literals), which inflates them. **Speedups below are
against the clean control.**

### Raw full chunks (leaf stage plus parents), proved `Wide.tree`

| Chunks (bytes) | Compressions (dependent wide steps) | clean control | `lib` measured | `Wide.tree` | Speedup | Kernel throughput |
|---|---|---:|---:|---:|---:|---:|
| 1 (1 KiB), CV | 16 (16) | 21.2 | 21.0–21.3 | **17.7** | 1.20× | 58 KB/s |
| 4 (4 KiB), subtree CV / ROOT | 67 (16 + 2) | 89 | 97–101 | **22.4–23.4** | 3.8–4.0× | 0.18 MB/s |
| 16 (16 KiB), subtree CV / ROOT | 271 (16 + 4) | 360 | 506–629 | **35.2–38.2** | 9.4–10.2× | 0.43–0.47 MB/s |
| 64 (64 KiB), subtree CV / ROOT | 1087 (16 + 6) | 1443 | 3029–3106 | **122.9–124.5** | 11.6–11.7× | 0.53 MB/s |

* The library path processes 48 KB/s: 16 serial block compressions per chunk.
* With batching across chunks, the 16 dependent block steps are shared by all chunks of a batch.
  Per chunk the cost falls to 1.9 ms at 64 chunks.
* ROOT costs the same as a subtree CV: the top parent is the same compression, with flags 12
  instead of 4.

### Precomputed leaves: parent-only trees, proved `Wide.cvTree`

| CVs | Parent compressions (wide levels) | clean control | `Wide.cvTree` | Speedup | CVs/s (1 KiB-chunk equivalent) |
|---|---|---:|---:|---:|---:|
| 2 | 1 (1) | 1.37 | 1.58–1.62 | none (1.15× slower) | — |
| 4: two-level combiner | 3 (2) | 4.1 | **2.85** | 1.44× | 1.4 k (1.4 MB/s) |
| 16 | 15 (4) | 20.6 | **5.9–6.0** | 3.4× | 2.7 k |
| 64 | 63 (6) | 86 | **12.1** | 7.1× | 5.3 k |
| 256 | 255 (8) | 349 | **40.0–40.5** | 8.7× | 6.4 k (6.5 MB/s) |

* The wide tree performs the same N − 1 parent compressions, in ⌈log2 N⌉ dependent wide levels.
* The serial library path runs all N − 1 compressions one after another in the single-threaded
  kernel, at 730 parents/s.
* **Two-level fusion** (four CVs to a subtree CV or ROOT) is one 2-wide level followed by one
  parent: 2 dependent compressions instead of 3. Its 1.44× gain is close to the 1.5× ceiling.
* A first version that built the levels through list indexing (`fuse4`, `cvTreeW`) gained
  nothing (4.45 ms). The gain appeared only once the transposition stopped using lists.
* **Singleton:** a ROOT output cannot be made from one ordinary leaf CV. A one-chunk root must
  recompress the chunk's last block with ROOT and counter 0, as `chunkOutputNat true` does. The
  proved root theorems therefore require `2^(q+1) ≥ 2` leaves.

### Not powers of two (benchmark-only `V2.treeN`, `V2.cvTreeN`)

Lanes are padded to the next power of two. At each level the unpaired last node is carried up
unchanged, with a select on its slot. Merging from the left with a carry produces exactly the
left-balanced BLAKE3 tree, and every case is kernel-checked against the reference.

| Leaves | Chunks: clean control → `V2.treeN` | CVs: clean control → `V2.cvTreeN` |
|---|---|---|
| 3 | 66.3 → 23.3 ms (2.8×) | 2.7 → 3.4 ms (slower) |
| 5 | 111.5 → 27.3 ms (4.1×) | 5.5 → 4.9 ms (1.1×) |
| 7 | | 8.2 → 5.0 ms (1.6×) |
| 12 | 269 → 37.7 ms (7.1×) | 15.1 → 6.7 ms (2.3×) |
| 100 | | 136 → 22.8–29.9 ms (4.5–6.0×) |

This path is not proved. The proved theorems cover `2^q` leaves. A non-power-of-two input can
already use them on its perfect left subtrees, finishing the right spine with `Swar.parentNat`.

### Single chunk: layouts and evaluation strategies (candidates)

| Variant (non-root CV, 1 KiB) | pattern ms | random ms |
|---|---:|---:|
| library `chunkOutputNat` (8192-bit LE `Nat`) | 20.8 | 21.4 |
| CV kept in rows between blocks, multiply rotation (`chunk1`, 8192-bit LE) | 19.1 | 19.9 |
| the same from two 4096-bit sectors, never joined (`chunk1Sectors`) | 18.9 | 20.0 |
| the same from sixteen 512-bit blocks in a list (`chunk1Blocks`) | 19.7 | 20.1 |
| `G` inlined, `Nat.rec` block loop (`V2.chunk1`) | 18.0 | 17.9 |
| **proved `Wide.tree false 0 idx [v]`** (`k = 1`) | **17.7** | **17.7** |

* **Layout does not matter** for already-packed leaves: monolithic 8192-bit, 2×4096-bit sectors
  and 16×512-bit blocks are all within 5%.
* Preparation: joining two sectors costs 0.05 ms. Splitting an 8192-bit value into 16 blocks
  costs 1.45 ms. Converting a `List UInt8` with `leVal` costs about 50 ms per chunk (#6961).

### Setup: transposition alone (`Wide.scatter` of `Wide.spread`)

| Batch | 1 chunk | 4 chunks | 16 chunks | 64 chunks | 4 CVs | 16 CVs | 64 CVs | 256 CVs |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| ms | 0.49 | 1.25 | 7.4 | 75.5 | 0.36 | 1.1 | 4.0 | 45 |

The share of the total grows with width:
* 4 chunks: 5%; 16 chunks: 21%; 64 chunks: about 60%. At 64 chunks each spread works on 1-Mbit
  numbers, so very wide leaf batches are transposition-bound.
* Each setup case also checks one large literal, so it slightly overstates the setup inside a
  full run.

## Candidates (benchmark-only, `Candidates.lean`)

The candidates are listed in the order they were tried.

| Candidate | Description | Outcome |
|---|---|---|
| `compress1`, `parent1`, `chunk1*` | Multiply rotation; CV kept in rows across blocks | Within noise of the library |
| `treeW`, `cvTreeW` | Wide rows; message planes built by `foldr` over lists | List-bound |
| `treeZ`, `cvTreeZ`, `leavesZ` | Mask-based `spread` transposition; list indexing for bit reversal | Faster, but list indexing still costs |
| `V2.*` | Inlined `G`, `Nat.rec` loops, bit reversal by arithmetic, one pass over the list | Fastest candidates; `Wide` is the cleaned, proved version of `V2` |
| `V2.treeN`, `V2.cvTreeN` | Any number of leaves (padding and carry) | Unproved |

## Limits

* The kernel is the target. Interpreted `#eval` and compiled code are not measured here (#6961 has
  `#eval` numbers for the baseline).
* Full 1024-byte chunks only. A partial last chunk would go through `chunkOutputNat` and join the
  tree as a leaf CV.
* Results come from one shared sandbox. Large cases ran once, and heartbeats understate the cost
  of wide numbers. Claims smaller than about 10% are not made.
* The results show the fastest provable path found here, not a global optimum.
  * Very wide leaf batches are now limited by the transposition.
  * A width cap or a smarter transpose may help above 16 chunks.
