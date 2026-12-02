# BLAKE3 over pages: kernel reduction vs compiled code

These measurements cover page → chaining value and end-to-end paged hashing
(`Silmaril.Crypto.Blake3.Page`, `.Page.Swar`, `.Page.Paged`). The baselines are the byte-list
specification (`chunkOutput` / `hashFold` with `compress32`) and #6961's byte-list SWAR path
(`Swar.chunkCVSwar` / `Swar.hashSwar`). The inputs are the official BLAKE3 test input (byte `i` is
`i % 251`). Every case of one group computes the same value, so the comparisons are
like for like. The compiled run checks this with matching checksums and the official digest.

There are two kinds of measurement:

- **Kernel normalization** (`bench.py`). Each case is a claim `lhs = n`. The literal `n` is computed
  beforehand by `#eval`. The claim is proved as `of_decide_eq_true _ _ (Eq.refl true)`, the proof
  that `decide +kernel` produces. Only the `addDecl` call (kernel type checking) is timed.
- **Compiled evaluation** (`Native.lean`, built with `leanc -O3` by Lake). Each phase runs `count`
  operations whose input depends on the loop index.

The two kinds are not comparable with each other. Neither predicts elaborator `decide` without
`+kernel`.

## Reproduce

```sh
lake build Silmaril.Crypto.Blake3.Page.Paged.Thms
python3 -I benchmarks/blake3-page/bench.py --runs 3 > kernel.tsv
sh benchmarks/blake3-page/native.sh 200 8 3 > native.csv
```

`native.sh` declares the executable in a temporary copy of `lakefile.toml` (`lake -f`), so the
repository's configuration is unchanged. The first build compiles the C code of the Mathlib modules
that `Silmaril.Crypto.Word` imports, which takes about 1.5 minutes on 18 cores.

## Provenance

The numbers below come from commit `6a19178308`: `main` at `3204206`, plus #6961 at `1aa9ef7`,
plus this branch. The toolchain is Lean `nightly-2026-11-05`, run on 2026-12-02 in an 18-core
gVisor sandbox. Kernel runs ran first and compiled runs after them, with no overlap. The raw
outputs are [`kernel-2026-12-02.tsv`](kernel-2026-12-02.tsv) (three runs per case) and
[`native-2026-12-02.csv`](native-2026-12-02.csv) (three runs). The spread between runs is within
about 10%.

## Kernel (median of 3, ms)

`pageL k` is page `k` built from a 1024-element list (`ofNatWrap (leVal …)`). `pageN k` is the same
page written as a numeral (a 2467-digit literal).

| Case | ms | What is reduced |
|---|---:|---|
| `build_page_list` | 96 | `leVal` of a 1024-byte list: building one page from a list |
| `build_page_numeral` | 0.45 | the same page as a numeral |
| `prep_spec_list` | 5,248 | one page's 16 blocks via `take`/`drop`/`paddedBlock` (mock compression) |
| `prep_spec_page_numeral` | 5,153 | the same from `pageN0.toListLE` |
| `prep_page_list` | 275 | the same via `pageOutput` (numbers → blocks) on `pageL 0` |
| `prep_page_numeral` | 148 | the same on `pageN0` |
| `cv_spec32_list` | 14,217 | `chunkCV compress32` of 1024 listed bytes |
| `cv_numeric32_numeral` | 8,049 | `pageCV compress32` (numeric blocks, spec compression) |
| `cv_numeric_swarbackend_numeral` | 179 | `pageCV compressSwar` (numeric blocks, SWAR as an `Input → CV` backend) |
| `cv_swar_bytes_list` | 149 | #6961 `chunkCVSwar` of 1024 listed bytes |
| `cv_swar_page_list` | 130 | `pageCVSwar` (two sectors, packed) on `pageL 0` |
| `cv_swar_page_numeral` | **25** | `pageCVSwar` on `pageN0` |
| `hash1025_spec32_list` | 17,010 | `hashFold compress32`, 1025 bytes |
| `hash1025_swar_bytes_list` | 305 | #6961 `Swar.hashSwar`, 1025 listed bytes |
| `hash1025_paged_swar_numeral` | **61** | `PagedInput.hashSwar`, a numeral page plus a 1-byte tail |
| `hash3072_spec32_list` | 50,696 | `hashFold compress32`, 3072 bytes |
| `hash3072_paged32_list` | 31,261 | `PagedInput.hash compress32`, three list-built pages |
| `hash3072_swar_bytes_list` | 957 | #6961 `Swar.hashSwar`, 3072 listed bytes |
| `hash3072_paged_swar_list` | 449 | `PagedInput.hashSwar`, three list-built pages |
| `hash3072_paged_swar_numeral` | **121** | the same, three numeral pages |
| `hash3072_pagedbytes_swar_list` | 1,095 | `(PagedBytes.ofBytes (input 3072)).blake3HashSwar`, including `ofBytes` |
| `hash16384_swar_bytes_list` | 10,167 | #6961 `Swar.hashSwar`, 16384 listed bytes |
| `hash16384_paged_swar_list` | 2,803 | `PagedInput.hashSwar`, 16 list-built pages |

What the table shows:

- **Preparing compression inputs from numbers is about 20–35× cheaper in the kernel than from
  bytes**: 148–275 ms vs about 5.2 s per page. Spec block loading (`paddedBlock`'s 64-entry
  `Vector.ofFn` and `List.take`/`drop`) costs more than SWAR compression itself.
- **Page → CV**: 25 ms from a numeral page and 130 ms from a list-built page, against 149 ms for
  #6961's byte-list path. Most of the list-built cost is building the page (96 ms).
- **End to end**, numeral pages are 5–8× faster than the byte-list SWAR hash (121 ms vs 957 ms
  for 3 KiB). List-built pages give 2–3.6×, and the ratio grows with size (2.8 s vs 10.2 s for
  16 KiB). The byte-list path splits a list per chunk and `leVal`s it. The page path shifts the
  sector numbers.
- **Numeral vs list construction** is the largest single effect for kernel examples. A page
  written as a numeral costs nothing to build. A page built from a list costs about 96 ms, and
  `PagedBytes.ofBytes` over a list costs about the same as the byte-list hash. Kernel tests that
  start from byte lists (`Page/Paged/Tests.lean`, `Page/Swar/Tests.lean`) pay this cost.
- With `compress32` as the compression, the kernel spends about 0.5 s per compression. That is why
  the `compress32` examples in `Page/Tests.lean` stop at one page.

## Compiled (median of 3; µs per operation)

`count = 200` for one-page phases. For hashes, there are 12 iterations over 8 pages plus a 1-byte
tail (8193 bytes, 9 chunks), and 1 iteration for `compress32`.

| Phase | µs | |
|---|---:|---|
| `prep_spec_from_list` | 89 | 16 blocks from a 1024-byte list (mock compression) |
| `prep_spec_from_page` | 208 | the same, including `toListLE` |
| `prep_page` | 29 | the same via numbers (`pageOutput`) |
| `cv_spec32_from_list` | 7,349 | `chunkOutput compress32` |
| `cv_numeric32_page` | 7,296 | `pageOutput compress32` |
| `cv_swar_from_list` | 1,556 | #6961 `chunkCVSwar` |
| `cv_swar_page` | **1,133** | `pageOutputNat` (two sectors) |
| `hash_spec32_from_list` | 63,523 | `hashFold compress32`, 8193 bytes |
| `hash_swar_from_list` | 13,431 | #6961 `Swar.hashSwar` |
| `hash_paged_swar_with_toListLE` | 13,601 | `Swar.hashSwar` after `toListLE` of the pages |
| `hash_pagedbytes_ofBytes_swar` | 13,462 | `PagedBytes.ofBytes` of a list, then `blake3HashSwar` |
| `hash_paged_swar` | **9,729** | `PagedInput.hashSwar` on pages |

In compiled code, compression dominates. `compress32` takes about 0.46 ms per call and
`compressNat` about 70 µs (it does bignum arithmetic on `Nat`). Preparing inputs from numbers saves
60–180 µs per page. That gives 27% for one page (1.13 ms vs 1.56 ms) and 28% end to end over the
byte-list SWAR hash. No compiled-code optimization of the compression itself was attempted here; it
is a separate task.

## Limitations

- The page path reads words with one bignum shift per word. In compiled code that is about 29 µs
  per page. A machine-word representation (`UInt64` limbs or `ByteArray`) would be faster, but it
  is not the `Sector` representation.
- `PagedBytes.ofBytes` from a byte list is a conversion, not a saving: it walks the list. The gain
  comes when data is already stored as pages.
- These are single-process timings in a shared sandbox. Use them to compare cases within an order
  of magnitude.
