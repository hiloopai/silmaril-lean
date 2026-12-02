# BLAKE3 in the Lean kernel: `compress32` vs the SWAR backend

`bench.py` asks the Lean kernel to check equations `lhs = rhs` for the BLAKE3 specification
(`compress32` and the `Fold` views of #6948), for `Silmaril.Crypto.Blake3.Swar`, and for three
alternative backends (`Candidates.lean`, not in the library and not proved). For every case all
backends get the **same input and the same expected result**. The expected values come from an
independent Python reference in `bench.py`, checked at start-up against the official vectors for
lengths 0 and 2049, so a wrong backend fails the kernel check rather than reporting a time.

## What is measured

* `decide`: the kernel checks `Eq.refl true : decide (lhs = rhs) = true` (what `decide +kernel`
  sends). `rfl`: the kernel checks `Eq.refl lhs : lhs = rhs` (lazy delta reduction).
  `Harness.lean` elaborates each equation once and times only
  `Kernel.Environment.addDeclCore` (the theorem is not added). Columns: median and minimum wall
  clock over the runs, and **heartbeats** (thousands of small allocations; the deterministic
  unit of `maxHeartbeats`) of one kernel check.
* `eval`: interpreted `#eval` of `decide (lhs = rhs)` in the generated file, with a runtime zero
  from an `IO.Ref` added to the input so the compiler cannot evaluate it ahead of time. This is
  the IR interpreter, not compiled code.

## Provenance

One run of `bench.py` at commit `6b644ab98b`, 2026-12-02. Lean `4.37.0-nightly-2026-11-05`
(Lake 5.0.0). The machine was an 18-vCPU x86_64 Linux sandbox under gVisor (AMD family 25, model 17; gVisor hides the model name),
with one `lean` process at a time:

```sh
lake build Silmaril.Crypto.Blake3.Swar.Thms
python3 -I benchmarks/blake3-kernel/bench.py --runs 5 --eval-runs 3
```

The output is [`results-2026-12-02.tsv`](results-2026-12-02.tsv), run lists included. Spec cases
and hashes ran once (they take seconds to minutes); the other kernel cases ran five times and
`#eval` three times. Timings vary by a few percent between runs (one 8 % outlier in the run
lists). The heartbeat counts are deterministic.

## Results (kernel, `decide`)

| Workload | Backend | ms | heartbeats (k) |
|---|---|---:|---:|
| 1 compression | spec `compress32` (`Input`) | 405 | 3734 |
| | `compressSwar` (drop-in `Input → CV`) | 10.7 | 172 |
| | `compressO256` (`O256`, `BitVec 512`) | 1.63 | 15 |
| | `compressNat` (packed `Nat`) | **1.39** | **14** |
| | candidate `Scalar` (16 words, operators via instances) | 6.25 | 89 |
| | candidate `ScalarPrim` (16 words, `Nat.*` by name) | 2.67 | 33 |
| | candidate `SwarInst` (rows, operators via instances) | 3.21 | 43 |
| 1 parent | spec `parentCV compress32` | 421 | 3787 |
| | `parentCV compressSwar` | 13.7 | 217 |
| | `parentCVSwar` / `parentNat` | 1.52 / 1.41 | 14 / 14 |
| 1 KiB chunk (16 compressions) | spec `chunkCV compress32` (`List UInt8`) | 13 637 | 96 235 |
| | `chunkCV compressSwar` (`List UInt8`) | 5 107 | 40 447 |
| | `chunkCVSwar` (`List UInt8`) | 70 | 823 |
| | `chunkOutputNat` (`KBytes` leaf `Nat`) | **20.8** | **208** |
| 4 KiB page CV (67 compressions) | spec `fold` over `chunkTree` (`List`) | 70 277 | 399 970 |
| | `fold chunkCVSwar parentCVSwar` (`List`) | 888 | 7 024 |
| | `page4`: `chunkOutputNat` + `parentNat` on 4 leaves | **105** | **857** |
| | candidate `Many.page4` (4 chunks per `Nat` op) | 81 | 1 055 |
| 16 KiB, 16 chunk CVs | 16 × `chunkOutputNat` | 517 | 3 292 |
| | candidate `Many.chunkCVs` | 220 | 2 763 |
| hash 1024 B | spec `hashFold compress32` / `hashFold compressSwar` / `hashSwar` | 13 896 / 5 903 / 223 | 97 315 / 41 737 / 2 234 |
| hash 2049 B | same | 36 272 / 13 417 / 617 | 207 807 / 86 279 / 4 951 |
| hash 4096 B | same | 72 356 / 30 135 / 1 371 | 400 733 / 168 144 / 9 431 |
| hash 8192 B | `hashSwar` | 3 385 | 22 454 |
| (input list only) | `(input n).length = n`, n = 1024 / 4096 / 8192 | 51 / 266 / 567 | 679 / 2 713 / 5 424 |

`rfl` gives the same picture (within 30 %; see the TSV). Interpreted `#eval` for one compression: spec
1.47 ms, `compressNat` 0.125 ms, `Scalar` 0.143 ms, `ScalarPrim` 0.167 ms; for one chunk: spec
24.0 ms, `chunkCVSwar` 2.54 ms, `chunkOutputNat` 1.95 ms; for a 4 KiB hash: spec 101 ms,
`hashSwar` 11.5 ms.

## Reading

* **Single compression.** `compressNat` is ~270× cheaper than `compress32` for the kernel in
  heartbeats (3734k → 14k) and ~290× in time (405 → 1.4 ms). Of the techniques, naming the `Nat` primitives
  instead of going through `+`/`&&&` instances gives 2.7–3.1× in heartbeats (Scalar → ScalarPrim,
  SwarInst → library),
  and the four-lane rows give ~2.4× over one word at a time (ScalarPrim → library).
* **Boundary costs.** The `O256` boundary is nearly free (1.6 vs 1.4 ms). The drop-in
  `compressSwar : Input → CV` costs 6–8× the compression because the `Vector` fields of `Input`
  must be read and rebuilt. Through `hashFold compressSwar`, the specification's own
  `paddedBlock` and `chunkInput` dominate, and the gain over the spec is only 2.3–2.7×. The
  `O256`/`Nat` views (`chunkCVSwar`, `parentCVSwar`, `hashSwar`) avoid those.
* **Sustained / page-like.** Data representation matters more than compression after the
  switch. A chunk from a `KBytes` leaf (`chunkOutputNat`, 1.3 ms per compression) is 3.4×
  cheaper than the same chunk from a `List UInt8` (`chunkCVSwar`; converting 1024 list bytes
  with `leVal` costs more than 16 compressions), and ~660× cheaper than the spec. A 4 KiB page
  from four leaves costs 105 ms vs 70 s for the spec. For `hashSwar` on lists, building the
  input list alone is 17–24 % of the total.
* **Several chunks per operation (`Many`, not adopted).** Holding four lanes per chunk for `k`
  chunks in one `Nat` cuts time 1.3× for a 4-chunk page and 2.4× for 16 chunks, but heartbeats
  rise 23 % for 4 chunks and fall only 16 % for 16: transposing the message words across chunks costs about as much as the
  compressions it shares. It is unproved and stays a benchmark candidate.
* `#reduce` is not measured: it runs the elaborator's reducer, not the kernel.
