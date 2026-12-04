# Checked packed-byte segment benchmark

This isolated benchmark compares the existing kernel byte decoders with the checked
`PackedBytes n` representation.  It uses the same byte lengths and values for every row.  The
three values mix all-zero input, leading zeros, trailing zeros, and a high-bit byte.

The kernel harness times the `addDecl` call for each fresh theorem.  Imports, elaboration and
literal construction are outside the timed interval.  The right-hand byte lists are generated
independently in Python and every claim must reduce to `true`.

The rows include direct `KBytes.unpack`, direct `KBytes.unpackFast`, rolling mask/shift decode,
chunked mask/shift decode, `PackedBytes.toList`, direct indexed lookup, arithmetic slicing, and
both accepted and rejected checked raw constructors.  The rejection row adds one full-width high
bit, so it records the bound check independently of the successful decoder claims.
The rolling and chunked correctness theorems are in `Silmaril.Prelude.PackedBytes.Thms`.

Run from the repository root after building the target.

```sh
python3 -I benchmarks/packed-segments/bench.py \
  --lengths 0,1,8,64 --runs 3 --reps 5 \
  --raw benchmarks/packed-segments/raw.tsv > benchmarks/packed-segments/kernel.tsv
```

`KBytes.unpack` is the direct kernel baseline.  The repository's `[csimp]` theorem replaces it
with `KBytes.unpackFast` in compiled code, so a future compiled runner must call both named
functions explicitly if it is comparing code generation.  This benchmark currently reports
kernel timings only and makes no default representation choice.

The API deliberately keeps the raw checked constructor `PackedBytes.ofNat?` separate from the
list constructor.  A number at or above `2^(8*n)` is rejected, while list constructors retain
their documented short-list zero padding and exact-length checks.  The generated benchmark
harness imports the packed-byte API directly and keeps its fixtures and timing code isolated from
NBytes and shared storage modules.

## Recorded run

`kernel-2026-12-04.tsv` records three fresh Lean processes per length, five checks per case per process, on the pinned Lean nightly in the repository container. The recorded run covers 0, 1, 8, and 64 bytes.  Larger generated workloads and compiled throughput are separate follow-up measurements.

| bytes | unpack (µs/check) | unpackFast (µs/check) | rolling (µs/check) | chunked (µs/check) | packed `toList` (µs/check) | packed indexed get (µs/check) | packed slice (µs/check) |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 238.8 | 333.9 | 240.2 | 244.1 | 267.8 | — | — |
| 1 | 441.3 | 536.7 | 461.6 | 590.0 | 485.1 | 342.8 | — |
| 8 | 980.7 | 1086.1 | 1004.7 | 1250.5 | 1043.2 | 335.1 | 995.7 |
| 64 | 4703.3 | 4814.6 | 4770.8 | 5988.9 | 4755.8 | 330.1 | 4820.2 |

The one 15.1 ms indexed-get sample at length 8 is retained in the raw TSV. The summary uses medians over all 45 samples per cell. These are kernel declaration checks, not compiled throughput measurements.
