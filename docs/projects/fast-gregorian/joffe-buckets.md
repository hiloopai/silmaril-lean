# Joffe's L1 and Appendix A bucket decoders

The input is a signed Unix epoch day. The observation is a proleptic Gregorian
civil date with an astronomical year and one-based month and day. The word model
uses C++20 with 32-bit `int` and `unsigned int`. The default decoder and Appendix
A use a wider signed type for the decimal literal `2147483648`; Lean uses `Int64`
for that step. [Definitions](../../../Silmaril/Numeric/Gregorian/JoffeBuckets/Defs.lean) · [Theorems](../../../Silmaril/Numeric/Gregorian/JoffeBuckets/Thms.lean)

## L1 source

Ben Joffe's L1 forward conversion is pinned to benchmark commit
`e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`. The header's SHA-256 is
`8b880e2879c6326a95e908186a3b5d664eb0480e9862f23355e0559380e6bdf0`.
The Julian Map and Cassio Neri and Lorenz Schneider's affine month/day
arithmetic are shared with Article 1. The L1 header's inverse body is identical to
the default header's and uses the existing `Joffe.encodeWord` contract.
[Pinned L1 header](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_article_2_l1.hpp) · [Pinned default header](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_article_2.hpp) · [Neri and Schneider](https://doi.org/10.1002/spe.3172)

For raw index `b` from the top three unsigned bits, let `j = (b + 4) % 8` and
`s = 3674 * (4 - j)` Gregorian eras. The eight day slots store
`719468 + 146097 * s` in signed representation. Slot 4 subtracts
`2^32` to get that representation. Slots `b + 8` store `400 * s` signed years.
The source converts both table loads to `uint32_t`, then adds the day
displacement to the unsigned view of the input. The reduced March day is
`719468 + (j - 4) * 110534 + (day % 2^29)` with a Euclidean remainder.
It is between 277,332 and 537,921,981 inclusive, so the quarter-day
expression fits UInt32 even when it exceeds Int32. The century mask `~3`
converts to `0xfffffffc` for the unsigned AND. The year subtraction and
January/February carry use unsigned arithmetic. The final C++20 signed
conversion recovers the integer year. [L1 proof](../../../Silmaril/Proofs/Numeric/Gregorian/JoffeBuckets/L1.lean) · [Julian Map word reuse](../../../Silmaril/Proofs/Numeric/Gregorian/JoffeBuckets/Core.lean)

The integer L1 formula agrees with the Gregorian reference on all integers.
On every signed Int32 word, the L1 source-width model agrees with that
formula and with the default Article 2 output. Both compute 1970-01-01 at
input zero. [Article 1/2 development](https://github.com/hiloopai/silmaril-lean/pull/5594) · [Signed Gregorian cycle theorem](https://github.com/hiloopai/silmaril-lean/pull/5563) · [Algorithm inventory](https://github.com/hiloopai/silmaril-lean/pull/5568)

## Appendix A

The family specializes the default arithmetic to exponent `k`. With bucket
size `S = 2^k`, count `T = 2^32 / S`, era count `e = S / 146097`, and
remainder `r = S % 146097`, the reduced March day at unsigned bucket `b`
and within-bucket remainder `t` is `b*r + t + 131235`. The last signed
input attains `(T-1)*r + S-1 + 131235`. The printed table uses
`(T-1)*r + 146097*e - 1 + 719468`. That exceeds the actual maximum by
`588233 - r` and gives the same width classification. The table element
from `<table class="SafeDate-bitTable">` through `</table>` has SHA-256
`7959bd50a0c6045680920dcf50babb5416b02c50fd8281369776fbfcad691760`.
[Appendix A](https://www.benjoffe.com/safe-date#appendix-a) · [Bounds and refinement](../../../Silmaril/Proofs/Numeric/Gregorian/JoffeBuckets/Appendix.lean)

| Exponent | Word behavior on signed Int32 |
| --- | --- |
| 0–17 | No full era fits in a bucket. The input receives no bucket reduction, and the quarter-day word wraps at the upper endpoint. |
| 18 | Residual accumulation takes the maximum March coordinate to 1,901,591,379, beyond the quarter-day word limit. |
| 19–29 | Full exactness. Exponent 20 is definitionally the default word decoder. Exponent 29 uses the same era stride as L1 with its own bias, bucket numbering, and year correction. |
| 30 | Even with the default alignment, the maximum March coordinate is 1,074,097,971, beyond the quarter-day word limit. |
| 31 | The bucket size alone exceeds the quarter-day word's capacity. |
| 32 and above | The shift count reaches or exceeds the C++ operand width. The model has type `Fin 32` for the exponent. |

For every failing legal shift, input 2,147,483,647 gives the wrong date.
Its reference date is 5881580-07-11. Exponents 0–17 yield −5877641-06-22,
18 and 30 yield 2941775-04-06, and 31 yields 1969-12-31. The integer
family agrees with the civil reference on all integer days for every
modeled exponent. [Exact width classification](../../../Silmaril/Numeric/Gregorian/JoffeBuckets/Thms.lean)

## Checks

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.Joffe.Tests +Silmaril.Numeric.Gregorian.JoffeBuckets.Tests
scripts/check-layout.sh
git diff --check
```

The L1 fixtures use observations from the pinned C++20 header at both signed
extrema, all seven internal bucket seams and their neighbors, and Gregorian
leap boundaries. The Appendix A fixtures cover the first and last internal
seams for each admitted exponent and the upper-endpoint failures.
The proofs cover the source arithmetic models. The executable fixtures sample
those models and the C++ implementation; compiler correctness and throughput
are outside the scope. [Lean fixtures](../../../Silmaril/Numeric/Gregorian/JoffeBuckets/Tests.lean)
