# Article 1 Boost padding variants

Ben Joffe's Article 1 gives two padding versions of the Boost-style
Gregorian decoder. The benchmark sources derive from the Boost routine
used in Cassio Neri and Lorenz Schneider's supplement. Both headers carry
BSL-1.0 and credit CrystalClear Software, Inc. (2002–2003). The pin is
`e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`.
[Article 1](https://www.benjoffe.com/fast-date) · [Neri–Schneider](https://doi.org/10.1002/spe.3172) · [Inventory](https://github.com/hiloopai/silmaril-lean/pull/5568)

| Header | SHA-256 |
| --- | --- |
| [boost_benjoffe_1.hpp](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/boost_benjoffe_1.hpp) | `e7f754aa2aac8490fd2ff86ce7c446198748ec3aea12417053ce7a135c801c47` |
| [boost_benjoffe_2.hpp](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/boost_benjoffe_2.hpp) | `c79e9d13c59ef3868cd421ebd33c64ea27963cb7fdc8512348ad806cf35401c1` |

## Forward conversion

The input is a signed Unix epoch day. The observation is a proleptic
Gregorian date with an astronomical year and one-based month and day.
The aligned day `a = day + 2472632` is zero on March 1 of year −4800.
Write `q = 4a + 3`, `b = q / 146097` and `p = a + b - b/4`, using
Euclidean division. Version 1 divides `4p + 3` by 1461 and subtracts the
floored Julian year start from `p`. Version 2 pads `q` by
`4b - 4(b/4)` and divides the resulting quarter-day residue by four
after subtracting the Julian year contribution. In C++ the second
padding uses `b & ~3`, with the signed complement converted to UInt32
before the AND. [Definitions](../../../Silmaril/Numeric/Gregorian/BoostPadding/Defs.lean)

The whole-day padding adds `36525b` to ordinary Boost's day within the
century, moving the Julian quotient by exactly `100b` and preserving
the ordinal. The two integer formulas are exact on all signed days.
The shared condition `a ≥ 0` and `4p + 3 < 2^32` holds exactly on
**[−2472632, 1071247143]**. It implies safety of the signed alignment sums
and exactness of the intermediate unsigned quotients and residues.
The year conversion recovers the signed year from its UInt32 residue.
Each pair of source decoders returns the same date with zero normalized
civil-day error on its common proved interval, including the full ordinary
Boost interval **[−208188, 2932896]** for pairs involving Boost.
[Theorems](../../../Silmaril/Numeric/Gregorian/BoostPadding/Thms.lean) · [Ordinary Boost](https://github.com/hiloopai/silmaril-lean/pull/5573)

| Unix day | Version 1 source result | Version 2 source result |
| --- | --- | --- |
| −2472633 | −4740-07-12, valid alias | −4740-07-12, valid alias |
| −2472632 | −4800-03-01, exact | −4800-03-01, exact |
| 1071247143 | 2934945-01-22, exact | 2934945-01-22, exact |
| 1071247144 | `(696992, 4293563715, 858993473)`, invalid fields | −4800-03-01, valid alias with error −1073719776 |
| 2145011016 | Signed overflow in alignment | Signed overflow in alignment |

The raw model returns `none` when the signed alignment overflows, starting
at day 2145011016 for both variants. Unsigned wrap has a raw result, and the
normalized error is absent if those fields fail civil validation.
[Boundary fixtures](../../../Silmaril/Numeric/Gregorian/BoostPadding/Tests.lean)

## Reused inverse

Both functions named `to_rata_die` return Unix epoch days. The valid-date
inverse domain is exactly **−4800-03-01 through 60736-02-29**, or epoch days
**[−2472632, 21463899]**. The signed computation adds 4800 to the year
and subtracts the promoted month carry. Conversion to `unsigned short`
reduces this March year modulo 65536. The short fields promote to signed
int for the bounded products and quotients. The day argument converts
the accumulator expression to UInt32 before assignment to `unsigned long`.
The final C++20 conversion to Int32 reads the same low 32 bits for either
32- or 64-bit `unsigned long`. Moving 32044 between the two subtractions
preserves those bits, so the raw source inverses agree on every typed input.
Both agree with ordinary Boost on its public valid-date domain.
[Inverse proof](../../../Silmaril/Proofs/Numeric/Gregorian/BoostPadding/Encode.lean)

The prior valid date −4800-02-29 aliases 60736-02-29, and the next valid
date 60736-03-01 aliases −4800-03-01. The invalid date 1900-02-29 produces
a raw number corresponding to 1900-03-01. A signed bias or subtraction
overflow produces `none` in the model. [Boundary fixtures](../../../Silmaril/Numeric/Gregorian/BoostPadding/Tests.lean)

## Checks and scope

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.BoostPadding.Thms +Silmaril.Numeric.Gregorian.BoostPadding.Tests
tests/numeric/boost-padding/replay.sh
```

The replay uses Clang with C++20 and UBSan. It verifies the pinned header
hashes and checks 3,141,085 days against the ordinary Boost benchmark and
a January-based Gregorian reference. It also checks three complete cycles,
100,001 spread inputs, and boundary cases against the reference or the
recorded source observations. A multilib Clang can replay the 32-bit
unsigned long profile with `-m32`. Set `REPLAY_RUNNER=qemu-i386` when the
host requires an emulator. The Lean results specify source arithmetic and
civil observations. The January-origin year-only sketches and performance
comparisons are outside this development. [Replay](../../../tests/numeric/boost-padding/replay.sh)
