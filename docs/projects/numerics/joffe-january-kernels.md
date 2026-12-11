# Joffe's January-coordinate kernels

Import `Silmaril.Numeric.Gregorian.JoffeJanuary.Thms`. A day input is a signed
Unix epoch day with 1970-01-01 at zero. A year is astronomical, including year
zero. `OrdinalDate`, the civil month, and the civil day of month are one-based.
The proof uses a zero-based day within a January year and, for the time-rs
comparator, a zero-based day within a March year. The normalized day result
pairs `OrdinalDate.ofEpochDay` with `isLeapYear` of its year.

The source inventory landed at `71ff00d888fb0832a0ed2a797241fd9e6eb43e83`.
The signed Gregorian March and cycle bridge landed at
`d420355b1c311187bd37100342bd693c25ca3247`.
[Inventory #5568](https://github.com/hiloopai/silmaril-lean/pull/5568) ·
[Bridge #5563](https://github.com/hiloopai/silmaril-lean/pull/5563) ·
[Lean statements](../../../Silmaril/Numeric/Gregorian/JoffeJanuary/Thms.lean)

## Exact theorem domains

| Lean theorem | Domain and observation |
| --- | --- |
| `centuryLeap_eq`, `quarterCenturyLeap_eq` | Every `Int` year. Tests by 100 or 25 select divisibility by 16 or 4. These cover the mathematical textbook, Neri–Schneider, Drepper and libstdc++ forms. |
| `fuzzy16_eq`, `fuzzy32_eq`, `fuzzy64_eq` | Every signed word of the stated width, observed with `.toInt`. The input biases and wrapped products are those of the pinned benchmark. |
| `fuzzyUnsigned32_eq` | Every `UInt32` word observed as its nonnegative `.toNat` value. Input bias zero. |
| `unrolled32_eq` | Every `Int32` word, with the article's multiplier, output bias 85899345 and unsigned cutoff 171798691. The multiply and add use their low 32 bits. |
| `neri16_eq` | Every `Int16` word for the pinned `mcomp`, `mcomp1` and `mcomp2` observations. The 32-bit product uses bias 536870800, which also preserves the final mask's low four bits in `mcomp2`. |
| `huffner32_eq`, `huffner64_eq` | Unsigned words with `.toNat ≤ 102499` and `.toNat ≤ 5965232499`, respectively. |
| `huffner16_eq`, `huffnerAbs32_eq` | Every signed `Int16` using the 32800 bias and the UInt32 mask, and every signed `Int32` using unsigned magnitude and the UInt64 mask. The magnitude of `Int32.minValue` is 2147483648. |
| `ordinalToCivil_eq`, `ordinalNumerator_fits`, `pratt_agrees` | `date.Valid` and the actual leap bit `isLeapYear date.year`. The interval is 1 through 365 or 366. Joffe's scales are 1 (ARM) and 2 (other). The year passes through as an `Int`. Pratt's original Rust year is i32. |
| `printed_cutoff_invalid` | Every `Int` year and either scale. At ordinal `59 + leap` the strict branch yields February 30, and Gregorian validity rejects it. In 1900, ordinal 59 is February 28. In 2000, ordinal 60 is February 29. |
| `ordinalFast32_eq` | `day : Int32` and `-869850215 ≤ day.toInt ≤ 869848022`, inclusively. The test module checks that both adjacent days disagree with fast64. |
| `ordinalFast64_eq`, `ordinalFast64_toCivil` | Every `Int32` epoch day. The 64-bit label describes its internal words and 128-bit products. |
| `timeRsOrdinal_eq`, `timeRs_fast64_agree` | `day : Int32` and `0 ≤ day.toInt + 365961968 ≤ 1073741823`, equivalently the inclusive day range `[-365961968, 707779855]`. This keeps the rebased quarter-day in UInt32. |

`ordinalFast_agree` holds on the fast32 interval, and
`fuzzy32_huffner_agree` holds for every `Int32` year. The composed
`ordinalFast64_toCivil` path corresponds to the pinned ordinal-alternative
decoder. The signed year subtraction uses the low 32 bits and is observed as
an `Int32`. Euclidean remainder and C++ truncating remainder give the same
zero test on signed operands. The low-bit tests by 3 and 15 observe remainder
zero modulo 4 and 16, respectively.

## Proof structure

- A multiply-and-cutoff leap test only needs to classify inputs divisible by
  four. Write the biased input as `100q + r`. Each multiplier satisfies
  `100M = kW + 4`, with `W` the modulus. For each of the 25 residues the
  kernel checks the endpoints of the affine expression in `q`, and a linear
  inequality covers the interval. The short intervals below each signed bias
  check the final leap bit after wrapping. The i16 C++ spelling promotes the
  multiplied operands to 32-bit `int` on the pinned host model. Its maximum
  promoted product is `65535 * 23593`, within the signed range. The unrolled
  article expression is modeled with wrapping unsigned operations before its
  comparison.
- Hüffner's top two product bits recognize divisibility by four on the stated
  domains. The middle mask uses the same 25 residue classes. The bottom four
  bits resolve the century exception. The 64-bit proof checks the final 100
  inputs separately, where the middle mask can change without changing the
  final leap bit. The bit extraction follows from shift and mask arithmetic.
- The month certificate covers every ordinal in the two Gregorian month
  patterns at both scales. It checks the UInt32 numerator, civil field bounds,
  the offset using the existing month start, and Pratt's result. The checked
  encoding and the Gregorian inverse identify the same civil date.
- The day decoders split the biased day at 146097 and recover the January
  year via the public signed cycle law. The proof uses the three short century
  starts and January bracketing. At an exact 400-year boundary the downward
  century reciprocal can return the preceding century. Its decrement cancels
  against the `century / 4` correction in the Julian coordinate. The year
  reciprocal uses the quarter-day residual. For fast32 the proof covers the
  low end where eight product bits are discarded, and the three Julian years
  at the high end where the reciprocal error can exceed one quarter-day.
  The width refinement shows the biased and Julian days fit their source
  words and that the widened products fit UInt64 or UInt128. The year field's
  signed cast is in range. The ordinal recovered from the low residue is
  exactly the one-based ISO ordinal, which fits UInt32.
- The time-rs comparator uses a different March origin. After a 2418-cycle
  shift it shares the March coordinates of the existing Neri–Schneider
  theorem. The reciprocal proof recovers the bounded March residual, and the
  offset check translates the 366 possible residuals to January indexing.

## Source pins

All C++ rows under the benchmark tree use commit
`e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`.

| Artifact | SHA-256 | Reference |
| --- | --- | --- |
| Joffe, *Fast Leap Year*, 2025-12-11, updated 2025-12-18 | `17cf83b9e7f8480092a8bb01947d2904a43852e8f95690b805cac5d3accf8927` | [Article](https://www.benjoffe.com/fast-leap-year) |
| `benchmarks/leap_tests.cpp` | `b6a9e1ae0179b55cd61368a2857ecbbb19e02f5fe8f4ea30090b9d0acb0d9796` | [Benchmark source](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/benchmarks/leap_tests.cpp#L20-L123) |
| Falk Hüffner, *A leap year check in three instructions* | `3d5f43f0d081264624de7d3a376fe8a3eb89c4f2346d9cc0f04515480e08f9de` | [Article](https://hueffner.de/falk/blog/a-leap-year-check-in-three-instructions.html) |
| `cassioneri/calendar/benchmarks/is_leap_year.cpp` at `f5c16b5c852bfbf205bc48ad0826cf788e647d82` | `f7f9f60d0394cf32a34c6afc1d3966d431259440ce25134f586b10a5f63260f6` | [Benchmark source](https://github.com/cassioneri/calendar/blob/f5c16b5c852bfbf205bc48ad0826cf788e647d82/benchmarks/is_leap_year.cpp#L26-L84) |
| libstdc++ `chrono` at `86a0df1a6c7fe4a835620b868e76ea78d42d6620` | `ecc8cceaeec24cbb8473e431548c0d447fea426f741c4a44cd5174230787cc05` | [Quarter-century implementation](https://github.com/gcc-mirror/gcc/blob/86a0df1a6c7fe4a835620b868e76ea78d42d6620/libstdc%2B%2B-v3/include/std/chrono#L835-L860) |
| Joffe, *Fast Ordinal Date*, 2026-01-03 draft | `0c5db10056b8e9bbd4077dd4f409365a72944cd4c52d8743a194acbb991df84b` | [Draft](https://www.benjoffe.com/fast-ordinal-date) |
| `ordinal_benjoffe_fast32.hpp` | `18d9662d64d2eb9aebe4bd2917f005ba2d53b4dbbbe8cdb6604355e598de0860` | [Fast32](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms_ordinal/ordinal_benjoffe_fast32.hpp) |
| `rangetest_ordinal_fast_32.cpp` | `333e8b9eaa99700e251281e3e7420e385755c6fa8338feb715a305264efe5f90` | [Fast32 range driver](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/tests/rangetest_ordinal_fast_32.cpp) |
| `ordinal_benjoffe_fast64.hpp` | `5428d30e655b0fe6022f34aaa22a86af8f46b9718fd320f60c9ea71ea4e4742c` | [Fast64](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms_ordinal/ordinal_benjoffe_fast64.hpp) |
| `_portable_uint128.hpp` | `5db2ae887cbfb0e9cf92fffecbaefe8d83c4c3418948b6b013da1e86270c01d5` | [UInt128 source profiles](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/_portable_uint128.hpp) |
| `benjoffe_ordinal_alternative.hpp` | `0237695ba36efa29ae4597abc91125a8d65a9c6eba11d343a3f57b6bce1566ba` | [Corrected month/day branch](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_ordinal_alternative.hpp#L35-L78) |
| Jacob Pratt, *Optimizing with Novel Calendrical Algorithms* | `439c940d13eab8c4343a6466d72b75a0f56bf40be1b33796766fec7cffe0b287` | [Rust month/day formula](https://jhpratt.dev/blog/optimizing-with-novel-calendrical-algorithms/) |
| `ordinal_time_rs.hpp` | `0842762d6d5fb920387406bec5788019ae91c85cad6048c3a799690fb4f333a2` | [C++ comparator](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms_ordinal/ordinal_time_rs.hpp) |

## Verification

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.JoffeJanuary.Thms \
  +Silmaril.Numeric.Gregorian.JoffeJanuary.Tests +Silmaril.Numeric.Gregorian.Tests \
  +Silmaril.Numeric.Gregorian.ISODate.Thms
scripts/check-layout.sh
git diff --check
```

The theorem claims concern the pinned arithmetic and its stated widths.
A wider epoch-day input for ordinal fast64 would need a new implementation
pin and refinement theorem. The portable MSVC UInt128 implementation and
compiled instruction streams have no refinement theorem in this change.
Pratt agreement concerns the final arithmetic formula in the pinned article.
