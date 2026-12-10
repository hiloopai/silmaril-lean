# Gregorian date conversion references in Joffe's fast-date series

The Lean models use astronomical years and 1-based month and day fields.
`CivilDate.Valid`, `CivilDate.toEpochDay?`, and `CivilDate.ofEpochDay` are the
independent validation, encoding, and decoding references. Epoch day 0 is
1970-01-01. [Civil date specification](gregorian-civil-date.md)

## Source pins

- Ben Joffe's 64-bit article compares Boost and Neri–Schneider and links the
  LLVM port of Joffe's own algorithm. The first article links Boost and two
  modified Boost benchmark candidates. The second links the separate
  era-splitting Neri–Schneider variant. [64-bit article](https://www.benjoffe.com/fast-date-64) ·
  [First article](https://www.benjoffe.com/fast-date) ·
  [Second article](https://www.benjoffe.com/safe-date)
- Cássio Neri and Lorenz Schneider, *Euclidean affine functions and their
  application to calendar algorithms*, DOI `10.1002/spe.3172`. The accessible
  preprint is arXiv:`2102.06959v1`, especially §§5–6. Its PDF SHA-256 is
  `8d94afd005cfd126dbf9db99168b3b61cd82a445d5c46b1bc72b4e9cb04f0ff5`.
  The authors' supplement `algorithms/neri_schneider.hpp`, at
  `84a9a9f6f55924f036fd2e4e051f607bbc004cf1`, supplies the actual fixed-width
  formulas and bounds. Its SHA-256 is
  `b237253cbd73671c20b0a934a71bf27929628802b08b9ee441c0c3a5ad70585c`.
  [Wiley DOI](https://doi.org/10.1002/spe.3172) · [Preprint v1](https://arxiv.org/abs/2102.06959v1) ·
  [Authors' supplement](https://github.com/cassioneri/eaf/blob/84a9a9f6f55924f036fd2e4e051f607bbc004cf1/algorithms/neri_schneider.hpp#L24-L106)
- Boost Date_Time's article-linked commit
  `85e637cb325208c2af9af791c3a1948b4888c6cd` is tagged `boost-1.85.0`.
  The model uses `day_number` and `from_day_number` in
  `include/boost/date_time/gregorian_calendar.ipp` (SHA-256
  `1ea9caa85322c817b7460143ce1c815cbd5fae994d8b65e5db4a38a22d405fb3`).
  `gregorian/greg_calendar.hpp` fixes the concrete calendar day type at
  `uint32_t`. `gregorian/greg_year.hpp` constrains the year to 1400–9999.
  [Encode](https://github.com/boostorg/date_time/blob/85e637cb325208c2af9af791c3a1948b4888c6cd/include/boost/date_time/gregorian_calendar.ipp#L69-L82) ·
  [Decode](https://github.com/boostorg/date_time/blob/85e637cb325208c2af9af791c3a1948b4888c6cd/include/boost/date_time/gregorian_calendar.ipp#L109-L128) ·
  [Calendar type](https://github.com/boostorg/date_time/blob/85e637cb325208c2af9af791c3a1948b4888c6cd/include/boost/date_time/gregorian/greg_calendar.hpp#L23-L37) ·
  [Year policy](https://github.com/boostorg/date_time/blob/85e637cb325208c2af9af791c3a1948b4888c6cd/include/boost/date_time/gregorian/greg_year.hpp#L20-L42)
- Joffe's benchmark fork at `e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`
  contains a byte-identical `algorithms/neri_schneider.hpp`. The
  `algorithms/boost.hpp` benchmark adapter has an explicit Unix epoch offset
  and returns a plain `date32_t`. The Boost library's year policy comes from
  the concrete Boost date type. The fork also contains the era-splitting
  variant and Joffe's unsigned 64-bit-style decoder.
  [Neri–Schneider benchmark](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/neri_schneider.hpp) ·
  [Boost benchmark adapter](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/boost.hpp) ·
  [Era-splitting variant](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/neri_schneider_eras.hpp) ·
  [Joffe decoder](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_fast64.hpp#L66-L100)
- LLVM libc at `be5ecb9efdb72b90dd713d4bb91c6a0c9322f4ca`,
  `libc/src/time/time_utils.cpp` (SHA-256
  `677e4d5750a36ea85e58d6540a3517e7e88c3fd28edd6fcd3c4422eb03245b15`).
  `update_from_seconds` decodes Unix seconds with Joffe's reversed-year
  algorithm and uses an EAF for the month and day. The forward day calculation
  in the same file uses a shifted year and the Neri–Schneider month factor
  `979/32`. The LLVM regression here concerns the reversed-year decode.
  [LLVM decode](https://github.com/llvm/llvm-project/blob/be5ecb9efdb72b90dd713d4bb91c6a0c9322f4ca/libc/src/time/time_utils.cpp#L78-L181) ·
  [LLVM forward calculation](https://github.com/llvm/llvm-project/blob/be5ecb9efdb72b90dd713d4bb91c6a0c9322f4ca/libc/src/time/time_utils.cpp#L48-L76)

## Proof and input domains

| Model | Encode | Decode |
|---|---|---|
| Boost mathematical | Every valid civil date. Subtract Julian day 2440588 to get the Unix epoch day. | Every integer Unix epoch day. Add 2440588 before the Julian-day formula. |
| Neri–Schneider mathematical | Every valid civil date, with the supplement's Unix epoch. | Every integer Unix epoch day, with Euclidean division in place of the reciprocal substitution. |
| Boost fixed-width | Valid dates 1400-01-01 through 9999-12-31. | Unix epoch days −208188 through 2932896 inclusive. |
| Neri–Schneider fixed-width | Valid dates −32800-03-01 through 2906945-02-28, mapping to Unix epoch days −12699422 through 1061020390 inclusive. | Unix epoch days −12699422 through 1061042401 inclusive. The last day is 2907005-06-05. |

The mathematical proofs relate both formulas to the core January-start calendar
by shifting to a March-based year. They show how the century and year divisions
recover the calendar fields and prove the two month formulas against the core
month lengths. The decoded epoch-day error is zero for the mathematical pair on
all integers and for the fixed-width pair across the entire Boost interval.
Re-encoding with the core checks both decoded dates before subtraction, so
missing or invalid dates yield `none`.
[Definitions](../../../Silmaril/Numeric/Gregorian/DateConversionReferences/Defs.lean) ·
[Theorem header](../../../Silmaril/Numeric/Gregorian/DateConversionReferences/Thms.lean)

The checked entry points return `none` for invalid dates or inputs outside the
stated source profiles. Boost's model uses 16-bit unsigned shorts, signed
32-bit integer promotions with division truncated toward zero, and an unsigned
32-bit day type. The unsigned long accumulator fits 32 bits throughout the
supported interval, so its value is the same on systems with a 64-bit
unsigned long. The proved month and adjusted-year bounds give
`0 ≤ 153*m + 2 ≤ 1685` and `6199 ≤ y ≤ 14799`, so the promoted signed
arithmetic fits. The decoder's unsigned products and output field casts
preserve their values on the guard.
[Fixed-width proofs](../../../Silmaril/Proofs/Numeric/Gregorian/DateConversionReferences/FixedWidth.lean)

The Neri–Schneider model uses 32-bit unsigned arithmetic and a 64-bit
reciprocal product. It models conversion of a negative year or epoch day
through the corresponding 32-bit word, with a two's-complement signed
interpretation at the result. The encoder bound protects `1461 * Y`, while
the decoder bound protects `4 * N + 3`. The reciprocal proof checks both the
quotient in the high word and the residual used from the low word. The
profiles use the supplement's advertised bounds per direction.
[Fixed-width proofs](../../../Silmaril/Proofs/Numeric/Gregorian/DateConversionReferences/FixedWidth.lean)

## Cross-family comparison with Joffe's decoders

`DecodeAgreement` identifies both outputs with `CivilDate.ofEpochDay` at the
same signed Unix input. Its `date_eq` and `civilDate_eq` theorems give decoded
equality. Its `error_eq` theorem gives `some 0` by applying the checked civil
encoder to both dates before subtraction. Each wide comparison quantifies over
both profiles (`arm` and `other`). Guards and reference decoders read word
inputs with `toInt`. To compare a 32-bit source input with the wide decoder,
the theorems pass `BitVec.ofInt 64 day.toInt` and prove it preserves the signed day.
[Comparison theorems](../../../Silmaril/Numeric/Gregorian/DateConversionComparison/Thms.lean) ·
[Wide profiles](../../../Silmaril/Numeric/BenJoffeFastDate64/README.md) ·
[Article 1 and 2 profiles](../../../Silmaril/Numeric/Gregorian/Joffe/Thms.lean)

| Decoder comparison | Exact common domain, inclusive |
|---|---|
| Either wide mathematical profile with Boost, Neri–Schneider, Article 1 or Article 2 | −690527216974164 through 690527217032721 |
| Any mathematical pair among Boost, Neri–Schneider, Article 1 and Article 2 | All integer Unix epoch days |
| Boost word model with either wide profile, Neri–Schneider, Article 1 or Article 2 | −208188 through 2932896 |
| Article 1 word model with either wide profile, Neri–Schneider or Article 2 | −12699422 through 1061020353 |
| Neri–Schneider word model with either wide profile or Article 2 | −12699422 through 1061042401 |
| Article 2 default bucket word model with either wide profile | −2147483648 through 2147483647 |

The range lemmas prove successive containment from Boost through Article 1,
Neri–Schneider, signed Int32 and the wide guard. Every integer in the signed
Int32 and wide intervals round-trips through its corresponding word type.

The encoder comparisons use all valid dates for the mathematical inverses
and subtract 2440588 from Boost's mathematical Julian day. The wide inverse
agrees with Boost's checked encoder on valid dates from 1400-01-01 through
9999-12-31 and with Neri–Schneider's on valid dates from −32800-03-01 through
2906945-02-28. The shared Article 1 and 2 word inverse agrees with the wide
inverse when the source fields form a valid date whose epoch day fits signed Int32.

A checked decoder with a failed guard returns `none`. The raw wide word
model returns an invalid February 29 at the lower adjacent input. Civil
validation therefore yields no signed error value for that candidate. At the
upper adjacent input, unsigned wrap yields a different valid date. Article
1's raw word model also wraps at the two adjacent inputs to its guard. These
wrapped outputs are outside the zero-error claims. The regressions exercise
the guard endpoints, the signed Int32 extremes, and the distinct
Neri–Schneider decode and encode cutoffs.
[Comparison regressions](../../../Silmaril/Numeric/Gregorian/DateConversionComparison/Tests.lean)

## Pinned LLVM signed remainder regression

LLVM uses signed `yrs % 4` for the March-based year. Joffe's unsigned year
uses its low two bits. The proved numerator difference is exactly −2048 when
the March-based year is negative and has nonzero remainder modulo four, and
zero otherwise. Field extraction can change the day or cross a packed month
boundary. At epoch day −719529 the pinned arithmetic gives −0001-12-30 where
the core gives −0001-12-31. At −719528 it produces raw year 0, month 0, day
31, which violates the port's month assertion. That candidate has no decoded
epoch-day error value. The theorem covers the remainder expression. The
date-field examples exercise the pinned arithmetic at specific inputs.
[LLVM remainder and month assertion](https://github.com/llvm/llvm-project/blob/be5ecb9efdb72b90dd713d4bb91c6a0c9322f4ca/libc/src/time/time_utils.cpp#L146-L181) ·
[Tests](../../../Silmaril/Numeric/Gregorian/DateConversionReferences/Tests.lean)

## Check

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.DateConversionReferences.Thms +Silmaril.Numeric.Gregorian.DateConversionReferences.Tests
lake build --wfail +Silmaril.Numeric.Gregorian.DateConversionComparison.Thms \
  +Silmaril.Numeric.Gregorian.DateConversionComparison.Tests \
  +Silmaril.Numeric.BenJoffeFastDate64.Tests +Silmaril.Numeric.Gregorian.Joffe.Tests
```
