# Ben Joffe’s v1 narrow and wide 32-bit Gregorian conversion

Ben Joffe wrote the two benchmark headers and the articles explaining the Julian
map, bucket reduction and backwards calendar. The Lean model follows the C++20
arithmetic at revision `e35f46b8e1a2d35433dc1b84f2ea02d9166b1602` and uses
signed Unix epoch days and astronomical Gregorian years. The source is
copyright © 2025 Ben Joffe under the Boost Software License 1.0.
[License](../../../NOTICES/fast-date-benchmarks/LICENSE) ·
[Fast date](https://www.benjoffe.com/fast-date) ·
[Safe date](https://www.benjoffe.com/safe-date) ·
[Backwards counting](https://www.benjoffe.com/fast-date-64) ·
[Source inventory #5568](https://github.com/hiloopai/silmaril-lean/tree/71ff00d888fb0832a0ed2a797241fd9e6eb43e83/docs/projects/fast-gregorian)

| Header | Revision | SHA-256 |
| --- | --- | --- |
| [Narrow](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_fast32_v1.hpp) | `e35f46b8e1a2d35433dc1b84f2ea02d9166b1602` | `568deb2118477ccf63e5d3df209c4c63646b52a8f48999c8ea05925699f94f90` |
| [Fixed wide](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_fast32_v1_wide.hpp) | `e35f46b8e1a2d35433dc1b84f2ea02d9166b1602` | `c07beae55037eaddcae4fd26f6df1ca946de442c94bab3845b1797c8f84c123b` |
| [Historical wide](https://github.com/benjoffe/fast-date-benchmarks/blob/c7be042b8ca875b608ce092e20bd081d3d1e1a53/algorithms/benjoffe_fast32_wide.hpp) | `c7be042b8ca875b608ce092e20bd081d3d1e1a53` | `b975de6f608c49f2ecad1999f219868089bb571f60b7c9f834dca78d3520393d` |
| [First corrected wide](https://github.com/benjoffe/fast-date-benchmarks/blob/04cc464b8c71980e4450ab6b2abd2b1c5bf1bb69/algorithms/benjoffe_fast32_wide.hpp) | [`04cc464b8c71980e4450ab6b2abd2b1c5bf1bb69`](https://github.com/benjoffe/fast-date-benchmarks/commit/04cc464b8c71980e4450ab6b2abd2b1c5bf1bb69) | `554a832852aca389c6cf4ca1a0225e993194f90cda585b51fbe97fecfae7d227` |

## Coverage

| Entry point | Exact domain, inclusive |
| --- | --- |
| `decodeNarrow` | `[-1062459328, 11260485]` for both branch bodies |
| `decodeWide` | `[-2147483648, 2147483647]` for both branch bodies |
| `encodeCpp?`, common `to_rata_die` | Every valid civil date whose canonical epoch day fits signed Int32 |

The checked decoders return `none` outside those windows. The raw decoder
formulas model the source on Int32 inputs, including unsigned wrap and returned
tuples outside the narrow proof window. The common encoder checks civil
validity, signed year representability and signed `year + 5880000`. On that
guard the returned word models the source, with exactness established when
the canonical epoch day fits Int32. Outside the stated exactness intervals,
coverage is limited to the listed regression cases, including the historical
wide witness. [Definitions](../../../Silmaril/Numeric/Gregorian/JoffeFast32/Defs.lean) ·
[Theorems](../../../Silmaril/Numeric/Gregorian/JoffeFast32/Thms.lean)

On every proved intersection the measured signed difference is zero for each
ordered pair of the four v1 profiles. The Boost fixed-width overlap is
`[-208188, 2932896]` for either width. The Neri–Schneider fixed-width overlap is
`[-12699422, 11260485]` for narrow and `[-12699422, 1061042401]` for wide.
Each checked Joffe decoder also round-trips through the shared inverse.
`Decoder.decodedEpochDayError_against` accepts any comparator with a proof
of equality to the canonical date on the day in question.
[Existing reference conversions #5573](https://github.com/hiloopai/silmaril-lean/pull/5573)

## Arithmetic and proof

The C++20 profile uses 32-bit `int`, `int32_t`, and `uint32_t`, and
64-bit `uint64_t`. The decimal literal `2147483648` in the wide input
shift has a signed type at least 64 bits wide. Its sum with the signed day
fits before conversion to UInt32. Unsigned operations and casts reduce modulo
their word widths. The signed output is the unique congruent Int32 value.
Right shifts of unsigned values are divisions by powers of two. The three
reciprocal products use UInt64. The expression `yrs * 1461 / 4` performs the
product in UInt32 before division. The encoder’s valid month bounds keep the
signed EAF numerator in range, and its accumulated days and epoch bias use
UInt32 before the signed output conversion.

The branch selected by `__aarch64__` or `_M_ARM64` normalizes January and
February after extracting the month. The other branch selects the packed
phase using the reverse ordinal threshold of 59. A kernel-checked certificate
over the 366 possible reverse ordinals proves the two field computations
agree and establishes the March ordinal and civil field bounds. The
remaining calendar proof reduces a reverse day to one 146097-day cycle,
proves the leap-February case, and applies the March-coordinate and 400-year
laws on main. [Calendar proof](../../../Silmaril/Proofs/Numeric/Gregorian/JoffeFast32/Backwards.lean) ·
[March adapter #5563](https://github.com/hiloopai/silmaril-lean/commit/d420355b1c311187bd37100342bd693c25ca3247)

For narrow, the reverse day is `11260485 − day` and runs from 0 through
1073719813. The century reciprocal can undershoot at an era boundary,
where the subsequent century correction cancels that difference. The
padded day runs through 1073741861, giving a reverse year at most 2939744.
At the next reverse day the year becomes 2939745 and its product by 1461
wraps. Above the upper day endpoint the reverse subtraction wraps.

For wide, let `d0 = day + 2^31 = 131072·bucket + remainder`. The full Int32
domain gives `0 ≤ bucket ≤ 32767` and `0 ≤ remainder ≤ 131071`. The fixed
reverse word represents `160958 + 15025·bucket − remainder`, between
29887 and 492485133. This interval fits the same proved reverse arithmetic
window. The signed year offset is `400·(bucket − 14693) − 1`. The fix adds
146097 to the reverse offset and 400 to the signed year offset.
[Fixed-width proofs](../../../Silmaril/Proofs/Numeric/Gregorian/JoffeFast32/FixedWidth.lean)

## Regression observations

The endpoints and their neighboring days are exercised for both branches.
Inputs one past the Int32 endpoints are exercised through the checked wide
interface. Civil error is the epoch day of the raw result minus the epoch
day of the fixed wide result when both validate. Invalid fields and checked
rejection produce no measured day difference.

| Unix day | Profile | Raw result | Civil error |
| --- | --- | --- | --- |
| `-1062459329` | Narrow, other | `(-2906946, 49166, 28)` | Invalid |
| `-1062459329` | Narrow, ARM64 | `(-2906945, 49154, 28)` | Invalid |
| `11260486` | Narrow, both | `(32558, 9, 14)` | `-88192` |
| `-2147468787` | Historical and fixed wide, both | `(-5877600, 2, 29)` | `0` |
| `-2147468786` | Historical wide, both | `(-5877842, 9, 14)` | `-88192` |
| `-2147468786` | Fixed wide, both | `(-5877600, 3, 1)` | `0` |
| `-2147468785` | Historical wide, both | `(-5877842, 9, 15)` | `-88192` |
| `-2147468785` | Fixed wide, both | `(-5877600, 3, 2)` | `0` |

[Regression tests](../../../Silmaril/Numeric/Gregorian/JoffeFast32/Tests.lean)

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.JoffeFast32.Thms +Silmaril.Numeric.Gregorian.JoffeFast32.Tests
scripts/check-layout.sh
git diff --check
```
