# Ben Joffe's fast32 v2 Gregorian conversion

The source is Ben Joffe's `algorithms/benjoffe_fast32_v2.hpp` at
`e35f46b8e1a2d35433dc1b84f2ea02d9166b1602`. Its SHA-256 is
`af84edbd079b8156266a530622c97da31fb628ee00baabd1cef00a710456695d`.
The Lean development uses astronomical years, one-based month and day fields,
and signed epoch days relative to 1970-01-01. It uses the public Gregorian,
Boost and Neri–Schneider theorem headers on Silmaril main at
`65c88908fcdd55a699799fe5effcdf9269bb50f4`. The shared inverse uses the
public Joffe implementation and theorems from `30df4e685980a9812c550b436585bda837c47326`.
[Pinned header](https://github.com/benjoffe/fast-date-benchmarks/blob/e35f46b8e1a2d35433dc1b84f2ea02d9166b1602/algorithms/benjoffe_fast32_v2.hpp) ·
[Joffe's backwards derivation](https://www.benjoffe.com/fast-date-64#explanation) ·
[Shared inverse #5594](https://github.com/hiloopai/silmaril-lean/pull/5594) ·
[Inventory #5568](https://github.com/hiloopai/silmaril-lean/pull/5568) ·
[Gregorian reference](gregorian-civil-date.md) ·
[Comparison algorithms](gregorian-date-conversion-references.md)

## Exact intervals

Each inclusive interval is the maximal contiguous interval containing epoch
day zero on which the modeled source decoder agrees with `CivilDate.ofEpochDay`.
The result holds for both widths of `CMPTYPE`. A is the active source. B and C
select their respective `SCALE` and `ERAS` pairs from the comments. The last two
columns give the error after encoding the observed date and subtracting the
input at the immediately adjacent day on each side.
[Definitions](../../../Silmaril/Numeric/Gregorian/BenjoffeFast32V2/Defs.lean) ·
[Theorems](../../../Silmaril/Numeric/Gregorian/BenjoffeFast32V2/Thms.lean)

| Profile | SCALE | ERAS | Exact interval | Lower neighbor and error | Upper neighbor and error |
|---|---:|---:|---|---|---|
| A | 8 | 4331 | [−104612199, 103173366] | −104612200, −1 | 103173367, +1 |
| B | 16 | 3991 | [−580697039, 579192475] | −580697040, −1 | 579192476, +1 |
| C | 12 | 4022 | [−559287961, 557741032] | −559287962, −1 | 557741033, +1 |

B's documented first input, −1587925-07-04, is epoch day −580697040.
The source produces −1587925-07-03. All six adjacent witnesses return valid
Gregorian dates with the stated error. The checked decoder admits precisely
the central intervals. The same source inverse `to_rata_die` is used by A, B
and C. It uses the Article 1 and 2 inverse arithmetic. V2 writes the final
signed conversion explicitly. Article 1 and 2 apply it through their
`int32_t` return type. The inverse is exact for every date whose Gregorian
encoding succeeds and fits the signed 32-bit output, including both endpoints.
The theorem also bounds the inverse's signed addition, multiplication and casts.
[Boundary fixtures](../../../Silmaril/Numeric/Gregorian/BenjoffeFast32V2/Tests.lean) ·
[Inverse proof](../../../Silmaril/Proofs/Numeric/Gregorian/BenjoffeFast32V2/Inverse.lean)

## Proof and source contract

- The century reciprocal computes the correct padding `c - c/4` on the
  admitted inputs. At positive multiples of 146097 the reciprocal
  underestimates `c` by one and leaves the padding equal. Reversing within each
  1461-day Julian block then gives the March year and ordinal of the proved
  mathematical Boost decoder. [Calendar proof](../../../Silmaril/Proofs/Numeric/Gregorian/BenjoffeFast32V2/Calendar.lean)
- The negative year reciprocal has error 79 after multiplying its magnitude
  by 1461 and subtracting `128 * 2^32`. The quotient proof bounds the error
  before extracting the signed high word. For each reverse-day residue modulo
  1461 the low fraction is monotone as the four-year block increases. Lean
  checks the two extremal blocks for each residue and profile by kernel
  reduction. The interval proof transfers the common branch, month quotient and
  day quotient to every intervening block. [Phase proof](../../../Silmaril/Proofs/Numeric/Gregorian/BenjoffeFast32V2/Phase.lean)
- The C++20 model uses 32-bit `int` and `unsigned int` and exact-width 64-bit
  products. Reverse subtraction happens in UInt32 before either `CMPTYPE`
  conversion. The model uses a signed 64-bit multiply and arithmetic right
  shifts by 5 and 32, with a proof that the signed product fits. The width
  proof also covers the low word, `yrs & 3`, the unsigned phase addition with a
  signed shift constant, the year cast and the month and day fields.
  [Width proof](../../../Silmaril/Proofs/Numeric/Gregorian/BenjoffeFast32V2/FixedWidth.lean)

## Constant pins and host replay

The probe compiles the unmodified header for A and changes only the two active
constant assignments for B and C in temporary copies. It asserts each compiled
integer constant, including the unused `CUTOFF`, and checks the bit patterns of
the three `double` literals. On the GCC 14.2.0 x86-64 run, `36524.25` and
`365.25` are exact in binary64. The bits `0x403e99999999999a` for `30.6`
represent `153/5 + 1/703687441776640`. Assertions on the final integer
constants check the effects of the compiler's literal and intermediate
rounding before the cast. Lean's proof begins with those integer values.
Floating evaluation on other compiler profiles and equivalence to generated
machine code are outside the proof. The host replay selects the Apple
AArch64 arithmetic branch through the preprocessor on x86-64. Native AArch64
execution is untested. [Compile-time assertions and host fixtures](../../../tests/numeric/benjoffe-fast32-v2/probe.cpp)

```sh
lake build --wfail +Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Thms +Silmaril.Numeric.Gregorian.BenjoffeFast32V2.Tests
lake env lean -E warning tests/numeric/benjoffe-fast32-v2/Axioms.lean
tests/numeric/benjoffe-fast32-v2/run.sh
scripts/check-layout.sh
```

The C++ replay uses Bash, curl, sha256sum, and a C++20 compiler with UBSan.
It downloads and verifies the three pinned source headers in a temporary
directory and prints the boundary tuples and signed day deltas. The oracle
uses January starts and month lengths. The Lean fixtures also compare against
the common `CivilDate` reference and the proved Boost and Neri–Schneider
models. [Host replay](../../../tests/numeric/benjoffe-fast32-v2/run.sh) ·
[Axiom audit](../../../tests/numeric/benjoffe-fast32-v2/Axioms.lean)

## Source license

Copyright (c) 2026 Ben Joffe - https://www.benjoffe.com/fast-date-64

```text
Boost Software License - Version 1.0 - August 17th, 2003

Permission is hereby granted, free of charge, to any person or organization
obtaining a copy of the software and accompanying documentation covered by
this license (the "Software") to use, reproduce, display, distribute,
execute, and transmit the Software, and to prepare derivative works of the
Software, and to permit third-parties to whom the Software is furnished to
do so, all subject to the following:

The copyright notices in the Software and this entire statement, including
the above license grant, this restriction and the following disclaimer,
must be included in all copies of the Software, in whole or in part, and
all derivative works of the Software, unless such copies or derivative
works are solely in the form of machine-executable object code generated by
a source language processor.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE, TITLE AND NON-INFRINGEMENT. IN NO EVENT
SHALL THE COPYRIGHT HOLDERS OR ANYONE DISTRIBUTING THE SOFTWARE BE LIABLE
FOR ANY DAMAGES OR OTHER LIABILITY, WHETHER IN CONTRACT, TORT OR OTHERWISE,
ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
```
