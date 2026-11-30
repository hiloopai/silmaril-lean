# Fast Day of Week proof

The arithmetic profiles come from Ben Joffe's *Fast Day of Week* and
`fast-world-calendars` at `41eb0be7a1a73cea512241c0a3a776ffe72bf720`.
The article HTML has SHA-256
`19ba3aa2fcd0f3b2006e0a107226f2fb8d898d128068af68a8263599523ce467`
and the generated weekday header has SHA-256
`0568a04760b47face078da18109cfd50c183da18109c2d9319bc67741778ffff`.
The source manifest records the other header hashes.
[Article](https://www.benjoffe.com/fast-day-of-week) ·
[Generated header](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/weekday/algorithms/benjoffe.hpp) ·
[Inventory #5568](https://github.com/hiloopai/silmaril-lean/pull/5568) ·
[Source manifest](sources.tsv)

## Contract and guards

In the selected source symbols, `rd` is the **Unix** day index, with day zero
at 1970-01-01. Sunday-zero uses the Euclidean residue `(d + 4) % 7` with
codes 0–6. The observer maps Sunday code 0 to ISO code 7. ISO source symbols
already return `(d + 3) % 7 + 1` with codes 1–7. `Encoding.toISO?` rejects
Sunday-zero code 7 and ISO code 0. On each guard the theorem gives
`some (DayIndex.weekday d)`. Applying `toISO_eq_weekDate` gives the same
weekday field as `WeekDate.ofEpochDay d`.
[Definitions](../../../Silmaril/Numeric/FastWeekday/Defs.lean) ·
[Theorem header](../../../Silmaril/Numeric/FastWeekday/Thms.lean) ·
[Existing ISO agreement](../../../Silmaril/Numeric/DayIndex/ISOWeek/Thms.lean)

Every bound in the table is inclusive. Full Int32 is
`[-2147483648, 2147483647]` and full Int64 is
`[-9223372036854775808, 9223372036854775807]`.
The generated suffix `unix` selects Sunday-zero and `iso` selects ISO.

| Source symbols or arithmetic | Exact theorem guard | Theorem |
| --- | --- | --- |
| `weekday_naive`, `weekday_naive_iso` | All integer days for the formula. The C++ signature is Int32. | `simple_correct` |
| `weekday_hinnant32` | `[-2147483648, 2147483643]` | `hinnant32_correct`, `hinnant32_defined` |
| `weekday_neri32` | Full Int32 | `neri32_correct` |
| Pinned `weekday_neri64` | Typed `Int32`; the parameter is sign-extended to Int64 in the body. | `neri64Harness_correct` |
| Article's Neri64 formula | Full Int64, including both extrema | `neri64_correct`, `neri64_int64_correct` |
| Pinned `weekday_neri32_compiled` | `[-2147483648, 2147483643]`. With unsigned preparation as in the article, `neri32Compiled_eq` and `neri32_correct` give full Int32. | `neri32Compiled_correct`, `neri32Compiled_defined` |
| `get_weekday_32unix_narrow` | `[-89434796, 89522175]` | `generated32_correct .narrow .sundayZero` |
| `get_weekday_32iso_narrow` | `[-89478489, 89478489]` | `generated32_correct .narrow .iso` |
| `get_weekday_32unix_medium` | `[-537133055, 536608774]` | `generated32_correct .medium .sundayZero` |
| `get_weekday_32iso_medium` | `[-536870911, 536870918]` | `generated32_correct .medium .iso` |
| `get_weekday_32{unix,iso}` with suffixes `_widen`, empty (V1), `_v2`, `_v3` | Full Int32 for all eight symbols. The widened forms use a UInt64 wrapping word and retain the Int32 input. | `generated32_correct` with `.widen`, `.v1`, `.v2` or `.v3` |
| `get_weekday_64unix_narrow` | `[-230471710930685136, 230696890912053658]` | `narrow64_correct .sundayZero` |
| `get_weekday_64iso_narrow` | `[-230584300921369397, 230584300921369397]` | `narrow64_correct .iso` |
| `get_weekday_64unix`, `get_weekday_64iso` | Full Int64 | `v1_64_correct` |
| `weekday_sparks16`, `weekday_sparks32`, `weekday_sparks64` | Full Int16 `[-32768, 32767]`, full Int32 and full Int64 respectively | `sparks_correct` |
| `get_weekday_1st_attempt` | Full Int32 | `firstAttempt_correct` |

Hinnant performs signed `d+4` on the upper branch and signed `d+5` on the
lower branch. The hand-compiled Neri source performs signed `d+4` before
assigning to UInt32 on the nonnegative branch. At and above `2147483644`,
those additions overflow in the pinned C++20 profile. Ordinary Neri32
converts to UInt32 before adding. The ISO V2 expression
`((4 << 16) / 7) << 16` has signed Int32 value `-1840709632`.
The test checks that conversion from the word expression.
[Simple](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/weekday/algorithms/basic.hpp) ·
[Hinnant](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/weekday/algorithms/hinnant.hpp) ·
[Neri](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/weekday/algorithms/neri.hpp) ·
[ISO V2](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/weekday/algorithms/benjoffe.hpp#L2207-L2214) ·
[C++ version](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/CMakeLists.txt#L9)

## Proof and boundary evidence

The integer model uses truncating remainder for C++ signed `%`, floor
division by powers of two for arithmetic right shifts, and remainder modulo
the word size for wrapping. `topThree_eq_word` relates the last observation
to a Lean `BitVec` logical right shift. For a bucket of size `B`, write
`d + 4 = 7q + r` with the source's raw code `r`. For the input `x` to
the final observation, bound `7x - 8B(d + 4)` in
`[-Br, B(7-r))`. This places `x - 8Bq` inside bucket `r`. The shared
proof applies those inequalities to the concrete multipliers, shifts and
corrections, splitting into seven residues where needed. For padding,
`padding_mod` uses `x = d*q + r` to put the same `r` in the padded
modulus. The first-attempt profile proves the high-product quotient is
`n/7` on its compressed input range before extracting the low three bits.
[Proofs](../../../Silmaril/Proofs/Numeric/FastWeekday/Correct.lean) ·
[Sparks](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/weekday/algorithms/sparks.hpp) ·
[First attempt](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/weekday/algorithms/benjoffe_extra.hpp#L62-L72)

`generated32_agree` compares any two selected generated profiles after
normalization where both guards hold. `generated32_agrees_simple` and
`narrow32_agrees_narrow64` compare raw codes under a common encoding.
`neri64Harness_agrees_neri32` compares the two typed source paths on their
shared Int32 inputs. The same normalized observation equation can compose
the other profiles on their overlaps.

Both immediate neighbors of every narrow guard and both medium guards
produce the unused raw code for that encoding. For example, Sunday-zero
narrow Int32 gives raw 7 at `-89434797` and `89522176`, where the
expected raw codes are 0 and 6. At `INT32_MIN` that routine gives raw 0,
an in-range code for Sunday, when the weekday is Tuesday. These checks
make the narrow and medium guards maximal **contiguous** intervals
containing zero. Individual inputs elsewhere can still agree.
[Regression module](../../../Silmaril/Numeric/FastWeekday/Tests.lean)

## Architecture and execution

For V2 the article's ARM listing takes the high half of the signed product
by a logical 64-bit shift and observes the low W register. The arithmetic
theorem `v2Arm_eq_generated` equates this to the signed high-half computation
used in the generated Sunday-zero path and the x86 V2 listing.
`v3Unsigned_eq_signed` compares V3 product halves at a common bias. The
opening x86 listing uses bias `0x93000000` while the generated Sunday-zero
path uses `0x95000000`. `v3X86_eq_generated` proves their weekday outputs
agree on Int32 despite the distinct word biases. These are arithmetic
theorems. Instruction execution, compiler lowering, inline-assembly
constraints and timing are outside their statements.
[Architecture listings](https://www.benjoffe.com/fast-day-of-week#v2) ·
[Opening x86 V3](https://www.benjoffe.com/fast-day-of-week#v3)

Host replay is empirical. On x86-64 with GCC 14.2.0, C++20 and UBSan,
the pinned ISO V2 code was swept over all Int32 inputs and Sparks16 over all
Int16 inputs. Each other replay row used 104,097 probes over its own guard,
including neighborhoods of both endpoints and zero. The replay includes the
three pinned forced-assembly wrappers and the opening x86 V3 instruction
sequence, plus adjacent invalid and wrong-code witnesses. Separate
UBSan runs exercised the first overflowing input for Hinnant and compiled
Neri32. ARM instructions and the upstream all-variant range harness were
outside this replay.

## Remaining profiles

The theorem covers 16 of the 280 symbols in the generated header. The
remaining 264 are 72 other signed Int32 symbols, 24 other signed Int64
symbols, all 84 UInt32 and 28 UInt64 symbols, and all 56 signed/unsigned
8- and 16-bit symbols. They include the other epoch rotations and additional
native-width recipes. The Sparks16 proof covers its separate hand-written
routine. Outside the generated header, the compiler-expanded naive and
Rust examples, the Hacker's Delight correction, and the forced-assembly
wrappers still have no Lean source-level refinement here.
[Inventory and variant index](related.md#weekday-article-2026-08-17)

## Local proof check

```sh
lake build --wfail +Silmaril.Numeric.FastWeekday.Defs \
  +Silmaril.Proofs.Numeric.FastWeekday.Correct \
  +Silmaril.Numeric.FastWeekday.Thms +Silmaril.Numeric.FastWeekday.Tests
```

Run `#print axioms` on the declarations in the theorem header to inspect
their transitive axiom dependencies. The standard allowlist is `propext`,
`Classical.choice` and `Quot.sound`.
