# Fast Time of Day

The [Lean theorem header](../../../Silmaril/Numeric/JoffeTimeOfDay/Thms.lean) compares the arithmetic models with the elapsed duration
`(t / 3600, t / 60 % 60, t % 60)`. For `0 ≤ t < 86400` this gives an ordinary clock reading. The nominal bridge identifies those three fields of `CivilTime.ofTimespec` at its normalized seconds-of-day, independently of the date, epoch kind and fractional offset. A duration can have hour ≥ 24.

The source pin is [fast-world-calendars at 41eb0be7a1a73cea512241c0a3a776ffe72bf720](https://github.com/benjoffe/fast-world-calendars/tree/41eb0be7a1a73cea512241c0a3a776ffe72bf720/time). The original Neri–Schneider benchmark is pinned at [f5c16b5c852bfbf205bc48ad0826cf788e647d82](https://github.com/cassioneri/calendar/blob/f5c16b5c852bfbf205bc48ad0826cf788e647d82/benchmarks/to_time.cpp#L33-L48). Consroe's original two functions are in the [hash-pinned article](https://aconz2.github.io/2026/09/09/muldiv.html). The [source manifest](sources.tsv) records the article and header hashes, including the shared C++ types and native UInt128 header.

## Whole seconds

Each source routine takes a UInt32 input and returns three UInt32 fields. The wider V2 and V3 names describe intermediate precision. Endpoints in this table are inclusive and all lower endpoints are zero.

| Pinned source | Lean model | Last proved second |
|---|---|---:|
| `time_traditional1/2/3`, `time_benjoffe_v1` | `traditional1/2/3`, `v1` | 2³² − 1 |
| `time_traditional1_fp`, `time_benjoffe_v1_fp` | `traditional1FP`, `v1FP` | 2,257,198 |
| `time_neri`, `time_neri_fp` | `neri`, `neriFP` | 97,612,918 |
| `neri_schneider::to_time` | `neriOriginal` | 2,257,198 |
| `time_benjoffe_v2`, `time_benjoffe_v2_64`, `time_benjoffe_v3b` | `v2`, `v2Wide`, `v3b` | 2,255,818 |
| `time_benjoffe_v3`, `time_benjoffe_v3c`, `time_benjoffe_v3_64`, `time_benjoffe_v3_64b` | `v3`, `v3c`, `v3Wide`, `v3WideB` | 2,257,198 |
| `time_benjoffe_v4` | `v4` | 115,199 |

The `time_traditional1_fp` comment gives 97,612,918, the bound for its minute reciprocal on an unreduced input. Its hour reciprocal gives 627 at 2,257,199, where the correct hour is 626. The pin's `traditional2` uses parallel quotients and its `traditional3` begins with total minutes. The Neri–Schneider benchmark starts with a quotient and remainder by 3600. Joffe's Neri adaptations apply the /60 split twice. [Traditional source](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/time/algorithms/traditional.hpp) · [Neri adaptation](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/time/algorithms/neri.hpp)

At radix `B = 2^32`, the products by 71582789 and 1193047 have error `d*c - B` of 44 and 1904 for divisors 60 and 3600. The proofs expand the product at `t = d*q + r` to `B*q + e*q + c*r` and bound the complete and partial quotient blocks. Neri's low-word division recovers `r` while `e*q < c`. The alternative reciprocal has multiplier 4026531799, radix 2⁵⁸ and error 17895667 for divisor 71582789. The product fits UInt64 on the entire low-word input. The `ll` products in the Neri adaptation fit positive signed 64-bit even at UInt32 maximum.

For V2, if `L` is the low product, then `d*L = B*r + e*t`. The bounds for scaling by 60 include the final partial minute block for the hour product. The wide implementations multiply by constants scaled by 2³² in UInt128 and extract at 64 bits, preserving the quotients and scaled low-word observations. V3 uses base-64 padding, since `t + 4*(t / 60) = 64*(t / 60) + t % 60`. A mask or remainder by 64 survives unsigned wrapping at either 32 or 64 bits. The shifted-low variants recover seconds from two shifts of the same residue. Their differences are nonnegative. For scalar V4 the narrow products fit UInt32 on the proved range, with hour and minute errors 1072 at radix 2²⁷ and 28 at radix 2¹⁷ respectively. The first product wraps at the next input, 115,200. [Joffe source](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/time/algorithms/benjoffe.hpp#L25-L149)

## Local extra second

`localLabel` yields a nominal label through 86,399 and a distinct extra-second label at 86,400 whose fields are 23:59:60. All three pinned routines produce the fields of that label throughout the closed interval. For leap1, the two products use `t+1` and shift by 33. For leap2, the biases `0x59F0` and `0x9C00` keep the unshifted-input reciprocals exact over the nominal range. Both variants keep the hour and total-minute quotients at the preceding second's values at the endpoint. The input increment fits UInt32 and all products and biases fit UInt64. The source subtracts the recovered quotients in leap1, where the article uses padding. Date admission would require a separate schedule and date. [Pinned leap source](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/time/algorithms/benjoffe.hpp#L153-L187)

## Subseconds

The specification applies the elapsed split to `t / scale` and returns `t % scale` as the fourth field. Both tables use exclusive bounds in the input's unit. Every source output field is UInt32. The native source profile uses 32-bit `int`, 64-bit `long long` and native unsigned `__int128`.

| Milliseconds, UInt32 input | Proved bound | Quotient path |
|---|---:|---|
| `ms1` | 2,257,199,000 | Exact /1000 then V3 |
| `ms2` | 2³² | Parallel UInt64 products with shifts 38, 46 and 53 |

The ms2 errors for /1000, /60000 and /3600000 are 56, 2336 and 59008 at the respective radices. The products fit UInt64 even when the largest exceeds signed 64-bit. The shifts in the implementation are authoritative where the trailing ceil comments use other exponents.

| Nanoseconds, UInt64 input | Proved bound | Quotient path |
|---|---:|---|
| `ns1` | 2,255,819,000,000,000 | Exact /10⁹ then V2 |
| `ns2` | 2⁶⁴ | Parallel exact divisions |
| `ns3` | 86,400,000,000,000 | Parallel shifted UInt128 reciprocals |
| `ns4` | 86,400,000,000,000 | Shifted UInt128 seconds reciprocal then V2 |
| `ns5`, `ns6` | 86,400,000,000,000 | Split UInt64 seconds reciprocal then V2 |

In ns2, total minutes and hours fit UInt32 across the full input word. Total seconds may narrow. The seconds subtraction and residual reconstruction observe only the low 32 bits of the minuend and product, which preserve the small remainders. In ns2 and ns3 the product by 10⁹ occurs in UInt32 before promotion to the UInt64 subtraction, whose result then narrows to UInt32. The Lean model explicitly represents these wraps and proves the equivalence of the two widths. In ns3 the pre-shifts remove powers of two from each divisor, leaving 1953125, 29296875 and 439453125. The three UInt128 reciprocal products yield the corresponding exact quotient on the stated domain. Ns4 shares the first reciprocal. The ns5 and ns6 split sums and products fit UInt64 for one nominal day. Outside it, `(t >> 9) * 99881871` in ns5 wraps from 94,559,031,295,488 ns, and `(t >> 9) * 36028797` in ns6 wraps from 262,144,000,138,240 ns. The ns1, ns5 and ns6 products that multiply a UInt32 operand by an `ll` constant fit positive signed 64-bit. In ns4 that operand is UInt64 and the products are unsigned. [Pinned subsecond source](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/time/algorithms/benjoffe.hpp#L242-L373)

## Consroe packed products

All four routines multiply a UInt32 input by a UInt64 constant into UInt128. The hour is the whole product shifted by the listed amount. The minute channel reads six bits starting at the listed shift in the low UInt64. The original functions also narrow that shifted value to UInt32. Only the low six bits affect the corrected minute and second, so the narrowing and any wrap in their unsigned additions and multiplications preserve the result.

| Model | Inclusive last second | Hour shift | Minute shift | Minute coefficient | First possible hour-contribution bit |
|---|---:|---:|---:|---:|---:|
| `consroe1` | 1,198,378 | 64 | 25 | 559241 | 32 |
| `consroe2` | 41,288,398 | 75 | 32 | 71582789 | 42 |
| `consroeOriginal1` | 1,198,378 | 64 | 26 | 1118482 | 32 |
| `consroeOriginal2` | 6,100,858 | 75 | 28 | 4473925 | 35 |

The upper contribution is a multiple of `2^(minute shift + 6)`, so no upper-channel bit changes the six observed lower-channel bits. The lower term is included when proving the hour quotient using the entire multiplier, including any carry into the upper bits. The extracted quotient residue then suffices for both padding corrections. [Adapted source](https://github.com/benjoffe/fast-world-calendars/blob/41eb0be7a1a73cea512241c0a3a776ffe72bf720/time/algorithms/consroe.hpp) · [Consroe's original](https://aconz2.github.io/2026/09/09/muldiv.html)

## Verification and limits

```sh
lake build --wfail +Silmaril.Numeric.JoffeTimeOfDay.Tests
python3 -I tests/numeric/joffe-time-of-day/replay.py
```

The Lean target checks boundary fixtures and audits transitive axioms for the topic. The native replay downloads manifest-checked headers and original sources into a temporary directory, builds with GCC or Clang and native unsigned `__int128`, and compares all nominal whole-second inputs and selected width and range boundaries with an independent quotient/remainder reference. The universal Lean equalities use quotient and residue inequalities.

Open scope includes the decisecond and centisecond routines, article-only variants, SIMD/NEON and portable UInt128 backend equivalence, wider ns3–ns6 intervals, scheduled UTC leap-day admission, and signed floor division by 86400. The traditional subsecond and leap benchmark wrappers are outside the theorem header. The arithmetic models target source expressions and the listed widths. Compiler lowering and performance are outside the proof.
