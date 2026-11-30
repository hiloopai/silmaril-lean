# Signed floor division by 86400

For every `x : BitVec 64` and every floor profile, `quotient_eq` gives
`(quotient profile x).toInt = Int.ediv x.toInt 86400`. The guard is the signed
interpretation of the input word, `−2^63 ≤ x.toInt < 2^63`, including both signed
endpoints. `quotient_agree` gives equality of the returned words across profiles.
`daySplit` gives `x = 86400*q + r` and `0 ≤ r < 86400` for the widened
reconstruction, and `dayRemainder_eq` identifies `r` with `Int.emod`.
These functions operate on a signed count of nominal seconds. [Lean theorem header](../../../Silmaril/Numeric/JoffeFloorDivision/Thms.lean)

## Source pins

These pins come from the merged inventory. [PR #5568](https://github.com/hiloopai/silmaril-lean/pull/5568) · [Related work](related.md#signed-floor-division-2026-10-27) · [Reproduction](reproduction.md) · [Source manifest](sources.tsv)

| Source | Pin |
|---|---|
| [Ben Joffe, Faster Floor Division](https://www.benjoffe.com/fast-floordiv), 2026-10-27 | HTML SHA-256 `4ededcae055ed9b58f4e292dc2865aa47495e3560a666aadfcc60b23b35d53e6` |
| [fastdiv](https://github.com/benjoffe/fastdiv/tree/608fda7a6ea7322a55b9fb848be5ab252a341194) | Git commit `608fda7a6ea7322a55b9fb848be5ab252a341194` |
| [algorithms/benjoffe.hpp](https://github.com/benjoffe/fastdiv/blob/608fda7a6ea7322a55b9fb848be5ab252a341194/algorithms/benjoffe.hpp) | SHA-256 `2e5f6513b18434ffd65e2c75e96f97e6e166a13b55175b622a59a72b950c6874` |
| [algorithms/granlund_montgomery_v2.hpp](https://github.com/benjoffe/fastdiv/blob/608fda7a6ea7322a55b9fb848be5ab252a341194/algorithms/granlund_montgomery_v2.hpp) | SHA-256 `4ecaf151899a3052f27abf2935fb62ebb4f70c40866d67722ad444703a7037d9` |
| [algorithms/robison.hpp](https://github.com/benjoffe/fastdiv/blob/608fda7a6ea7322a55b9fb848be5ab252a341194/algorithms/robison.hpp) | SHA-256 `dd1a3baa924e5a586f086699e6a52fb1036e2a2bc158e1792414dfe7bc4d954a` |

## Proved profiles

The model treats the article's pseudocode types as explicit widths, with
two's-complement signed observation and C++20 arithmetic right shift.
The Robison bias spelling `0x6117 << 48` uses a 64-bit left operand, as
required by the declared bias types. A bare 32-bit C++ literal shifted by 48
would have undefined behavior.

| Profile | Operations and result on the signed 64-bit domain |
|---|---|
| `truncated`, `truncatedMulShift` | C++ signed `/` gives `Int.tdiv`. The article's signed 128-bit product by `1749024623285053783`, arithmetic shift by 77 and addition of the logical sign bit give the same quotient. Both agree with floor on nonnegative inputs and exact multiples. For negative nonmultiples they return one more than floor. |
| `remainderCorrection` | Subtract one when the signed C++ `%` result is negative. The modeled remainder is `Int.tmod` and it is zero at negative multiples. |
| `productCorrection` | Subtract one when the **truncated** quotient times 86400 exceeds the input. The signed 64-bit product fits even at the minimum input. |
| `signedDivisorCorrection` | The article's signed-divisor correction at fixed positive divisor 86400, using the nonzero truncating remainder and the sign of the XOR with 86400. |
| `granlundMontgomery` | Increment negative inputs, divide with signed truncation, and subtract the sign bit. The increment is representable on the entire signed domain. |
| `xor` | Use arithmetic shift by 63 as the XOR mask, zero-extend the reflected word, multiply in unsigned 128 bits by `1749024623285053783`, logically shift by 77, and XOR with the mask again. The multiplier and shift come from the pinned positive-divisor builder. |
| `robisonV1` | Signed 128-bit product by `−4454547087429121353`, add bias `0x6117 << 48` in 128 bits, extract the signed high word, add back the input in 64 bits, and arithmetic-shift by 16. |
| `robisonV2` | Same signed product, with the bias applied by testing for wrap in the unsigned low-word addition. Add the input to the signed high word before adding the carry and arithmetic-shifting by 16. Both signed additions fit. |
| `signSelected` | Add the arithmetic sign mask to `6996098493140215132` in signed 64 bits. Multiply in signed 128 bits, arithmetic-shift by 79, then narrow the quotient. |

For `d > 0` and `R > 0`, the reusable `ediv_eq_of_scaled_error` theorem
shows `y / R = x / d` whenever `0 ≤ d*y − R*x < R`. This covers the
sign-selected quotient with reciprocal errors `51712` and `−34688` in
the nonnegative and negative branches respectively. The Robison forms
reduce to a single biased numerator with multiplier `13992196986280430263`
and shift 80. Their scaled error is `17024*x + 86400*6996060546143354880`.
The carry proof uses the unsigned low word of the signed product. The
truncated reciprocal uses the strict lower bound on the positive magnitude
of a negative input to justify adding one after the arithmetic shift.

The positive fixed divisor excludes division by zero and the signed
minimum divided by `−1`. The floor quotient always fits in signed 64 bits.
The article's remainder identity needs a separate width choice.
`narrowProduct_iff` gives the exact signed 64-bit product guard
`x ≥ −9223372036854720000`. At `INT64_MIN` the floor quotient is
`−106751991167301` and its product with 86400 is `−9223372036854806400`.
Doing the multiplication and subtraction in signed 128 bits gives the
normalized remainder 30592 there. Within the narrow guard the final
subtraction fits because the difference lies in `[0, 86399]`.

## Verification and scope

The Lean regression module checks 22 explicit fixtures with kernel
evaluation, including both signed endpoints, the narrow-product threshold
and neighbors, zero, and the neighbors of negative and positive multiples.
The `#print axioms` audit of all nine public theorems reports only
`propext`, `Classical.choice`, and `Quot.sound`. [Lean regression module](../../../Silmaril/Numeric/JoffeFloorDivision/Tests.lean)

```sh
lake build --wfail +Silmaril.Numeric.JoffeFloorDivision.Defs \
  +Silmaril.Proofs.Numeric.JoffeFloorDivision.Correctness \
  +Silmaril.Numeric.JoffeFloorDivision.Thms +Silmaril.Numeric.JoffeFloorDivision.Tests
```

The separate host replay checks the typed article formulas and five pinned
C++ entry points against
the same 22 inputs with an independent normalized-remainder reference.
GCC 14.2.0 on x86-64 passed with UBSan, including 11 low-word carries and
three inputs whose floor product would overflow signed 64 bits.
Compile-time assertions check the instantiated multiplier, shift, and mode
where applicable. [Host replay](../../../tests/numeric/joffe-floor-division/replay.cpp)

```sh
set -eu
scratch=$(mktemp -d)
git clone -q --no-checkout https://github.com/benjoffe/fastdiv.git "$scratch/fastdiv"
git -C "$scratch/fastdiv" checkout -q --detach 608fda7a6ea7322a55b9fb848be5ab252a341194
g++ -std=c++20 -O2 -Wall -Wextra -Werror \
  -fsanitize=undefined -fno-sanitize-recover=all \
  -I "$scratch/fastdiv" tests/numeric/joffe-floor-division/replay.cpp -o "$scratch/replay"
"$scratch/replay"
```

Lean starts at the fixed coefficients and word expressions. The parameter
search, choice among its sign-selected and biased modes, Robison bias
search, other divisors and widths, and trivial or fallback paths remain
outside the proof. The native C++ compilation, platform dispatch,
portable wide-integer code and any assembler lowering also remain outside
the Lean model. The host replay concerns the pinned native x86-64 C++
instantiations and the listed fixtures.
