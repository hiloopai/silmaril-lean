# Decimal floating-point representations and conversions

Import [`Ieee754.Decimal.Defs`][defs] for executable code or
[`Ieee754.Decimal.Thms`][thms] for the conversion laws. `Decimal32`,
`Decimal64` and `Decimal128` name three instances of `Decimal F` in
`Silmaril.Numeric.Ieee754`. They model decimal floating-point representations
independently of any bit encoding.

```lean
module
import Silmaril.Numeric.Ieee754.Decimal.Thms
open Silmaril.Numeric.Ieee754

example : (1.00 : Decimal32) ≠ 1 ∧ (1.00 : Decimal32).equal 1 := by decide +kernel
example : (Decimal.ofRatWith .towardNegative (-1 / 3) : Result Decimal32) =
    ⟨-0.3333334, { inexact := true }⟩ := by decide +kernel
```

## What survives conversion

A finite representation has a sign, coefficient `c < 10^p` and quantum
exponent `qmin ≤ q ≤ qmax`. Its magnitude is `c × 10^q` and its quantum is
`10^q`. The coefficient can be zero. For nonzero `c` the adjusted exponent is
`q + floor(log₁₀ c)`. Values with adjusted exponent below `emin` are subnormal.

| Format | p | emin | emax | qmin | qmax |
| --- | ---: | ---: | ---: | ---: | ---: |
| decimal32 | 7 | −95 | 96 | −101 | 90 |
| decimal64 | 16 | −383 | 384 | −398 | 369 |
| decimal128 | 34 | −6143 | 6144 | −6176 | 6111 |

Here `emin = 1 − emax`, `qmin = emin − p + 1` and `qmax = emax − p + 1`.
The least positive magnitude is `10^qmin`, the least positive normal is
`10^emin`, and the greatest finite magnitude is `(10^p − 1) × 10^qmax`.
See [IEEE 754-2019][ieee] §§3.3, 3.5–3.6 and the
[decimal encoding parameter table][table].

Representations such as `1E0` and `100E−2` belong to the same **cohort**.
Equality `=` compares the stored fields, including the sign and quantum of
zero. Infinities retain their sign. NaNs retain their sign, signaling bit and
a diagnostic integer below `10^(p−1)`. Negation changes only the sign.

| Entry point in `Decimal` | Contract |
| --- | --- |
| `ofNumber? neg n` | Reject out-of-range fields, even if the value fits at a different quantum. |
| `ofNumberWith mode neg n` | Retain valid fields. Clamp zero's exponent to the range. Above `qmax`, try padding the coefficient with zeros at `qmax`. If the fields still do not fit, round the original magnitude once. |
| `ofRatWith mode x`, `ofExactWith mode x` | The input carries no quantum or zero sign. Choose full precision where the lower exponent bound permits, and +0E0 for an exact zero. This cohort policy is local to these constructors. |
| `ofRat? x`, `ofExact? x` | Use the same cohort policy. Reject any inexact value, including overflow. |
| `toExact?` | Return the signed finite value in `Numeric.Exact.Decimal`. This loses quantum and zero sign. Return `none` for infinities and NaNs. |
| `datum`, `equal` | Project to `Std.Datum`, losing quantum and NaN sign/payload. Numeric equality identifies both zeros and all members of a cohort. Every NaN compares unequal. Use `Std.compareOp` on the data for comparison flags. |

`OfNat` supplies exponent zero. `OfScientific` uses Lean's mantissa and signed
power of ten directly, including trailing zeros in the mantissa. Its Boolean
marks a negative **exponent**. Both instances use nearest, ties to even and
discard flags. Unary minus preserves negative zero. For a directed conversion,
supply the value sign **before** rounding.

The `With` functions return `Result` with a value and per-operation flags.
Conversions support nearest ties to even, nearest ties away, toward zero,
toward positive and toward negative. Decimal tininess is detected before
rounding. Underflow requires inexactness, even if the rounded result is normal.
Overflow depends on the rounded magnitude with no upper exponent bound.
The direction and sign determine infinity or the largest finite magnitude.
Both overflow and inexact are then raised. See §§4.3, 7.4–7.6.
These pure functions have no mutable environment or traps. Very large inputs
may require expanding large powers of ten.

## Literal and rounding error

`ofScientificWith mode neg m s e` takes an operand sign `neg` and an
exponent sign `s`. Set `x = m × 10^(if s then −e else e)` in ℚ.
`ofScientificWith_round` identifies the datum and flags with direct
rounding of that magnitude. The stored exponent can differ. For zero,
`ofScientificWith_zero` gives the supplied sign and empty flags.

For `x ≤ F.maxFinite.value`, `ofScientific_error` and
`neg_ofScientific_error` give a finite datum with the appropriate sign
and a nonnegative magnitude `r`. The signed absolute error is at most
`10^(qexp F x) / 2`. This includes subnormals and values rounding to
signed zero. The exponent is `max(qmin, floor(log₁₀ x) − p + 1)` for
positive `x` and `qmin` at zero.

More generally, `RoundSpec.error` and `ofScientificWith_error` give
[`ErrorBound`][defs] under the same upper bound. Both nearest modes
have the half-quantum bound. Each directed mode has absolute error
strictly less than one quantum. Toward negative gives a signed lower
bound, toward positive a signed upper bound, and toward zero gives
`r ≤ x`. The [proof][error] uses the gap between distinct neighbors
at the **input** exponent, even across a decade boundary. These are
absolute bounds with no assumption that the result is normal.

## What is proved and tested

For every nonnegative rational magnitude, [the proof][proof] finds the greatest
lower and least upper grid values over **all** admissible exponents. It uses
Mathlib's `Int.log 10`, the [decimal quotient bounds][bounds] and
[power laws][lattice]. A carry preserves the chosen magnitude. Parity is
measured at the input's spacing. The direction selector is [`Std.pick`][pick].
The binary grid and its rounding theorems are specific to radix two.

- `roundWith_spec`, `ofNumberWith_spec`, `ofRatWith_spec` and
  `ofExactWith_spec` prove the executable conversions meet `Decimal.RoundSpec`.
  `ofScientific_spec` relates a literal to one rounding of its exact magnitude.
- `RoundSpec.unique` gives uniqueness of the datum and five flags.
  `RoundSpec.exact_of_fits` covers exact magnitudes, even when the supplied
  representation needs rescaling. `ofNumberWith_fits` separately guarantees
  preservation of a valid cohort member with empty flags.
- `ofRat?_spec` and `ofExact?_spec` establish exactness on success and rule
  out every fitting coefficient/exponent pair on failure.
  `toExact?_finite` identifies the signed rational projection.

Run the [kernel examples][tests] with the repository's pinned toolchain.

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.Decimal.Examples
```

They cover the three finite range boundaries, field rejection, overflow and
underflow in each format, plus both tie parities, carries, all five directions,
signed zeros, cohorts, exact conversion and a signaling NaN. In decimal32,
`1.00000050000000001` rounds to `1.000001`. A decimal64 intermediate would
yield the even midpoint and change the decimal32 result to `1.000000`.

## Scope and next steps

The [numeric conventions][conventions] and [binary API guide][binary] describe
the earlier gap. [`Exact.Decimal`][exact] is an unbounded subring of the
rationals. [`DecimalText`][text] parses signed values. The older
[`Ieee754.Decimal`][number] provides the reused `Number` pair and its
magnitude. Its [shortest-string][shortest], [repr][repr] and
[rational rounding tests][oldtests] concern binary64. Neither those tests nor
the [binary TestFloat and hardware checks][std] validate decimal interchange
or decimal arithmetic.

The proofs establish agreement with the stated conversion model. IEEE conformance
also requires operation-specific preferred exponents, exceptional behavior and
encoding rules. There are no decimal arithmetic instances or raw bit casts here.

1. Specify preferred exponents and NaN propagation per operation. Extend the
   [standard exact outcomes][ops] with cohort information. Prove delivery for
   add/subtract, multiply, divide and fused multiply-add before exposing
   operators. Square root needs a rounding proof for irrational inputs.
   Quantize, same-quantum tests and total order need representation-level laws.
2. Independently define raw words for binary integer decimal (BID) and densely
   packed decimal (DPD). Specify sign, combination field, exponent bias,
   specials, payload and noncanonical inputs. Prove BID coefficient bounds and
   DPD digit-triplet decoding, including redundant declets.
3. Prove `decode (encode x) = x` on representations, including sign, quantum
   and diagnostics. In the other direction prove canonicalization and identify
   precisely which words round-trip unchanged. Check external vectors for
   both encodings before claiming bit interoperability.

[defs]: ../../../Silmaril/Numeric/Ieee754/Decimal/Defs.lean
[thms]: ../../../Silmaril/Numeric/Ieee754/Decimal/Thms.lean
[proof]: ../../../Silmaril/Proofs/Numeric/Ieee754/Decimal/Conversion.lean
[error]: ../../../Silmaril/Proofs/Numeric/Ieee754/Decimal/Error.lean
[tests]: ../../../Silmaril/Numeric/Ieee754/Decimal/Examples.lean
[conventions]: ../../conventions/numbers-and-floats.md
[binary]: ../systems/compositional-isa/floating-point.md
[std]: ../../Ieee754Std.md
[exact]: ../../../Silmaril/Numeric/Exact/Thms.lean
[text]: ../../../Silmaril/Numeric/DecimalText.lean
[number]: ../../../Silmaril/Numeric/Ieee754/Decimal.lean
[shortest]: ../../../Silmaril/Numeric/Ieee754/DecimalShortest.lean
[repr]: ../../../Silmaril/Numeric/Ieee754/DecimalRepr.lean
[oldtests]: ../../../Silmaril/Numeric/Ieee754/DecimalRoundingExamples.lean
[bounds]: ../../../Silmaril/Numeric/Ieee754/DecimalBounds.lean
[lattice]: ../../../Silmaril/Numeric/Ieee754/DecimalLattice.lean
[pick]: ../../../Silmaril/Numeric/Ieee754/Std/Round.lean
[ops]: ../../../Silmaril/Numeric/Ieee754/Std/Ops.lean
[ieee]: https://doi.org/10.1109/IEEESTD.2019.8766229
[table]: https://speleotrove.com/decimal/dbspec.html
