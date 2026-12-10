# Decimal floating-point representations, conversions and arithmetic

Import [`Ieee754.Decimal.Defs`][defs] for executable code or
[`Ieee754.Decimal.Thms`][thms] for the proved laws. `Decimal32`,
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

## Arithmetic and preferred exponents

`+`, `-`, `*`, `/` and `Decimal.fma` use nearest ties to even and
the default `Decimal.Policy`, returning only the value. Each `With`
operation takes the rounding mode first, then the operands, then an
optional policy. It returns the value and all five flags. Unary minus
and `negate` flip only the sign, even on signaling NaNs. `negate`
returns empty flags.

For finite operands write `a`, `b`, `c` for their stored exponents.

| Operation | Preferred exponent | Exact example |
| --- | --- | --- |
| `addWith`, `subWith` | `min a b` | `1.20 + 3 = 4.20` |
| `mulWith` | `a + b` | `1.20 × 3.0 = 3.600` |
| `divWith` | `a − b` | `2.400 / 2.0 = 1.20`, `1 / 8 = 0.125` |
| `fmaWith` | `min (a + b) c` | `1.20 × 3.0 + 2 = 5.600` |

The [exact operations][ops] determine the signed magnitude, infinity
or invalid outcome. `deliver` rounds a numerical outcome once on the
decimal grid. Only the final sum in FMA is rounded. The product has
unbounded exponent and precision and contributes no intermediate flags.
The conversion rules for overflow and tininess before rounding apply here.

For an exact finite result, `prefer` removes trailing coefficient zeros
up to the preferred exponent, clamped to the format. An exact zero can
take any fitting exponent. For an inexact result the finest representation
is retained. [The proof][arith] shows that among **all** fitting members
of the cohort, the distance to the preferred exponent is minimal for
exact results, and the exponent itself is minimal for inexact results.
This includes a carry, a rounded zero and finite overflow. `deliver_spec`
and the five `With_spec` theorems give this `Cohort` law together with
`RoundSpec`, or the precise exceptional result and flags.

- Exact cancellation gives negative zero only toward negative. Like-signed
  zero summands retain their sign. Products and quotients use sign XOR.
  Finite divided by infinity gives signed zero at `qmin`.
- Finite nonzero divided by zero gives signed infinity with division by
  zero. Zero divided by zero, infinity divided by infinity, opposite
  infinities in a sum and zero times infinity signal invalid.
- The default NaN policy quiets the first NaN in operand order, preserving
  its sign and diagnostic. Subtraction uses the original second operand
  for this choice. With no NaN operand or with `{ nan := .canonical }`,
  the result is a positive quiet NaN with zero diagnostic. Any signaling
  NaN raises invalid, independently of which diagnostic is returned.
- By default FMA signals invalid for an infinite factor times zero with
  a quiet NaN addend. `{ infZeroQNaN := false }` suppresses invalid in
  this case. IEEE §7.2(c) leaves this choice to the implementation.

See [IEEE 754-2019][ieee] §§5.2, 5.4.1, 5.5.1, 6.1–6.3 and 7.2–7.6.
[General Decimal Arithmetic][gda] gives worked examples of preferred
exponents. This model uses IEEE's five flags and the policies above.

### Remainder and integral rounding

`remainderWith x y p` uses the exact signed quotient rounded to the
nearest integer, ties to even. Its numerical result is `x − y × k`
at exponent `min a b`. A zero has the dividend's sign. A finite
dividend with an infinite divisor retains its representation. An
infinite dividend or zero divisor signals invalid unless a NaN operand
determines the outcome. The integer quotient has unbounded precision.

`roundToIntegralWith mode signalInexact x p` keeps the input sign and
uses exponent `max a 0`. Inexact is raised only when requested and
the numerical value changes. Changing `10.00` to `10` is exact.
Both operations use the same optional diagnostic policy as addition.
The value-only defaults are `remainder` and `roundToIntegral` (nearest
ties to even, quiet). See [IEEE 754-2019][ieee] §§5.3.1 and 5.9.

`remainderWith_spec` and `roundToIntegralWith_spec` give
`ExactDelivery`. For numerical outcomes, the specified magnitude
always fits at the preferred exponent. [The proof][integral] bounds
the remainder by both operand magnitudes and expresses it as an
integer multiple of the finer quantum. Integral rounding either
preserves a nonnegative exponent or produces an integer coefficient
bounded by the original coefficient. There is no additional error
or flag from decimal delivery.

### Square root

`sqrtWith mode x p` supports all five directions and the optional
NaN policy. `sqrt x` returns only the nearest-even value. The
preferred exponent is `floor(a / 2)`, including for signed zero.
Negative nonzero operands and negative infinity signal invalid.
Positive infinity is unchanged. See [IEEE 754-2019][ieee] §§5.4.1,
6.3 and 7.2 and the [decimal square root examples][gdasqrt].

For a positive magnitude `m`, let `q = floor(floor(log₁₀ m) / 2) − p + 1`,
where `p` here is the precision. The lower coefficient is the integer
square root of `floor(m / 10^(2q))`. The upper neighbor coincides with
the lower for an exact square and is one step higher otherwise. For
nearest rounding, compare `4m` with the square of the sum of the two
magnitudes. This uses only exact integer and rational arithmetic.

[`sqrtWith_spec` and `SqrtBracket.real`][thms] prove that these are
the neighbors of the real square root over the whole admissible grid
and that the comparison agrees with `Std.pick` on real distances.
[Both neighbors fit and are normal][sqrtproof], even for the least
positive subnormal input. The only possible flag on positive finite
inputs is inexact, precisely when the square of the delivered value
differs from the operand. The same cohort law as for addition applies.

### Quantization and scaling

`quantizeWith mode x y p` rounds to a **required** exponent. For
finite inputs it takes the sign and magnitude from `x` and only the
exponent from `y`. It rounds the exact magnitude divided by the
requested quantum to an integer. If that coefficient would have too
many digits the result is an invalid quiet NaN. Two infinities give
the first infinity. One infinity and a finite operand signal invalid.
NaN operands follow the ordinary policy. A successful quantization
can raise inexact, even on a signed zero or subnormal result, but
never underflow or overflow.

`sameQuantum x y` tests equal finite exponents, two infinities or
two NaNs. It is quiet even on signaling NaNs.
`quantizeWith_spec` identifies the chosen multiple, sign, quantum
and flags or the exceptional result. `quantizeWith_same` proves
preservation of the original finite representation at the same
exponent. `quantizeWith_flags` rules out both range flags and
division by zero on all inputs.

`scaleBWith mode x k p` multiplies by the exact power `10^k` with
preferred exponent `a + k`. Here `k` is an unbounded Lean integer.
The usual decimal delivery rules apply, including tininess, overflow,
clamping of signed zero, unchanged infinities and quieting of NaNs.
`scaleBWith_spec` proves the delivery contract. `scaleBWith_fits`
proves that when the shifted exponent fits, the sign and coefficient
survive unchanged with empty flags. Large powers can be expensive.

`quantize` and `scaleB` are nearest-even, value-only defaults.
See [the proofs][quantum], [IEEE 754-2019][ieee] §§5.3 and 5.7
and the [decimal quantize examples][gdaquant].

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

The arithmetic examples also cover diagnostic selection, flags, cancellation,
clamping, nonterminating division and fused cancellation. In decimal32,
`1.000001 × 0.999999 − 1` gives exactly `−1e−12` with FMA. Rounding
the product first gives zero after subtraction.

## Scope and next steps

The [numeric conventions][conventions] and [binary API guide][binary] describe
the earlier gap. [`Exact.Decimal`][exact] is an unbounded subring of the
rationals. [`DecimalText`][text] parses signed values. The older
[`Ieee754.Decimal`][number] provides the reused `Number` pair and its
magnitude. Its [shortest-string][shortest], [repr][repr] and
[rational rounding tests][oldtests] concern binary64. Neither those tests nor
the [binary TestFloat and hardware checks][std] validate decimal interchange
or decimal arithmetic.

The proofs establish agreement with the stated decimal model. External
decimal arithmetic validation and bit encoding are outside their scope.

1. Adjacent values, total ordering and other representation-level operations
   need separate contracts.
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
[arith]: ../../../Silmaril/Proofs/Numeric/Ieee754/Decimal/Arithmetic.lean
[gda]: https://speleotrove.com/decimal/daops.html
[integral]: ../../../Silmaril/Proofs/Numeric/Ieee754/Decimal/Integral.lean
[sqrtproof]: ../../../Silmaril/Proofs/Numeric/Ieee754/Decimal/Sqrt.lean
[gdasqrt]: https://speleotrove.com/decimal/daops.html#refsqrt
[quantum]: ../../../Silmaril/Proofs/Numeric/Ieee754/Decimal/Quantum.lean
[gdaquant]: https://speleotrove.com/decimal/daops.html#refquant
