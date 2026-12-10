# Binary fixed-point numbers

[Q notation](https://en.wikipedia.org/wiki/Q_(number_format)) varies in how
it counts the sign bit. Here signed Qm.n includes the sign in m. Q1.15 has
16 bits in total and is also called Q0.15 under the convention that counts
the sign separately. UQm.n is unsigned. Read a format by its storage width
and signedness and its fractional bit count when exchanging data.

## Word and value

In [`Silmaril.Numeric.FixedPoint`](../../../Silmaril/Numeric/FixedPoint/Defs.lean),
`Format` pairs an [`IntFormat`](../../../Silmaril/Numeric/Integer.lean) of
positive width *w* with a natural fractional bit count *f*. The `fits` proof
requires *f* < *w* for signed storage and *f* ≤ *w* for unsigned storage.
`Number F` keeps the format in the type. Its `word.bits` holds the bit vector.

Let *b* be the unsigned value of those bits. The coefficient `raw` is *b*,
except that a signed word with its top bit set has coefficient *b* − 2ʷ.
The decoded value is the coefficient times the positive step 2⁻ᶠ.
The inclusive coefficient range is [−2ʷ⁻¹, 2ʷ⁻¹ − 1] for signed storage and
[0, 2ʷ − 1] for unsigned storage. Multiply both endpoints by the step for
the decoded range. With *f* = 0 the step is one.

| Format alias | Storage | Step | Decoded range |
| --- | --- | --- | --- |
| `q1_15` | signed 16 | 2⁻¹⁵ | [−1, 1 − 2⁻¹⁵] |
| `q1_31` | signed 32 | 2⁻³¹ | [−1, 1 − 2⁻³¹] |
| `uq0_8` | unsigned 8 | 2⁻⁸ | [0, 255/256] |

`toRat`, `toDyadic` and `toReal` agree. Use
`Silmaril.Numeric.Exact.Dyadic.toDecimal x.toDyadic` for the
[canonical finite decimal](../../../Silmaril/Numeric/Exact/Thms.lean).
`Number.ofRat?` accepts exactly the decoded values of the destination format.
For example, 1/3 is off the Q1.15 grid and +1 exceeds its maximum.

## Changing format

`G.roundedRaw mode x.toRat` divides the exact source value by the destination
step and applies the shared [integer rounding function](../../../Silmaril/Numeric/Ieee754/Flags/Grid.lean).
Choose nearest with ties to even or away from zero, or round toward zero,
positive infinity or negative infinity. All intermediates are exact rationals
or unbounded integers. No binary floating-point operation occurs.

| Coefficient encoding | Rescaling after rounding | Out-of-range result |
| --- | --- | --- |
| `ofRaw?` | `rescale?` | `none` |
| `ofRawWrapping` | `rescaleWrapping` | Low *w* bits modulo 2ʷ |
| `ofRawSaturating` | `rescaleSaturating` | Nearest range endpoint |

```lean
module
import Silmaril.Numeric.FixedPoint.Thms

open Silmaril.Numeric.FixedPoint

private def whole : Format := ⟨.i8, 0, by decide⟩
private def half : Number .q1_15 := ⟨⟨0x4000#16⟩⟩

example : half.toRat = 1 / 2 := by decide +kernel
example : (half.rescale? whole .nearestTiesToEven).map Number.raw = some 0 := by decide +kernel
example (F : Format) (x : Number F) : Number.ofRat? F x.toRat = some x := by simp
```

## Rational inputs and scientific notation

`Number.round? G mode q` accepts any rational, rounds once and returns
`none` exactly when the rounded coefficient is out of range. `ofRat?`
remains the exact-only constructor. Any input in the closed decoded range
succeeds in every mode. An input just outside the range can still round in.

`Number.ofScientific? G mode m e` uses [`Exact.Decimal.ofScaled`](../../../Silmaril/Numeric/Exact/Defs.lean)
to evaluate *m* × 10ᵉ with signed integers *m* and *e*. Lean's total
`OfScientific` instance targets `Option (Number G)` and chooses nearest
with ties to even. Its Boolean parameter negates the exponent when true.
There is no implicit overflow policy on `Number G`.

Lean parses a leading minus as a separate negation. To encode a negative
value, supply a signed mantissa or round a signed rational literal. For
example, −1 fits Q1.15 even though +1 does not.

```lean
module
import Silmaril.Numeric.FixedPoint.Thms

open Silmaril.Numeric.FixedPoint

example : (1.0 : Option (Number .q1_15)) = none := by decide +kernel
example : (1e-1 : Option (Number .q1_15)).map Number.raw = some 3277 := by decide +kernel
example : Number.ofScientific? .q1_15 .nearestTiesToEven (-10) (-1) =
    Number.round? .q1_15 .nearestTiesToEven (-1.0 : ℚ) := by decide +kernel
```

Let *q* be the exact signed input, *s* the destination step and *v* the
decoded result on success.

| Mode | Bound | Midpoint rule |
| --- | --- | --- |
| Nearest, even | abs(*v* − *q*) ≤ *s*/2 | Even coefficient |
| Nearest, away | abs(*v* − *q*) ≤ *s*/2 | Greater magnitude |
| Toward negative | *v* ≤ *q* < *v* + *s* | Lower neighbor |
| Toward positive | *v* − *s* < *q* ≤ *v* | Upper neighbor |
| Toward zero | Down for *q* ≥ 0, up otherwise | Smaller magnitude |

`ofScientific?_nearest_error` and `ofScientific_error` measure the error
against *m* × 10ᵉ, including for decimal inputs off the binary grid.
`ofScientific?_eq` and `ofScientific_eq` also give the rational input
for the range, directed and midpoint laws of `round?`. These bounds
do not apply after overflow and wrapping or saturation.

The [theorem header](../../../Silmaril/Numeric/FixedPoint/Thms.lean) gives
bounds, adjacent spacing, exact encoding laws and injectivity within a format.
Checked rescaling returns the word whose value equals the shared grid rounding
and fails exactly when the rounded coefficient overflows. Both total policies
agree on success. Either nearest mode then has error at most half a destination
step. With at least as many fractional bits, checked rescaling equals exact
encoding, which can still fail if the destination range is too small.

## Arithmetic coverage

Import [`FixedPoint.Arithmetic.Defs`](../../../Silmaril/Numeric/FixedPoint/Arithmetic/Defs.lean)
for the operations or [`FixedPoint.Arithmetic.Thms`](../../../Silmaril/Numeric/FixedPoint/Arithmetic/Thms.lean)
for the contracts and a same-format `LinearOrder`. The matrix applies to
every `Number F`, including signed, unsigned, all-fractional unsigned and
zero-fractional-bit words. Each operand can have its own format.

In the table *a*, *b* and *c* are the exact decoded operands, *s* is the
destination step and *R* rounds to an **unbounded integer** in the requested
mode. The coefficient column gives the value before narrowing.

| Operation in `Number` | Coefficient or result | Domain and scale |
| --- | --- | --- |
| `neg`, `abs` | *R*(−*a*/*s*), *R*(abs(*a*)/*s*) | Includes signed minimum and unsigned negation |
| `add`, `sub` | *R*((*a* ± *b*)/*s*) | Add or subtract before rescaling |
| `mul` | *R*(*ab*/*s*) | Full product |
| `div`, `recip` | *R*((*a*/*b*)/*s*), *R*((1/*a*)/*s*) | Zero divisor gives `.divisionByZero`, including 0/0 |
| `fma` | *R*((*ab* + *c*)/*s*) | One rounding after addition |
| `dotRaw`, `dot` | Integer sum of raw products, *R*(Σ *aᵢbᵢ*/*s*) | A list of pairs with a common left format and a common right format |
| `sqrt` | *R*(√*a*/*s*) | Negative input gives `.negativeSqrt` |
| `roundInt`, `integral` | Integer *R*(*a*), coefficient *R*(*a*)/*s* | Unit-grid rounding, then exact scaling for `integral` |
| `compareValue` | Ordering of *a* and *b* | No destination or rounding |

Word-producing arithmetic takes the destination and mode, then an optional
`Overflow` argument. It returns `Except Error (Number G)`. Domain errors
take precedence under **all** policies. For valid inputs, `narrow` implements
the following rules. `quantize` first computes *R*(*q*/*s*) for any rational
*q*, including an externally accumulated value.

| Policy | Result outside the coefficient range |
| --- | --- |
| `.checked` (default) | `.error .overflow` |
| `.wrapping` | `.ok` with the low bits, interpreted using the destination signedness |
| `.saturating` | `.ok` with the nearer range endpoint |

The policies agree on checked success. A wrapped absolute value can be
negative. A saturated integral result can be fractional. For floor, ceiling
or truncation use `roundInt` with `.towardNegative`, `.towardPositive` or
`.towardZero`. Its result cannot overflow.

### Precision and equality

- Negation, absolute value, addition and subtraction within one format
  reduce to integer operations on the coefficients followed by narrowing.
- For operand fractional counts *f* and *g*, the product step is 2⁻⁽ᶠ⁺ᵍ⁾.
  At that scale `mul_product_scale` and `dot_product_scale` reduce to
  narrowing the integer product or sum. A destination still needs sufficient
  range. `dotRaw_value` proves exact accumulation even if individual terms
  exceed the final range. The empty sum is zero.
- Multiplication, division and FMA have checked nearest-error bounds of
  half the destination step against the complete expression. A chain of
  rounded operations need not meet that bound.
- Square root uses the [integer square root and squared midpoint tests](../../../Silmaril/Numeric/Ieee754/Flags/Sqrt.lean)
  on *a*/*s*². Its checked result equals grid rounding of the real square
  root and has the same nearest-error bound even for irrational roots.
- Across formats `compareValue` returns `.eq` exactly at equal rational
  values. Within a format decoding is injective, so ordinary ordered
  comparison agrees with word equality.

The named operations keep the target, rounding and error behavior visible.
There is no implicit arithmetic or ring instance for bounded words.
Remainder conventions, affine quantization with a zero point, floating-point
casts and instruction-specific overflow flags are outside this API.

```lean
module
import all Batteries.Data.Except
import Silmaril.Numeric.FixedPoint.Arithmetic.Thms

open Silmaril.Numeric.FixedPoint

private def whole : Format := ⟨.i8, 0, by decide⟩
private def one := Number.ofRawWrapping whole 1
private def half := Number.ofRawWrapping .uq0_8 128

example : one.mul half whole .nearestTiesToEven = .ok (Number.ofRawWrapping whole 0) :=
  by decide +kernel
example : one.fma half one whole .nearestTiesToEven = .ok (Number.ofRawWrapping whole 2) :=
  by decide +kernel
example : half.add half .uq0_8 .nearestTiesToEven = .error .overflow := by decide +kernel
```

## Checks

The [conversion tests](../../../Silmaril/Numeric/FixedPoint/Tests.lean)
exercise endpoints, decimal midpoints and overflow caused by rounding.
The [arithmetic tests](../../../Silmaril/Numeric/FixedPoint/Arithmetic/Tests.lean)
cover mixed signs and scales, widened products, cancellation, integral
rounding, square-root ties and domain errors. Both modules check examples
in the kernel and pin the axioms of central theorems.

```sh
make check CHECK_TARGETS='+Silmaril.Numeric.FixedPoint.Tests +Silmaril.Numeric.FixedPoint.Arithmetic.Tests'
```
