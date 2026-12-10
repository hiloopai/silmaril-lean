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

## Coverage and checks

The [theorem header](../../../Silmaril/Numeric/FixedPoint/Thms.lean) gives
bounds, adjacent spacing, exact encoding laws and injectivity within a format.
Checked rescaling returns the word whose value equals the shared grid rounding
and fails exactly when the rounded coefficient overflows. Both total policies
agree on success. Either nearest mode then has error at most half a destination
step. With at least as many fractional bits, checked rescaling equals exact
encoding, which can still fail if the destination range is too small.

The [kernel regressions](../../../Silmaril/Numeric/FixedPoint/Tests.lean)
exercise endpoints, negative ties, every rounding direction, signed-to-unsigned
conversion, zero fractional bits and overflow caused by rounding. This slice
covers conversions. It defines no fixed-point arithmetic operators, instruction
semantics or floating-point casts.

```sh
make check CHECK_TARGETS='+Silmaril.Numeric.FixedPoint.Tests'
```
