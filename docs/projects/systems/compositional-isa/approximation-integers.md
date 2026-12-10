# Which integers survive conversion?

Import [Integer.Thms](../../../../Silmaril/Numeric/Approx/Integer/Thms.lean)
for the generic laws and exact roots, or
[Integer.Formats.Thms](../../../../Silmaril/Numeric/Approx/Integer/Formats/Thms.lean)
for floating-point and Q formats. For 2022 posits use
[Integer.Posit.Thms](../../../../Silmaril/Numeric/Approx/Integer/Posit/Thms.lean).
Open `Silmaril.Numeric.Approx`.

## Storage and conversion

| Predicate | What it guarantees |
| --- | --- |
| `ExactInt α z` | Some encoding has the finite real value of the integer `z`. |
| `ExactIntRange α lo hi` | The longest uninterrupted runs of exact integers from zero end at `-lo` and `hi`. |
| `NeighborExact α z` | All three integers `z-1`, `z` and `z+1` are exact. |
| `RoundTrips c z` | Conversion succeeds and the observed value equals `z` exactly. |
| `IntCollision c a b` | Distinct inputs have the same successful finite observation. |
| `CollisionFree c z` | The output is finite and no other integer produces that observation. |

The two endpoint magnitudes have type `WithTop ℕ`. Each can be unbounded
(`⊤`). A certificate exists whenever zero is exact, and its endpoints are
unique. Use `.nonneg` and `.nonpos` inside the range, and `.upper_gap` and
`.lower_gap` for the missing integer immediately beyond a finite endpoint.
The certificate leaves more distant integers open.

The caller supplies `c : ℤ → Option α`, including the rounding direction
and overflow policy. `observeInt` maps a successful result through the
[core view](approximation-core.md). It keeps `none`, the two infinities
and NaN distinct. None of these four outcomes establishes a round trip,
a collision or collision freedom. Zero signs, decimal cohort distinctions
and exception flags are immaterial to these predicates. A round trip here
uses the exact represented value, with no second rounding to an integer.

Two inputs that both round-trip and have equal observations must be equal
(`RoundTrips.inj`). Collision freedom compares against *all* inputs,
including inexact ones. For a general conversion, uniqueness alone does
not guarantee that the output has the intended value.

## Exact roots and bounded formats

The integer casts into ℝ, ℚ, `Silmaril.Numeric.Exact.Decimal` and `Dyadic`
satisfy `IntEmbedding`. Its laws give injectivity, two unbounded runs,
exact neighbors, round trips and collision freedom everywhere.

For a [lawful format](approximation-formats.md), `exactInt_iff_contains`
reduces storage to membership in its rational grid. In a floating grid of
radix `b` and precision `p` admitting quantum exponent zero, the full
integer image has magnitudes `k * b^e` with `k < b^p` and
`0 ≤ e ≤ qmax`. If exponent one also fits, both uninterrupted runs end
at `b^p`. Exact neighbors exist precisely in the strict interior.

| Carrier | Inclusive exact run | First positive gap | Later exact example |
| --- | --- | --- | --- |
| binary32 / F32 | ±2²⁴ | 2²⁴ + 1 | 2²⁴ + 2 |
| binary64 / F64 | ±2⁵³ | 2⁵³ + 1 | 2⁵³ + 2 |
| x87 Supported80 | ±2⁶⁴ | 2⁶⁴ + 1 | 2⁶⁴ + 2 |
| decimal32 | ±10⁷ | 10⁷ + 1 | 10⁷ + 10 |
| decimal64 / decimal128 | ±10¹⁶ / ±10³⁴ | 10ᵖ + 1 | 10ᵖ + 10 |
| posit8 (2022) | ±16 | 17 | 20 |
| signed Q4.4 | −8 through 7 | 8 | none |
| unsigned Q0.8 | 0 only | 1 | none |

The `f32_exactInt_iff`, `f64_exactInt_iff` and `supported80_exactInt_iff`
laws give the full standard binary integer predicates on these carriers,
including their finite cutoffs. Each has an `_exactIntRange` certificate and
a `_neighborExact_iff` law. `exactInt_iff_of_format_eq` transfers the image
between lawful carriers sharing a numerical grid. For full-precision x87 the
grid has 64 significand bits and maximum exponent 16383. The result concerns
`Formats.Supported80`, including supported pseudo-denormals. It makes no
claim about interchange bit layout, unsupported words or reduced-precision
arithmetic.

## Choosing a policy

- `binaryInt F m` and `decimalInt F m` use the value from `ofRatWith`.
  Round trips coincide with storage exactness in every mode. For binary,
  `binary_exactInt_iff` and `binary_neighborExact_iff` connect the
  [packed integer laws](finite-integers.md) to the core view. The binary
  interval and uniqueness results assume `prec ≤ emax`, as in the
  standard interchange formats.
- Exact neighbors imply collision freedom for these rounded conversions
  in every mode. Under nearest-even, the first missing integer on either
  side rounds to the endpoint. Thus a centered interval of radius `r`
  is collision-free exactly when `r < b^p`. For binary this agrees with
  `Binary.unique_radius_iff` on packed words. The interval theorem does
  not classify each isolated exact integer outside it.
- `checkedDecimalInt` uses [decimal](../../numerics/ieee754-decimal.md)
  `ofRat?`. It rejects the gaps, so every exact input, including each
  endpoint, is collision-free.
- `checkedFixedInt` uses [Q](../../numerics/fixed-point.md) `ofRat?`.
  `fixed_round?_eq_checked` identifies it with checked rounding in every
  mode on integer inputs. The bounds are the ceiling of the scaled minimum
  and the floor of the scaled maximum. Every integer between them is
  collision-free. Either endpoint lacks an exact neighbor. Wrapping and
  saturating conversions have different policies.

## Tapered precision in posits

For the [2022 posit](unum-type-iii.md) of width `n ≥ 2`, `posit_checked`
reduces exactness to success of `Posit.ofRat?`. Checked conversion is
collision-free exactly on this image. `positInt` uses `Posit.roundRat`
with the standard's decision threshold. It round-trips exactly the same
integers. The threshold need not be an arithmetic midpoint.

The integer image is symmetric and bounded in magnitude by `2^(4(n−2))`.
For eight bits, `posit8_exactIntRange` certifies the maximal run from −16
through 16. Threshold rounding sends 17 to 16, while checked conversion
rejects 17. The values ±20 and 2²⁴ are exact. A single uniform precision
would miss the change in spacing at 16.

## Check the proofs

From the repository root, build the [examples](../../../../Silmaril/Numeric/Approx/Integer/Tests.lean)
and [posit examples](../../../../Silmaril/Numeric/Approx/Integer/Posit/Tests.lean)
with their proof dependencies using the pinned toolchain.

```sh
lake build --wfail +Silmaril.Numeric.Approx.Integer.Tests +Silmaril.Numeric.Approx.Integer.Posit.Tests
```
