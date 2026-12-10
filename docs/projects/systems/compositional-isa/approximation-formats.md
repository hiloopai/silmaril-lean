# Approximation views for numeric formats

Import `Silmaril.Numeric.Approx.Formats.Thms` for the instances and laws.
The [definitions](../../../../Silmaril/Numeric/Approx/Formats/Defs.lean)
and [theorem header](../../../../Silmaril/Numeric/Approx/Formats/Thms.lean)
use the [core interpretation and comparison API](approximation-core.md).
Names below are relative to `Silmaril.Numeric` and `Approx.Formats`.

## Choose a carrier

| Carrier | Observation | Original representation |
| --- | --- | --- |
| [`Ieee754.Binary F`](floating-point.md) | General, via `datum` | All interchange bits, including signed zeros and NaN payloads |
| `Ieee754.F32`, `Ieee754.F64` | General, via `Binary32.equivF32` and `Binary64.equivF64` | Original `UInt32` or `UInt64` |
| [`Supported80`](x87-extended80.md) | General, via the x87 hardware datum | Unmodified `raw : Ieee754.X87Extended80` |
| [`Ieee754.Decimal F`](../../numerics/ieee754-decimal.md) | General, via `datum` | Signed coefficient and quantum, or a special value with its diagnostic |
| [`FixedPoint.Number F`](../../numerics/fixed-point.md) | Real, via the scaled signed or unsigned integer | Original word |

Use `(Approx.toGeneralExact x : Approx.General ℚ)` for an executable
observation with both infinities and one NaN. The exact view commutes with
`Approx.toValue`. Q words also have `Approx.toExact` views in ℚ, `Dyadic`
and `Exact.Decimal`. The F32 and F64 finite-view equivalences identify
exactly the successful results of their public `toRat?` decoders.

`datum_orderedEq` and `datum_orderedLT` agree with `Std.Datum.compareValue`.
Opposite zero signs compare equal. Every comparison with a NaN is unordered,
including equality with itself. Structural equality still distinguishes
encodings. The numeric view alone cannot recover payloads, zero signs or
decimal cohort members.

### Check an x87 register image before observing it

`Supported80.ofRaw?` rejects unnormals, pseudo-infinities and pseudo-NaNs.
The raw carrier has no general view. `Supported80.ofRaw?_eq_some_iff`
guarantees identity of the original register on success, including for
pseudo-denormals. `Supported80.isNaN_iff` admits only genuine quiet and
signaling NaNs. Normalization and exception handling remain separate operations.

## Determine which finite values are possible

`format α` gives metadata. `LawfulFormat α` certifies both directions of
`finite_image` for the carriers above. A finite real is in the core's
`Representable` image exactly when it is the cast of a rational on the
advertised grid. For a rational input use `rational_image` directly.

* `Floating` takes a radix b ≥ 2, maximum precision p ≥ 1 and inclusive
  normal leading exponents emin through emax. Quantum exponents run from
  qmin = emin − p + 1 to qmax = emax − p + 1. A finite magnitude is
  n bᵏ with 0 ≤ n < bᵖ and qmin ≤ k ≤ qmax. `Contains.magnitude_le`
  bounds it by (bᵖ − 1) b^qmax. `Contains.multiple` places every signed
  value on the b^qmin lattice. Normal spacing can be larger.
* `digitsAt e` counts available digit positions at leading exponent e.
  It is p in the normal range, e − qmin + 1 below emin down to qmin, and
  zero outside the nonzero range. `significand_lt` bounds the coefficient
  at any admissible quantum below the next radix power. Trailing zero
  positions count toward capacity.
* `Quantized` takes inclusive integer bounds and a positive rational step.
  For Q words these are the storage bounds and 2^(−fracBits).
  `Contains.bounds` gives the scaled endpoints.

## Apply an error law

`ErrorContract run permitted target budget` guarantees success, a finite
observation and absolute rational error within the budget on the permitted
inputs. `ErrorContract.real` transports it to real observations.

| Law | Operation and hypotheses | Guarantee |
| --- | --- | --- |
| `binary_exact`, `decimal_exact` | `ofRatWith`, any mode, on the destination grid | Exact datum, no flags |
| `binary_error` | Packed `Binary.ofRatWith`, nearest-even, gradual underflow, tininess after rounding, magnitude ≤ maxFinite | [Precision.errorBound](rounding-precision.md) |
| `roundQ_error` | `Std.roundQ` with the same mode and range, either tininess policy | Same bound for the datum, including extended or reduced x87 precision |
| `rescale_error` | Checked Q rescaling, either nearest mode, rounded coefficient within destination bounds | At most half a destination step |

Below the least normal, the binary budget is half the least subnormal.
Otherwise it is the input magnitude times 2^(−p). The branch uses the
exact input even when the result rounds to zero or up to the least normal.
These laws give no error estimate for overflow, flushing subnormals, or
arbitrary arithmetic on the carriers. The x87 rounding law concerns
value-level delivery and makes no claim about an instruction sequence.

## Opt in to dyadic, decimal and double-double views

Import [`Silmaril.Numeric.Approx.Formats.ExactViews.Thms`](../../../../Silmaril/Numeric/Approx/Formats/ExactViews/Thms.lean)
for the additional instances and conversion laws. The namespace remains
`Silmaril.Numeric.Approx.Formats`.

* For `Binary F`, `F32`, `F64` or `Supported80`, use
  `(Approx.toGeneralExact x : Approx.General Dyadic)` or
  `(Approx.toGeneralExact x : Approx.General Exact.Decimal)`.
  The finite branch uses the [checked dyadic projection](exact-values.md).
  `binary_dyadic` and `extended_dyadic` prove it always succeeds there.
  The decimal view embeds that dyadic exactly.
* For `Ieee754.Decimal F`, the general decimal view uses the carrier's
  `toExact?` on its finite branch. There is no general dyadic view of
  decimal data since values such as 0.1 have no finite binary expansion.
* For a [double-double pair](double-double.md), call
  `FiniteDoubleDouble.ofRaw?`. A nonfinite word in either position causes
  rejection. Success keeps both words unchanged and gives a `RealView`
  of their exact sum, with `ExactView` instances for ℚ, `Dyadic` and
  `Exact.Decimal`. The `raw_toRat?`, `raw_toDyadic?` and `raw_toDecimal?`
  laws agree with the pair's public projections. No normalization or
  fixed precision is assumed. For example, the words 1 and 2⁻²⁰⁰ retain
  both nonzero bits in the exact sum.

The general projections preserve both infinities and the unordered NaN
observation. `GeneralExactView.coherent` proves agreement with
`Approx.toValue`. The original carriers retain the representation details.

### Additional error contracts

`decimal_error F mode` applies to `Ieee754.Decimal.ofRatWith` when
the input magnitude is at most the largest finite decimal. The input
quantum is 10 raised to `Decimal.qexp F |q|`, clamped at the subnormal
cutoff. `decimalBudget` gives half a quantum in either nearest mode
and one quantum in the three directed modes. The common contract uses
a non-strict inequality. The underlying `Decimal.RoundSpec.error`
also proves strict directed bounds and the direction of rounding.

`doubleDouble_error` applies to `DoubleDouble.Checked.ofRat` followed
by `FiniteDoubleDouble.ofRaw?` when |q| is at most the largest finite
binary64 magnitude. The budget is max(2⁻¹⁰⁶ |q|, 2⁻¹⁰⁷⁵).
This is a conversion guarantee. It assigns no uniform spacing to pairs.

## Check

The [regressions](../../../../Silmaril/Numeric/Approx/Formats/Tests.lean)
cover special values, checked decoding, subnormal cutoffs, a rounding tie,
overflow and exact views. From the repository root with the pinned toolchain,
run the following in Bash.

```sh
lake build --wfail +Silmaril.Numeric.Approx.Formats.{Defs,Thms,Tests} \
  +Silmaril.Proofs.Numeric.Approx.Formats.{Grid,Encoding,Values,Image,Rounding}
```

Check the downstream [exact-view regressions](../../../../Silmaril/Numeric/Approx/Formats/ExactViews/Tests.lean)
and both proof modules with the following command.

```sh
lake build --wfail +Silmaril.Numeric.Approx.Formats.ExactViews.{Defs,Thms,Tests} \
  +Silmaril.Proofs.Numeric.Approx.Formats.ExactViews.{Scalar,Conversion}
```
