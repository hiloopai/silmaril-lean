# Correctly rounded real constants

Import [Constants.Defs](../../../../Silmaril/Numeric/Approx/Constants/Defs.lean)
for values or [Constants.Thms](../../../../Silmaril/Numeric/Approx/Constants/Thms.lean)
for the guarantees. Open `Silmaril.Numeric.Approx.Constants`.

```lean
module
import Silmaril.Numeric.Approx.Constants.Thms
meta import Silmaril.Numeric.Approx.Constants.Defs
open Silmaril.Numeric.Approx.Constants

#eval Constant.pi.f32.bits.toNat
#eval Constant.pi.bounds.binary? .binary128
#eval Constant.pi.decimal .decimal64
#check Constant.pi.f32_spec
#check Constant.pi.binary32_spec.rounded
```

## Which value do I get?

`c.real` and `toReal c` denote the Mathlib real. The executable paths use
exact rationals throughout. These are the encodings and coefficients checked
in [Tests](../../../../Silmaril/Numeric/Approx/Constants/Tests.lean).

| Name | Real target | F32 bits (hex) | F64 bits (hex) | Q4.12 coefficient |
| --- | --- | --- | --- | ---: |
| `.e` | `Real.exp 1` | 402df854 | 4005bf0a8b145769 | 11134 |
| `.pi` | `Real.pi` | 40490fdb | 400921fb54442d18 | 12868 |
| `.tau` | `2 * Real.pi` | 40c90fdb | 401921fb54442d18 | 25736 |
| `.halfPi` | `Real.pi / 2` | 3fc90fdb | 3ff921fb54442d18 | 6434 |
| `.sqrt2` | `Real.sqrt 2` | 3fb504f3 | 3ff6a09e667f3bcd | 5793 |

`NearestValue x a r` identifies the finite [observation](approximation-core.md)
of the stored word `a` as the real cast of `r`. Its `best` field proves
strictly smaller absolute error than every **distinct finite numeric value**
representable by that carrier. `NearestValue.le` also covers equality.
It is possible for multiple words or decimal cohorts to represent one value.

## Choose a format

- `c.binary32` and `c.binary64` are packed interchange words. `c.f32`
  and `c.f64` transfer the same bits to the respective scalar carriers.
  `c.bounds.binary? F` checks other interchange formats. `c.binaryOK`
  proves agreement for E5M2, bfloat16, binary16/32/64/128 and the x87
  extended grid. `c.binary_error` gives error **strictly below**
  `2^(c.binade - precision)` for those formats. For π this is
  `2^-23` in binary32 and `2^-52` in binary64.
- `c.extended80` is a canonical x87 image. `c.supported80_spec`
  compares its hardware value with all finite observations of
  `Formats.Supported80`. The precision is 64 significand bits.
- `c.decimal F` uses the nearest-even rational rounder's lower-endpoint
  cohort. `c.decimal_spec` proves strict numerical optimality and error
  below `1 / (2 * 10^(precision - 1))` for decimal32/64/128.
  This API makes no claim about flags, preferred exponents or BID/DPD bits.
- `c.bounds.fixed? F` uses the caller's storage and fractional width.
  `Interval.fixed?_isSome` gives the exact success criterion. Both endpoints
  must round to the same coefficient, which must fit in storage.
  `Interval.fixed_spec` proves agreement with nearest-even integer rounding
  of the scaled real and error below half a step. Q4.12 stores the coefficient
  divided by 4096, with error below 1/8192. Q1.15 rejects all five.
- Without a bounded destination precision, use `c.real`, the open rational
  interval `c.bounds`, or its rational midpoint. `c.midpoint_error` gives
  error below `10^-38`. No nearest rational is asserted. For any rational
  center `r`, `c.mem_ball r` locates the target in the closed
  [ball](approximation-balls.md) of radius `c.bounds.error r`.
  Dense exact carriers have no format-imposed rounding cell.

## How the certificate works

[Enclosures](../../../../Silmaril/Proofs/Numeric/Approx/Constants/Enclosures.lean)
proves `c.contains`. Mathlib's half-angle bounds for π check 66 successive
square inequalities in each direction. An integer square root supplies
candidate witnesses. The proof of e uses Mathlib's exponential series with
its remainder bound. Squaring the positive endpoints bounds √2. Scaling
the bounds for π gives τ and π/2 before any rounding.

For an arbitrary `i.Contains x`, `Interval.error_lt` bounds the error of
any rational `r` by the larger endpoint distance. To prove optimality,
`Interval.closer` uses the fact that equal distances to two distinct
numbers occur only at their midpoint. Weak optimality at both endpoints
therefore gives strict optimality everywhere inside. The binary proof uses
the [precision theorems](rounding-precision.md) and identifies the result
with `Grid.RoundMag .nearestTiesToEven` on the **real** target.

Endpoint ties use the destination's even significand or coefficient. An
interior tie between distinct values cannot pass the agreement check.
A rejected check can mean the bounds need tightening. The optional
converters reject empty intervals. Binary additionally requires the
whole interval to lie between zero and the largest finite magnitude.
Fixed point accepts negative intervals and checks range after rounding.
For an exactly known rational tie, use the destination rational rounder
directly. These open certificates do not handle singleton intervals or
refine themselves when the requested precision exceeds their resolution.

## Check the proofs and regressions

Run in Bash at the repository root with the pinned dependencies.

```sh
lake build --wfail +Silmaril.Numeric.Approx.Constants.{Defs,Thms,Tests} \
  +Silmaril.Proofs.Numeric.Approx.Constants.{Binary,Decimal,Distance,Enclosures,Fixed,Formats}
```
