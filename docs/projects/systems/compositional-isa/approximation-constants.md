# Real constants, rounding and enclosures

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

## Unum enclosures and posit rounding

Import [Constants.Unum.Thms](../../../../Silmaril/Numeric/Approx/Constants/Unum/Thms.lean)
for the additional theorems. The executable operations are in
[Constants.Unum.Defs](../../../../Silmaril/Numeric/Approx/Constants/Unum/Defs.lean).

```lean
module
import Silmaril.Numeric.Approx.Constants.Unum.Thms
meta import Silmaril.Numeric.Approx.Constants.Unum.Defs
open Silmaril.Numeric.Approx.Constants

#eval (Constant.pi.bounds.typeI? ⟨1, 1⟩).map (·.kind)
#eval (Constant.pi.posit 8).toRat?
#eval (Constant.tau.bounds.posit? (n := 3) (by decide)).map (·.toRat?)
#eval decide (Constant.tau.bounds.PositBest 3 3)
#check Constant.pi.posit_nearest 32
```

### Type I and II return enclosures

`i.typeI? E` and `i.typeII? E` use the rational midpoint to locate a
candidate word. The check compares **both** interval endpoints with the
boundaries of the decoded gap or ray. Equality at a boundary is allowed
because `i.Contains` excludes its endpoints. A point, an empty interval
or an interval extending past a boundary fails. No point is selected
from the enclosure.

Given a successful conversion `hw` on `c.bounds`, use
`(Interval.typeI_spec hw).mem c.contains` or
`(Interval.typeII_spec hw).mem c.contains`. The result is membership
of the real target in the shared enclosure. `Interval.Covered.not_point`
rules out singleton extraction. If both rational endpoint encodings
are already available and agree, use `Interval.typeI_agree` or
`Interval.typeII_agree` directly.

- [Type I](unum-type-i.md) uses the maximum field widths of the environment.
  `Constant.typeI_available` covers tag widths `(1,1)`, `(2,3)`, `(3,5)`
  and `(4,6)`. In `(1,1)`, π is in the gap `(3, 7/2)` and τ is in the
  ray above 6. The ray gives no finite upper bound. Finer fields may
  require a tighter input interval. For π the `(2,7)` check fails.
- [Type II](unum-type-ii.md) requires the caller's rational lattice.
  Read the returned word with `E.decode`. `Interval.typeII_unique`
  gives uniqueness in that environment. With the eight-bit table
  `1, 2, …, 32`, π has code `0x45`, the gap `(3, 4)`.
  With the four-bit table `1, 2`, it belongs to the ray above 2.

### Type III has two different checks

For [posit](unum-type-iii.md) widths **8, 16, 32, 64 and 128**, `c.posit n`
is total for all five constants. `c.posit_spec n` proves standard rounding,
`c.posit_nearest n` proves strict optimality by represented value, and
`c.posit_error n` bounds the absolute error by less than
`2^(c.binade - (n - 4))`. This half-spacing formula is specific to
these targets and widths.

For any width `n ≥ 2`, `i.posit? h` checks the positive standard rounding
cell. It requires `0 ≤ i.lo < i.hi`. `Interval.posit_spec` gives the real
target's strict position relative to the appended-bit thresholds, the
decoded rational and its absolute error bound. The outer cells include
saturation. `PositInterior.unique` proves uniqueness and
`PositInterior.roundRat` connects the real cell to the standard rational
rounder. A threshold at an excluded endpoint is harmless. For a known
rational threshold tie, use `Posit.roundRat_threshold` for the even word.

Separately, `decide (i.PositBest n p.bits.toNat)` checks the arithmetic
midpoints around a positive candidate `p`. `Interval.posit_nearest` then
compares it with **all** finite values, including zero and negative values.
The candidate can differ from the standard result. At width 3, τ lies
above the decision threshold 4 between 1 and 16, but below their
arithmetic midpoint 8.5. Standard rounding selects 16. The
[regressions](../../../../Silmaril/Numeric/Approx/Constants/Unum/Tests.lean)
prove that 1 is strictly closer and is the unique nearest value.

A failed distance check gives no optimality conclusion. An interval
crossing a standard threshold gives `none`, as for π at width 160.
These posit checks cover positive targets and candidates only. They
do not refine the interval or claim an answer for a target at a tie.

## Check the proofs and regressions

Run in Bash at the repository root with the pinned dependencies.

```sh
lake build --wfail +Silmaril.Numeric.Approx.Constants.{Defs,Thms,Tests} \
  +Silmaril.Proofs.Numeric.Approx.Constants.{Binary,Decimal,Distance,Enclosures,Fixed,Formats} \
  +Silmaril.Numeric.Approx.Constants.Unum.{Defs,Thms,Tests} \
  +Silmaril.Proofs.Numeric.Approx.Constants.Unum.{Enclosure,Rounding,Nearest,Formats}
```
