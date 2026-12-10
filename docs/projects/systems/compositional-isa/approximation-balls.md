# Closed approximation balls

Import [Ball.Thms](../../../../Silmaril/Numeric/Approx/Ball/Thms.lean) and open
`Silmaril.Numeric.Approx`. The [definitions](../../../../Silmaril/Numeric/Approx/Ball/Defs.lean)
use the [shared numeric views](approximation-core.md).

## Choose the geometry

`Ball C R` stores a center and a radius. For `b : Ball C R`,
`b.interpret read` applies `read : C → X` to the center and `toReal` to the
radius. Use `id` for a center already in the desired space, or `toReal` for
a finite real encoding. For the resulting `a : Ball X ℝ`, membership in
`a.points d` means `d x a.center ≤ a.radius`.

* `points_dist` gives Mathlib's closed ball in a pseudometric space. A negative
  radius is empty. A zero radius forces equality in a metric space. Distinct
  points can have distance zero in a pseudometric space.
* `mem_iff_norm` gives the test `‖x - a.center‖ ≤ a.radius`. For multiple
  norms, pass `fun x y => p (x - y)` explicitly or choose a local seminormed
  group or ring structure for the arithmetic theorems.
* `subset` uses a triangle inequality in the indicated direction, without
  symmetry. `mapsTo` transports members to another space or distance with
  radius `L * a.radius`. Prove `0 ≤ L` and the Lipschitz bound relative to
  the given center on the input ball.

## Compose and store bounds

For centers `a, b` and radii `r, s`, the following bounds apply to **every**
pair of members. They require no distinguished exact input.

| Operation | Output center | Radius | Mathlib assumption |
| --- | --- | --- | --- |
| `add_mem` | `a + b` | `r + s` | `SeminormedAddCommGroup` |
| `mul_mem` | `a * b` | `‖a‖ * s + r * ‖b‖ + r * s` | `NonUnitalSeminormedRing` |

The product expands the error as `a * (y - b) + (x - a) * y`, preserving
factor order. These laws cover ℝ, ℚ and ℂ. Vector addition needs no product.
Matrix multiplication needs a submultiplicative norm. `mulRadius_mono`
permits certified upper bounds on the norms and radii. `addRat` and `mulRat`
compute with exact rationals and commute with interpretation in ℝ.

To store an exact result ball with center `c` and radius `r`, use
`subset_interpret` with a new stored center `a` and radius `s`. Prove

```text
r + dist c (read a) ≤ toReal s
```

This includes exact storage and outward rounding. Omitting the displacement
can lose points even if the old radius is rounded upward. Nearest rounding
of the radius alone does not provide the inequality.

`PreBall X C R` also records the mathematical `center : X` and separates it
from `approxCenter : C`. Its `stored` projection uses the approximate center.
`CertifiedBall d read R` extends the pre-ball with a nonnegative radius and
a proof that the mathematical center lies in the interpreted stored ball.
Use `ofMem` to build one from pseudometric membership. Its `map`, `add`
and `mul` constructors propagate the proof. `store` changes representations
under the same displacement check.

## Scalar observations

For two `GeneralView` fields, `enclose b` uses the standard real distance.
Both fields and every member must be finite. An infinity or NaN in either
field produces an empty enclosure. Signed zeros have the same observation.
`enclose_subset` checks both finite interpretations and the displacement
budget. For finite carriers, `enclose_zero` identifies the singleton.

With `GeneralExactView _ ℚ` for the point and each field, `b.contains x`
tests membership using rational arithmetic. `contains_iff` proves agreement
with `toValue x ∈ enclose b`, including rejection of all special values.
The test makes no assumption that the carriers share an encoding.

## Read, compute and round outward

Import [Ball.Binary.Thms](../../../../Silmaril/Numeric/Approx/Ball/Binary/Thms.lean)
for binary radius storage and the [format instances](approximation-formats.md).
These include binary interchange, decimal floating point, supported x87
register images, F32, F64 and fixed-point values.

1. Use `b.toRat?` to read both scalar fields. It succeeds exactly when
   both represent the returned rationals and the radius is nonnegative.
   `enclose_toRat?` gives equality of the two enclosures.
2. Use `addRat` or `mulRat` on these exact balls. `addRat_mem` and
   `mulRat_mem` apply to arbitrary **real** members of the input enclosures.
3. Choose the next center `c` and the binary radius format `F`. Call
   `src.withBinaryRadius? F c`. The supplied center is preserved bit for bit.
   If its exact value is `q`, the required radius is
   `src.radius + |src.center - q|`. The call returns `none` for a special
   center, a negative source radius or a required radius above
   `F.fmt.maxFinite`. Otherwise it rounds the required radius once toward
   positive infinity using `Binary.ofRatWith`.

`enclose_subset_withBinaryRadius?` proves containment on success.
`withBinaryRadius?_readback` guarantees another exact read and bounds the
displacement plus original radius by the decoded radius. The conversion
returns the encoded fields without IEEE flags. It does not select or
certify a particular center rounding mode.

For a complex or vector center, use `Ball.ratRadius?` on the radius alone.
`ratRadius?_eq_some_iff` certifies its exact finite value and sign.
`binaryRadius_outward` and `widen` justify directed storage of a rational
upper bound in any center space. An irrational radius needs a proved
rational upper bound for this conversion.

## Verify

Run the [examples](../../../../Silmaril/Numeric/Approx/Ball/Examples.lean)
and [binary examples](../../../../Silmaril/Numeric/Approx/Ball/Binary/Examples.lean)
with the proof modules and the repository's pinned dependencies.

```sh
lake build --wfail +Silmaril.Numeric.Approx.Ball.Defs \
  +Silmaril.Proofs.Numeric.Approx.Ball.Arithmetic \
  +Silmaril.Proofs.Numeric.Approx.Ball.Membership \
  +Silmaril.Numeric.Approx.Ball.Thms +Silmaril.Numeric.Approx.Ball.Examples \
  +Silmaril.Numeric.Approx.Ball.Binary.Defs \
  +Silmaril.Proofs.Numeric.Approx.Ball.Binary.Storage \
  +Silmaril.Numeric.Approx.Ball.Binary.Thms +Silmaril.Numeric.Approx.Ball.Binary.Examples
```
