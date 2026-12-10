# Approximate complex numbers

`Silmaril.Numeric.Approx.Rect α` stores two values of the same type.
The constructor and projections preserve the original representations.
Equality of packed pairs compares bits, including NaN payloads and zero signs.

```lean
import Silmaril.Numeric.Approx.Complex.Thms
import Silmaril.Numeric.Ieee754.Defs

open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

example : Rect ℚ := rect[0.1, -2.5]
example : Rect Binary32 := Rect.imaginary 1.25
example : Rect Binary64 := rect[0.125, -0.0]
```

Give the pair an expected type. The scoped notation expands to `Rect.mk`.
A bare scientific literal at type `Rect α` uses the scalar literal on the
real axis and scalar zero on the imaginary axis. `imaginary` reverses these
roles. Lean elaborates the digits and exponent directly. The scalar type
determines whether the value is exact or rounded. Negating a pair negates
**both** components, including a packed zero. Use the constructor to specify
their signs independently.

## Interpretation

The [point views](approximation-core.md) determine the available operations.

* With `RealView α`, `toComplex` gives the mathematical number and
  `exact (κ := …)` projects both components to an exact carrier.
* With `GeneralView α`, `components` retains the two independent numeric
  or exceptional observations. `toComplex?` succeeds exactly when both
  are finite. It forgets zero signs.
* With `GeneralExactView α κ`, `exact? (κ := κ)` projects both finite
  components or fails. `exact?_coherent` proves that interpreting the
  result agrees with `toComplex?`, including failure.

## Finite arithmetic

For rational pairs, `add`, `sub`, `mul`, `conj`, `scaledMul` and
`scaledDiv?` agree with the corresponding mathematical operations.
Division rejects a zero divisor. Normalization divides each operand by
the maximum absolute component, using 1 for the zero pair.
`normalized_max` and `normalized_normSq` prove that a nonzero normalized
pair has maximum absolute component 1 and squared length in [1, 2].
Division multiplies by the conjugate of the normalized divisor, divides
by its squared length and restores the scale ratio.

These are executable reference algorithms with arbitrary-precision rational
intermediates. The bounds explain which products and denominator are
controlled by normalization. They give no stability or range guarantee
for a translation that rounds every step, particularly the scale factors.

## Check

```sh
lake build --wfail +Silmaril.Proofs.Numeric.Approx.Complex.Finite +Silmaril.Numeric.Approx.Complex.Checks
```

## Packed results and disks

Import `Silmaril.Numeric.Approx.Complex.Bounds.Thms` for the
[format instances](approximation-formats.md), [closed balls](approximation-balls.md)
and the following API. `Rect.f32` and `Rect.f64` transport a binary pair
to the corresponding F32 or F64 words with all bits intact.

```lean
open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

example : Rect F32 := Rect.f32 rect[1.25, -0.0]
example : Ball (Rect F64) ℚ := ⟨Rect.f64 rect[1.0, -2.0], 0.125⟩
example : Option (Rect (Result Binary64)) :=
  Rect.Op.div.run? .binary64 .nearestTiesToEven
    (rect[1.25, -2.5] : Rect Decimal32) rect[0.5, 0.25]
```

`Op.run?` reads the **represented** inputs. It rejects a nonfinite
component or a zero divisor. All four operations use the exact rational
path and deliver each final component once. The two sets of IEEE scalar
flags are available separately. Exact zero becomes positive zero.
Final overflow may produce infinity. This contract excludes input
conversion error and makes no claim about the flags or zero signs
of a sequence of scalar operations.

* `round_exact` gives rational recovery and empty flags on the format
  grid for all five modes.
* `lift_error` combines any two applications of a scalar
  `Formats.ErrorContract` into a disk around the represented result.
* `run_error` specializes this to binary nearest-even when **both exact
  output components** are within the finite range. The Euclidean radius
  is the square root of the sum of the squared [scalar budgets](rounding-precision.md).
  Each axis uses its own normal or subnormal bound.
* `mem_disk` encloses a rectangle of real balls. `disk_projections`
  bounds each component by the disk radius. The disk can contain points
  outside the original rectangle.
* `containsFinite_iff` verifies a rational squared-distance test for a
  stored center and a query, possibly of different scalar types. The
  radius must have a finite exact rational view. Negative radii and
  nonfinite coordinates reject. Boundary points belong to the closed disk.

Use `Ball.add_mem` and `Ball.mul_mem` on the interpreted complex disks
to propagate uncertainty in the operands. `Ball.subset_recenter` pays
for the additional displacement when the computed center is rounded.

```sh
lake build --wfail +Silmaril.Proofs.Numeric.Approx.Complex.Bounds.Error +Silmaril.Numeric.Approx.Complex.Bounds.Checks
```
