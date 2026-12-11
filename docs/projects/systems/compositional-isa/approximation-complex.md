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

Import `Mathlib.Analysis.Complex.Basic` for the complex normed field.
Use `Ball.add_mem` and `Ball.mul_mem` on the interpreted complex disks
to propagate uncertainty in the operands. `Ball.subset_recenter` pays
for the additional displacement when the computed center is rounded.

```sh
lake build --wfail +Silmaril.Proofs.Numeric.Approx.Complex.Bounds.Error +Silmaril.Numeric.Approx.Complex.Bounds.Checks
```

## Exceptional values and branch cuts

Import `Silmaril.Numeric.Approx.Complex.Profiles.Thms`. Select the
observation and operation explicitly. There is no default complex
floating-point multiplication or division instance.

| API | What it computes |
| --- | --- |
| `components` | Independent scalar observations. A NaN on one axis leaves the other visible. |
| `scalarMul`, `scalarDiv` | The ordinary rectangular formulas with a packed nearest-even operation at each step, without FMA or exceptional recovery. |
| `sphere` | One infinity if either axis is infinite, even alongside NaN. Otherwise a finite rational pair or an unordered result. |
| `Sphere.mul`, `Sphere.div` | Exact finite arithmetic and the infinity properties of C11 Annex G.5.1 ¶4. Apply `Sphere.round` for final scalar rounding and reclassification. |
| `cproj` | Packed C11 projection. Infinity becomes positive real infinity and imaginary zero with the original imaginary sign bit. All other pairs are bitwise unchanged. |
| `axisSqrt?` | Square root on the finite real axis. Rejects nonzero imaginary parts and nonfinite inputs. |

[IEEE 754-2019](https://doi.org/10.1109/IEEESTD.2019.8766229) §§4–7
applies to the scalar operations. The straight-line formulas are a
comparison algorithm. They can lose residuals or overflow internally.
`scalarMul_agrees` requires the four cross products on the scalar grid.
`scalarDiv_agrees` also requires both squares, their sum, and both
numerators on the grid and a nonzero divisor. The conclusions compare
both component observations with the single-rounding reference. They
allow rounding of the final result and ignore flags and zero signs.

[ISO/IEC 9899:2011, public draft N1570](https://www.open-std.org/jtc1/sc22/wg14/www/docs/n1570.pdf)
§§7.3.3, 7.3.8.3, 7.3.9.5 and Annex G.3, G.5.1, G.6, G.6.4.2
describe the C conventions used here. Before rounding, finite
division by infinity gives zero, and nonzero finite division by zero gives infinity.
The sphere model chooses an unordered result for zero times infinity,
zero divided by zero, infinity divided by infinity and unordered operands.
This policy discards direction, zero signs, NaN details and exceptions.
It does not model a full C implementation, floating environment or
`CX_LIMITED_RANGE` pragma. The choice of finite rounding is explicit.

Keep the original words for branch cuts. For `-a ± i0` with positive
`a`, `cutRoot_sq` and `cutRoot_ne` establish distinct square roots
of the same complex value. `cut_delivery` connects the packed result,
after undoing the imaginary sign, to the scalar nearest-even specification
for √a. At the origin the real zero is positive and the imaginary zero
keeps its sign. No off-axis transcendental accuracy is claimed.

```sh
lake build --wfail +Silmaril.Proofs.Numeric.Approx.Complex.Profiles.Agreement +Silmaril.Proofs.Numeric.Approx.Complex.Profiles.Values +Silmaril.Numeric.Approx.Complex.Profiles.Checks
```

## Executable disk arithmetic and literal lifts

Import `Silmaril.Numeric.Approx.Complex.Disks.Thms`. A `RatDisk` is a
`Ball (Rect ℚ) ℚ`. Its `read` interpretation uses Euclidean distance.

```lean
open Silmaril.Numeric.Approx Silmaril.Numeric.Ieee754

example : Option (Ball (Rect Binary32) ℚ) :=
  RatDisk.round? .binary32 .nearestTiesToEven ⟨rect[0.1, -0.25], 0⟩
```

Here the digits denote exact rational components. The zero radius applies
**before** conversion. `store?` adds the sum of the absolute component
displacements to the input radius. It succeeds precisely for a nonnegative
radius and a finite new center. `round?` selects that center by binary
conversion. `recover?` reads a stored center back for further arithmetic.
The subset theorems cover the entire source disk, including its boundary.

To preserve literal zero signs, use `RatDisk.literal? Binary64 l` with a
pair of [signed literal inputs](approximation-literals.md). This applies the
carrier's scientific notation and negation on each axis. `literal?_axes`
identifies the radius with the sum of the two scalar literal-ball radii.
`literal?_sound` certifies the executable membership test on the exact input.
The radius is rational and can exceed the Euclidean displacement.

For disks centered at $u,v$ with radii $r,s ≥ 0$, write
$U(z)=|\Re z|+|\Im z|$ and $L(z)=\max(|\Re z|,|\Im z|)$.
`norm_bounds` proves $L(z) ≤ |z| ≤ U(z)$.

* `add` and `sub` use radius $r+s$.
* `mul` uses $U(u)s+rU(v)+rs$.
* `div?` succeeds exactly when both radii are nonnegative and the
  divisor disk excludes zero. The executable guard checks $s^2<|v|^2$.
  For $q=u/v$, the radius is $(r+U(q)s)/g$, where
  $$g=\max\!\left(L(v)-s,\frac{|v|^2-s^2}{U(v)+s}\right).$$
  `gap_bound` gives $0<g≤|v|-s$. Rationalizing the difference avoids
  computing a square root and admits disks that neither coordinate
  alone separates from zero. `div?_mem` proves every divisor is nonzero
  and every possible quotient lies in the result.

These radii are sufficient bounds. Tightest enclosing disks and
fixed-width radius arithmetic are outside this API.

```sh
lake build --wfail +Silmaril.Proofs.Numeric.Approx.Complex.Disks.Arithmetic +Silmaril.Numeric.Approx.Complex.Disks.Checks
```
