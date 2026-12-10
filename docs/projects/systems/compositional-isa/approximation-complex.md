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
