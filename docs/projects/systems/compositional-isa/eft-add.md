# Error-free addition of two packed binary words

[FastTwoSum and TwoSum](../../../../Silmaril/Numeric/EFT/Add/Defs.lean)
return a pair of words whose **real sum** equals the exact sum of the inputs
under the conditions below. The high word is the ordinary packed addition.
Adding the words again in the same format can lose the low word.

## Using the transforms

Import [`Silmaril.Numeric.EFT.Add.Thms`](../../../../Silmaril/Numeric/EFT/Add/Thms.lean).
In `Silmaril.Numeric.EFT.Add`, both functions take two `Ieee754.Binary F`
and return a `Sum F` with fields `hi` and `lo`. The functions execute
unconditionally. For the theorems, start with `value? a = some x` and
`value? b = some y`. These equations exclude NaNs and infinities. Both
signed zeros denote rational zero.

| Function | Additional conditions for `_spec` and `_exact` | Alternative input conditions for `_of_le` |
| --- | --- | --- |
| `fastTwoSum a b` | `abs y ≤ abs x` and finite `a + b` | Same order and `abs (x + y) ≤ M` |
| `twoSum a b` | Finite `a + b` and finite `(a + b) - a`, either order | `abs x + abs y ≤ M` |

Here `M = F.fmt.maxFinite`. Supply finiteness as an equation such as
`value? (a + b) = some s`. No premise asks for an exact operation.
The finite-word conditions allow a sum slightly above `M` that rounds back
to `M`. In magnitude order, `recover_exact` supplies the second finiteness
proof for TwoSum.

For an expansion consumer, `_exact` identifies `value? z.lo` as
`some (x + y - s)`. The `_spec` and `_of_le` variants give
`z.Exact (x + y)`. From this proof use

- `.real` to obtain finite component values `h, l` and the equality
  `(h : ℝ) + (l : ℝ) = (x : ℝ) + (y : ℝ)`.
- `.tail_bound` with the input and low-word values to bound
  `abs l ≤ abs (x + y) * 2^(-p)`, where `p = F.fmt.prec`.
- The `Rounded` witness for the high word and `Rounded.nearest` to compare
  its distance with any signed grid candidate.

## Operations and proof

Every assignment below rounds separately to nearest, ties to even, in
the same interchange format. There is no fused operation, wider intermediate
or reassociation.

| FastTwoSum | TwoSum |
| --- | --- |
| `s = a + b` | `s = a + b` |
| `v = s - a` | `v = s - a` |
| `lo = b - v` | `u = s - v` |
| | `db = b - v` |
| | `da = a - u` |
| | `lo = da + db` |

The [packed bridge](../../../../Silmaril/Proofs/Numeric/EFT/Add/Packed.lean)
uses the standard delivery specification and [IEEE precision](rounding-precision.md).
The [grid proof](../../../../Silmaril/Proofs/Numeric/EFT/Add/Grid.lean)
aligns integer significands at the finer exponent to prove exact cancellation.
For a nearby rounded value, comparison with twice and half the operand
bounds the difference. When halving would cross the least quantum, the
difference fits on the subnormal lattice directly. Sums below the least
normal are exact on that lattice, so the relative bound still holds.

The [transform proof](../../../../Silmaril/Proofs/Numeric/EFT/Add/Transform.lean)
reuses [`DoubleDouble.sum_residual_rep`](../../../../Silmaril/Numeric/Ieee754/DoubleDouble/Thms.lean)
for representability of the residual. In magnitude order, recovery of
`s - x` is exact. If TwoSum rounds this subtraction inexactly, then
`abs x ≤ abs y` and `abs x ≤ abs s`. Apply ordered recovery to `s` and
`-x` to prove the subtraction forming `u` exact. The first rounding
error is at most `abs y / 2`, so the nearby-value argument applies to
`b - v`. The other correction is the negated residual of the rounding
that produced `v`. Their exact sum is the representable original residual.

## Boundaries

The [kernel examples](../../../../Silmaril/Numeric/EFT/Add/Tests.lean)
include two binary16 cases that distinguish the contracts.

- With `a = 3/8192` and `b = 1`, both `s` and `v` round inexactly.
  TwoSum combines corrections `-1/8192` and `1/2048`. FastTwoSum in
  this order loses the first correction.
- With `a = -48` and `b = 65504`, `s = 65472` is finite but the
  first subtraction overflows at `65520`. Reversing the inputs gives
  FastTwoSum the exact pair `(65472, -16)`.

All interchange precisions are covered, including subnormal inputs,
intermediates and outputs with gradual underflow. The value theorems make
no assertion about zero signs, NaN payloads or flags. They do not cover
flush-to-zero, other rounding modes, compiler rewrites, or normalization
of longer expansions.

## References and verification

- [IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/), §§3.3, 4.3.1, 5.4.1 and 7.4–7.5.
- [J. R. Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric Predicates*](https://www.cs.cmu.edu/~quake/robust.html), §2.3.
- [T. Ogita, S. M. Rump and S. Oishi, *Accurate Sum and Dot Product*](https://doi.org/10.1137/030601818), §3.

```sh
lake build --wfail +Silmaril.Numeric.EFT.Add.Thms +Silmaril.Numeric.EFT.Add.Tests
```
