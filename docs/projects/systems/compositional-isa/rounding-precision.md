# Nearest-even precision and binary64 multiplication

[Precision.Thms](../../../../Silmaril/Numeric/Ieee754/Precision/Thms.lean)
uses the [standard binary grid](../../../../Silmaril/Numeric/Ieee754/Std/Round.lean).
[Precision.Binary.Thms](../../../../Silmaril/Numeric/Ieee754/Precision/Binary/Thms.lean)
connects it to packed interchange words. Both use the namespace
`Silmaril.Numeric.Ieee754.Precision`. Inputs are exact rational magnitudes,
with a separate sign. See [IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/)
§§3.3, 4.3 and 7.4–7.5.

## Comparing errors

Let `x` be the exact magnitude and `r` the nearest-even grid result.
`half_quantum` bounds the absolute error for positive inputs by half the
spacing at `x`. For finite delivery, `finite_error` identifies `r` in
`Std.RoundSpec` when `0 ≤ x ≤ maxFinite`. `ofRatWith_error` specializes
this to packed conversion. `signed_error` transfers the distance to either sign.

| Format | Least normal | Relative bound at or above least normal | Absolute bound below least normal |
| --- | --- | --- | --- |
| binary64 | 2⁻¹⁰²² | 2⁻⁵³ | 2⁻¹⁰⁷⁵ |
| x87 full precision | 2⁻¹⁶³⁸² | 2⁻⁶⁴ | 2⁻¹⁶⁴⁴⁶ |
| binary128 | 2⁻¹⁶³⁸² | 2⁻¹¹³ | 2⁻¹⁶⁴⁹⁵ |

The split uses the exact input, so it covers rounding to zero or across the
normal boundary. `errors_ordered` compares actual distances for a common
input on the three nested grids, before overflow. `direct_le` compares direct
rounding with rounding any nonnegative approximation to the same target.

For a double-double candidate with exact magnitude `c = |hi + lo|`,
`nearest_le` requires a proof of `g.Rep c`. Two finite binary64 components
alone do not supply that proof for binary128. Alternatively, use `direct_le`
on the rounded candidate, or compare a separately proved residual bound with
`errorBound`. A smaller upper bound alone does not order actual errors.

## Computing a product before conversion

`product_rep` adds significand widths and least quantum exponents.
`mul_via_binary128` covers all finite binary64 operands (106 bits suffice).
`mul_via_x87Extended` covers binary64 × binary16 (64 bits suffice).
Both check the maximum product separately. The intermediate is exact with
empty flags, and final binary64 delivery agrees with direct multiplication in
any rounding direction, including underflow, overflow and signed zero.
`mulWith_via_binary128` gives equality of the packed result and flags.

For another operation, prove that its exact finite magnitude is on the
intermediate grid and at most its maximum finite value, then apply
`roundQ_exact`. If the intermediate is inexact, equivalence needs a separate
proof that it rounds to the same target, including the tie decision.

[Kernel tests](../../../../Silmaril/Numeric/Ieee754/Precision/Tests.lean)
give two failures on finite binary64 inputs. In both, the intermediate lands
on a midpoint and the second nearest-even rounding gives 1.

| Operation | Intermediate | Direct binary64 |
| --- | --- | --- |
| 1 + (2⁻⁵³ + 2⁻⁶⁵) | x87 | 1 + 2⁻⁵² |
| fused (1 + 2⁻²⁷)(1 − 2⁻²⁷) − 2⁻¹¹⁵ | binary128 | 1 − 2⁻⁵³ |

The distance bounds concern finite values only. The product theorems use the
standard default flags. They exclude NaN and infinite inputs, traps, x87
precision control and noncanonical x87 encodings. No hardware instruction or
performance claim follows.

```sh
lake build --wfail +Silmaril.Numeric.Ieee754.Precision.Binary.Thms +Silmaril.Numeric.Ieee754.Precision.Tests
```
