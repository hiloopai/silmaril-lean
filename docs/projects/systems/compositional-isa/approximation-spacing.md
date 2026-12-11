# Spacing and neighbors

Import [Spacing.Thms](../../../../Silmaril/Numeric/Approx/Spacing/Thms.lean)
and open `Silmaril.Numeric.Approx.Spacing`. The
[definitions](../../../../Silmaril/Numeric/Approx/Spacing/Defs.lean)
also work without importing the proofs. For example, binary16 at one has
a smaller gap on the left.

```lean
open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Approx.Spacing

example : gapDown (⟨0x3c00⟩ : Binary16) = some (1 / 2048) ∧
    ulpAt (⟨0x3c00⟩ : Binary16) = some (1 / 1024) := by decide +kernel
```

## Choosing a query

| Query | Meaning |
| --- | --- |
| `sample? a` | Finite rational value, format step, and optional lower and upper finite values |
| `ulpAt a` | Positive step in the format's local scale |
| `gapDown a`, `gapUp a` | Positive distances to the strict finite neighbors in numerical order |
| `epsilon? a` | Upward gap if the supplied encoding denotes exactly one and has a finite successor |
| `isSubnormal? a` | Stored finite floating value with nonzero magnitude below the least normal |

`FiniteGrid` is optional and independent of `Formats.HasFormat`.
The [core](approximation-core.md) coherent rational view supplies
`read?`. For a `LawfulGrid`, a sample exists exactly when this view
is finite. Its neighbors belong to the image of that same view and no
value lies strictly between either neighbor and the input. A missing
neighbor certifies an endpoint. `gapUp_spec` and `gapDown_spec`
apply this contract to distances. NaNs, NaR and infinities have no
finite sample. Both zero signs denote the same point.

There is no default grid on the reals, rationals, arbitrary dyadics or
exact decimals. In particular, `rational_no_neighbors` excludes every
proposed adjacent pair on the full rational line, using the midpoint.

## Floating grids

`Radix` refines [Formats.Floating](approximation-formats.md) with
precision at least two and an exponent range containing zero.
`floating_lawful` uses the format's finite-image theorem. Instances cover
packed binary interchange, F32, F64, supported x87 hardware images and
decimal32/64/128. Unsupported x87 images have no such interpretation.
The hardware view normalizes pseudo-denormals. Decimal cohorts share one
sample regardless of the exponent stored with the coefficient.

For radix *b* and precision *p*, the normal threshold is
`b^emin` and the least subnormal is `b^(emin - p + 1)`.
At nonzero magnitude *m*, the step is
`b^max(emin - p + 1, floor(log_b m) - p + 1)`.
At zero use the least subnormal. `Radix.binary_exponent` and
`Radix.decimal_exponent` connect the exponent to the executable rounders.

* On the nonnegative side the upper finite gap, when present, equals the step.
  At a normal power of the radix above the least normal, the lower gap is
  the step divided by *b*. At the least normal both gaps equal the least
  subnormal. `Radix.at_power` gives both neighbors.
* Negative values reflect the samples and interchange the two directions.
  At maximum finite the step remains defined and the upper finite gap is
  absent. The negative endpoint has no lower finite gap.
* For a grid with both infinities, use `g.nextUp? (toGeneralExact a)`
  or `g.nextDown? (toGeneralExact a)`. They give strict extended neighbors.
  The outer neighbor of each finite endpoint is the corresponding infinity.
  From infinity only the inward direction exists. NaNs have neither neighbor.
  These queries return observations without payloads, flags or zero signs.

The low-level `g.sample` and extended queries take an **on-grid** input.
They do no validation or rounding. The adjacency theorems require
`g.Contains` or `g.ExtendedContains`. In the proof, every representable
magnitude in the local binade or decade is a multiple of its finest
quantum. Consecutive coefficients remain adjacent across a carry.
`contains_iff` identifies this grid with the bounded format metadata.

## Epsilon, error and tininess

`Radix.epsilon_adjacent` proves that the successor of one is
`1 + b^(1-p)`. The division-free relative error bound uses
`unitRoundoff = epsilon / 2`. For nearest-even conversion of an exact
rational *x* with `|x| ≤ maxFinite`, `binary_error` and `decimal_error`
certify a finite result *y* with

* `|y - x| ≤ |x| * unitRoundoff` if `|x| ≥ minNormal`,
* `|y - x| ≤ minSubnormal / 2` otherwise.

The branch uses the **exact input**. Binary reuses the
[precision bounds](rounding-precision.md) through `Radix.binary_bound`.
Decimal uses the [conversion bracket](../../numerics/ieee754-decimal.md)
and bounds its width by one quantum. These guarantees assume gradual
underflow and cover neither overflow nor directed rounding.

Stored subnormal classification, also called denormal classification,
excludes zero. A stored subnormal can be exact and raise no underflow
flag. Binary uses tininess before rounding at the exact magnitude, or
after rounding at the same precision with **unbounded exponent**.
Packed binary defaults to after rounding. Decimal uses before rounding.
Underflow also requires inexactness. For binary16 let *N* be the least
normal and *s* the least subnormal. Nearest-even delivers *N* for both
`N - s/4` and `N - s/2`. Both are tiny before rounding. Only the second
is tiny after rounding. The stored normal result alone cannot decide the flag.

## Uniform and tapered grids

`indexed_correct` applies to a strictly increasing mapping of an integer
interval with at least two points. You supply the inclusive limits and
the index of a finite value. The step convention uses the outward gap
(up at zero), falling back to the inward gap at an endpoint.

* For fixed-point words `fixed_ulp` gives the constant step `2^(-fracBits)`.
  Neighbors stop at the coefficient limits without wrapping. Signed Q1.15
  cannot encode positive one. `epsilon?` rejects a saturated candidate.
  `isSubnormal?` returns `none` for a quantized format.
* [2022 posits](unum-type-iii.md) use signed word order with the NaR
  index removed. The proof uses `Posit.nativeCompare_finite` for every
  width at least two. For posit8 at 16, the lower gap is 1 and the step
  and upper gap are 4. There is no uniform precision or subnormal
  threshold in this API for posits.

Neither grid gets a floating-point relative error budget by default.

## Verification

```sh
lake build --wfail +Silmaril.Numeric.Approx.Spacing.Tests
```

The [kernel checks](../../../../Silmaril/Numeric/Approx/Spacing/Tests.lean)
import the theorem header and its [proof modules](../../../../Silmaril/Proofs/Numeric/Approx/Spacing).
