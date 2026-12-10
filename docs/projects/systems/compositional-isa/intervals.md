# Closed intervals with IEEE endpoints

[Definitions](../../../../Silmaril/Numeric/Interval/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Interval/Thms.lean) ·
[Executable checks](../../../../Silmaril/Numeric/Interval/Examples.lean) ·
[IEEE operations](floating-point.md)

`Silmaril.Numeric.Interval F` stores two `Ieee754.Binary F` encodings or
an explicit empty or invalid tag. `Interval32` and `Interval64` specialize
the same definitions. Use `Binary32.equivF32` and `Binary64.equivF64`
for lossless changes of endpoint carrier.

## Two interpretations

`ofBounds` checks numerical order. Any NaN makes the pair invalid.
Reversed bounds are empty. Either ordering of signed zeros is valid and
retains the original bits. `normalize` applies the same check to raw `cc`
pairs and preserves membership. Invalid and empty are distinct at the API
but both have no members.

`ContainsExt` uses the existing Approx ordered observations in Mathlib's
extended reals. `Contains` restricts them to real numbers, including
unrepresentable ones. With finite endpoints these sets agree under the
embedding (`finiteBounds_ext`). The singleton at positive infinity has
one extended member and no real member. `entire` includes both infinities.

## Directed delivery and balls

`round_lower` and `round_upper` derive one-sided bounds from the IEEE
`Std.RoundSpec` grid witnesses. They cover gradual underflow and saturation
or infinity on overflow, without a normal-range premise. `ofRat_mem` lifts
these bounds to every real between exact rational endpoints. `convert_mem`
preserves extended membership under `convert`, including `to32` and `to64`.
Order is checked before conversion. A rational zero is delivered as positive
zero. Converting an IEEE zero preserves its sign.

`ofBall` accepts stored Approx balls with exact rational views, including
binary32 and binary64 fields. It requires finite fields and a nonnegative
radius. `ofBall_mem` uses the successful read and encloses the whole real
ball. In the reverse direction, `toBall?` requires ordered finite endpoints.
`toBall_mem` gives equivalence for the exact rational midpoint and half-width
interpreted in the reals. Rounding those fields to floats would require a
separate containment argument.

These pure functions use the default IEEE delivery model. Interval membership
does not observe flags, NaN payloads, or the sign of zero. The scalar
`Binary.*With` functions retain per-operation flags.

## Element arithmetic

[Algorithms](../../../../Silmaril/Numeric/Interval/Arithmetic/Defs.lean) ·
[Enclosures](../../../../Silmaril/Numeric/Interval/Arithmetic/Thms.lean) ·
[Stress tests](../../../../Silmaril/Numeric/Interval/Arithmetic/Examples.lean)

The binary operations normalize both inputs. Invalid takes precedence over
empty. For two nonempty intervals, any infinite endpoint makes the result
entire. This deliberately sacrifices tightness, including for a singleton at
infinity. A divisor containing either zero also gives entire, even for the
singleton zero. No split or disconnected quotient is represented.

`binary_mem_ext` covers defined extended pairs. `Op.Defined` excludes
opposite infinities in sums, like infinities in differences, zero times
infinity, division by zero, and infinity divided by infinity. The result
encloses every defined image even if other pairs are undefined. No image
value is specified for those pairs. The theorem does not interpret Mathlib's
totalizations at indeterminate forms as numerical answers.

For finite bounds, addition uses two directed IEEE sums, preserving their
zero signs. Subtraction uses crossed endpoints. Multiplication takes the
extrema of the four exact rational corners. Division reverses the exact
reciprocal endpoints on either side of zero before forming the product.
Rational extrema are delivered outwards just once. These real enclosures
do not specify the bit patterns or exception flags of evaluating an IEEE
operation on each interior element.

Square uses the diagonal of the product and includes the interior minimum
at zero. Unbounded input gives [0, +∞]. Square root clips the lower bound
at zero and returns empty for a strictly negative upper bound. Its IEEE
endpoint deliveries enclose real roots of nonnegative elements, including
irrational roots. Positive infinity is preserved. `square_ofBall_mem`
composes the checked ball conversion with the square enclosure.

### Shape at gradual underflow

Let δ be the smallest positive subnormal (2⁻¹⁴⁹ or 2⁻¹⁰⁷⁴) and
I = [−δ, δ]. The independent product has exact range [−δ², δ²].
Its directed hull is I. Squaring a single element gives [0, δ²] with
directed hull [0, δ]. The four kernel checks compare packed endpoints
in both formats. The general theorems assert containment, without a
global minimal-width claim.

## Check

```bash
lake build --wfail +Silmaril.Numeric.Interval.{Thms,Examples,Arithmetic.Thms,Arithmetic.Examples}
for m in Silmaril.Numeric.Interval.{Defs,Thms,Examples,Arithmetic.{Defs,Thms,Examples}} \
         Silmaril.Proofs.Numeric.Interval.{Core,Arithmetic.{Binary,Unary}}; do
  SILMARIL_REPLAY_MODULE=$m lake env lean tools/compiler-explorer/Replay.lean || exit 1
done
```

The replay driver checks each module against its imports in a separate
process with Lean's kernel.
