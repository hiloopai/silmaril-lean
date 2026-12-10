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

## Check

```sh
lake build --wfail +Silmaril.Numeric.Interval.Thms +Silmaril.Numeric.Interval.Examples
lake env leanchecker Silmaril.Proofs.Numeric.Interval.Core Silmaril.Numeric.Interval.Thms
```
