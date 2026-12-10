# Pure finite-lane operations

[Definitions](../../../../Silmaril/Numeric/Vec/Defs.lean) use Lean core.
`Silmaril.Numeric.Vec α n` abbreviates `Fin n → α`. It fits Mathlib's
[tuple notation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Fin/VecNotation.html)
and the lane functions of [Packed](x86-datatype.md). Lean's array-backed
`Vector` can supply such a function via `get`. An element can itself be a
tuple, a [binary encoding](floating-point.md), or an
[approximation ball](approximation-balls.md). Numeric contracts stay with
the scalar operations.

- `broadcast`, `map`, `mapIdx`, `zipWith` and `zipWith3` construct lanes.
  A type-changing map is a conversion. `All P x` specifies `P i (x i)`
  for every index. A Boolean lane predicate can supply a `Mask` for `select`.
- `gather p x` reads lane `p i` at output `i`. Use a bijection for a
  permutation or an injection for a subvector. `shuffle` accepts a tagged
  source index. Neither operation wraps an out-of-range index.
- `reduce step seed` folds left in increasing index order. `reduce_split`
  carries the exact prefix accumulator into the suffix, even for an
  order-sensitive step. An empty reduction returns the seed.

## Groups and fixed-width integers

[Vec.Group.Defs](../../../../Silmaril/Numeric/Vec/Group/Defs.lean) imports
Mathlib's `finProdFinEquiv`. For `g` groups of `k` sublanes, `group x i j`
reads lane `j + k * i`. `flatten` is its two-sided inverse, including
empty dimensions. `reduce_group_gather` gives the scalar fold when the
sublane map depends on the source group.

[Vec.Word.Defs](../../../../Silmaril/Numeric/Vec/Word/Defs.lean) uses Lean's
`BitVec` arithmetic modulo 2^w for width w. `ult` and `slt`
produce unsigned and signed comparison masks. `resizeUnsigned` preserves
the natural number on widening, `resizeSigned` the two's-complement
integer. Both retain the low bits on narrowing. Widening followed by
narrowing to the original width is lossless. For unbounded integers
use `zipWith` on `Vec Int n`.

Each topic's `Thms` import supplies the laws and extends `devectorize`.
The [combined examples](../../../../Silmaril/Numeric/Vec/Group/Examples.lean)
check wraparound, both sign interpretations, and permutations followed
by order-sensitive horizontal reductions.

```sh
lake build --wfail +Silmaril.Numeric.Vec.Group.Examples
lake env leanchecker --fresh Silmaril.Numeric.Vec.Group.Examples
```

## Scalarization

Import [Thms](../../../../Silmaril/Numeric/Vec/Thms.lean) for `Vec.ext`
and `simp only [devectorize]`. The named set rewrites projections and
exposes the scalar fold. Fusion preserves the scalar expression tree,
including all intermediate rounding. Selection specifies the result at
each lane. There is no evaluation-order, dispatch or timing contract.

[Examples](../../../../Silmaril/Numeric/Vec/Examples.lean) check a masked
permutation followed by a horizontal reduction, an empty input and a
shuffle with repeated indices.

```sh
lake build --wfail +Silmaril.Numeric.Vec.Examples
lake env leanchecker --fresh Silmaril.Numeric.Vec.Examples
```

## Packed storage

[X86.Datatype.Vec.Defs](../../../../Silmaril/X86/Datatype/Vec/Defs.lean)
adapts a [Packed](x86-datatype.md) witness without importing a machine
model. For a positive lane width dividing the register width exactly,
`p.unpackVec decode image` reads every slot, starting at the low bits.
`p.packVec encode lanes` fills every slot. Pass `id` for raw `BitVec`
lanes or the catalog's `Scalar.ofBits` and `Scalar.toBits` for typed
storage. These codecs preserve all encodings, including NaN payloads.

[Thms](../../../../Silmaril/X86/Datatype/Vec/Thms.lean) proves each
round trip under the corresponding scalar inverse law.
`p.writeVec encode mask old lanes` preserves every inactive slice of
`old` without an inverse hypothesis. Include the layout's active-slot
bound in the mask when only a prefix may be written. This adapter
does not validate the image or assign an instruction's write policy.

```sh
lake build --wfail +Silmaril.X86.Datatype.Vec.Examples
lake env leanchecker --fresh Silmaril.X86.Datatype.Vec.Examples
```

## IEEE results

Import [Vec.IEEE.Defs](../../../../Silmaril/Numeric/Vec/IEEE/Defs.lean)
for `Vec.IEEE.add`, `sub`, `mul` and `div`. Each takes an explicit
`Ieee754.RoundingMode` and two tuples of `Ieee754.Binary F` (including
`Binary32` and `Binary64`). Each lane returns the scalar `Ieee754.Result`,
with the encoding and all five flags. The [scalar contract](floating-point.md)
includes gradual underflow, tininess after rounding and canonical arithmetic
NaNs. `values` and `flags` project the two tuples. Retain both if the next
operation uses the values and the earlier exceptions are observable.

`masked mask results passthrough` selects the entire active result or the
unchanged inactive value with empty flags. It promises no suppression of
evaluation. For an inactive lane that should retain *previous* flags, use
`Vec.select` with two result tuples. No flags are combined across lanes or
steps. A caller can request an explicit `reduce Flags.union Flags.empty`.

[IEEE.Thms](../../../../Silmaril/Numeric/Vec/IEEE/Thms.lean) extends
`devectorize` and proves the scalar delivery specification for every lane.
[Examples](../../../../Silmaril/Numeric/Vec/IEEE/Examples.lean) test directed
rounding at a binary32 midpoint, binary64 division by zero and preservation
of an inactive signaling NaN payload.

```sh
lake build --wfail +Silmaril.Numeric.Vec.IEEE.Examples
lake env leanchecker --fresh Silmaril.Numeric.Vec.IEEE.Examples
```

The same imports supply `sqrt`, single-rounding `fma`, `convert`, `ofInt`
and `toInt`, each with projection and scalar specification theorems.
`convert` is a numeric operation with a destination format inferred from
the result type. It can canonicalize NaNs even when the formats agree.
`toInt` also requires an overflow policy, a destination range and a
Boolean controlling inexact signaling.

The examples distinguish FMA from two rounded operations, retain both
stages' flags, widen negative zero, narrow a subnormal midpoint and
exercise an out-of-range integer conversion. The rewrite set never
contracts a multiply followed by an add.
