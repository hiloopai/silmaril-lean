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
