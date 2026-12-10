# Exact summation with normalized chunks

[Definitions](../../../../Silmaril/Numeric/Superaccumulator/Chunked/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Superaccumulator/Chunked/Thms.lean) ·
[Kernel examples](../../../../Silmaril/Numeric/Superaccumulator/Chunked/Tests.lean)

Use `Silmaril.Numeric.Superaccumulator.Chunked` to accumulate signed integer
coefficients on one common grid. For a quantum `q`, an input `z` denotes
`z * q`. The caller chooses the quantum and supplies the coefficients.
`sum? w n xs` inserts them from left to right. `merge? x y` combines
two blocks of the same shape. Overflow returns `none`.

## Stored words and arithmetic

Choose `w > 0` and `n ≥ 0`. `State w n` has exactly **n + 1** words of type
`BitVec w`. Each `cons` holds the least significant unsigned digit of the
remaining block. The last word, `top`, is signed two’s complement.
For radix `B = 2^w`, the interpretation is `lo + B * value rest`.
`negative_spec` identifies the sign from the top bit. `value_inj` and
`representable_iff` give a unique state for each integer in
`[-L, L)`, where `L = limit w n = 2^(w*(n+1)-1)`.
Zero-width bit vectors are outside the signed arithmetic contract.

Neither update calls `value`. Insertion into a low word computes
`t = lo + z % B`, writes `t % B`, then passes `z / B + t / B` to the
remaining words. When the pending term is zero, insertion stops the
traversal. Division is Euclidean, so inserting −1 into zero writes `B-1`
at each low word and leaves −1 at the top. Merge computes
`t = left + right + carry` from matching words, starting with carry zero.
It writes `t % B` and propagates `t / B`. Both operations check that
encoding the final signed temporary preserves its value.

The [limb proofs](../../../../Silmaril/Proofs/Numeric/Superaccumulator/Chunked/Limbs.lean)
establish the following bounds.

- `carry_spec` gives exact digit and quotient reconstruction, including for
  negative integers. `carry_bound` and `insert_carry_bound` put the low-word
  temporary in `[0, 2B)` and its carry in `{0,1}`.
- `top_merge_bound` puts the signed merge temporary in `[-B, B)`.
  For insertion with `|z| ≤ L`, `insert_step_bound` preserves this inclusive
  magnitude bound with one fewer word. The positive endpoint is needed when
  a carry increments the quotient. `top_insert_bound` then gives `[-B, B)`.
- `insert_spec` and `merge_spec` succeed exactly when the resulting subtotal
  fits. Insertion allows even a larger input if it cancels against the state.

These are finite bounds on mathematical values. The local additions above
need at most `w+1` bits with the indicated signedness. Lean uses unbounded
`Int` for arithmetic, including the potentially multiword input quotient.
An unrestricted insertion has no uniform bound on its top temporary. There
is no claim about physical layout, machine instructions or throughput.

## Block reductions and capacity

`Tree.block xs` sums a list from zero. `Tree.join l r` merges two results.
The [reduction proofs](../../../../Silmaril/Proofs/Numeric/Superaccumulator/Chunked/Reduction.lean)
use `List.sum`, equal to `foldl (· + ·) 0` by `List.sum_eq_foldl`.

- `fold_spec` checks every prefix from an arbitrary initial state.
  `reduce_spec` characterizes success by `Tree.Safe`, which checks every
  block prefix and every join. The returned value is the sum of all terms.
- `reduce_eq_of_safe` gives equality of stored states for two safe trees
  with permuted terms. Final fit alone is insufficient. For three 4-bit
  words, `[2047, 1, -1]` fails and `[2047, -1, 1]` succeeds.
- `weight xs` is the sum of absolute coefficients. If it is strictly below
  `L`, `reduce_exact` and `reduce_perm` guarantee success and identical
  words for every permutation, partition and binary merge order.
  `sum_exact`, `sum_perm` and `merge_sum` specialize this to lists.
  The budget is sufficient and can be conservative under cancellation.

`count_budget` checks `k * m < L` for at most `k` terms of magnitude
at most `m`. `bit_budget` allows up to `2^e` terms of magnitude
strictly below `2^p` when `e + p ≤ w*(n+1)-1`.

| Coefficient budget theorem | Quantum | Magnitude below | 32-bit words | Terms up to |
| --- | --- | --- | --- | --- |
| `binary32_budget` | 2⁻¹⁴⁹ | 2²⁷⁷ | 10 | 2⁴² |
| `binary64_budget` | 2⁻¹⁰⁷⁴ | 2²⁰⁹⁸ | 67 | 2⁴⁵ |
| `binary64_product_budget` | 2⁻²¹⁴⁸ | 2⁴¹⁹⁶ | 133 | 2⁵⁹ |

The largest finite coefficients on the first two grids are
`(2^24 - 1) * 2^253` and `(2^53 - 1) * 2^2045` from
[IEEE 754-2019, §§3.4 and 3.6](https://doi.org/10.1109/IEEESTD.2019.8766229).
Squaring the latter gives the largest product magnitude on the third grid.
Kernel examples check these bounds, cancellation to one grid unit, carry
chains and both signed overflow boundaries.

The theorems take the coefficient bounds as hypotheses. A packed sum or dot
product must separately justify extraction and scaling, choose a policy for
nonfinite inputs and signed zero, and round the interpreted result once.
The [IEEE precision API](rounding-precision.md) covers rounding separately.

## Relation to published algorithms

[Radford M. Neal, *Fast exact summation using small and large
superaccumulators* (2015)](https://arxiv.org/abs/1505.05571), in the section
on the small superaccumulator and Figure 2, describes 67 signed 64-bit
chunks with 32-bit overlap, weights `2^(32i-1075)` and delayed carries.
His large accumulator stages terms in 4096 sign/exponent buckets.
The binary64 sum configuration above uses 67 disjoint 32-bit words,
weights `2^(32i-1074)` and immediate carries. Both cover 2⁴⁵ finite
binary64 terms. This implementation has no overlapping storage or buckets.

[Collange, Defour, Graillat and Iakymchuk (2015)](https://doi.org/10.1016/j.parco.2015.09.001)
combine floating-point expansions and superaccumulators for reproducible
parallel reduction. Here each block directly accumulates grid integers.
The tree models partitioning and merge order without specifying a parallel
scheduler or a floating-point filter.

## Check

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Chunked.Tests
```
