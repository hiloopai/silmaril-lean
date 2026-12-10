# Sparse exponent bins for exact binary sums and dot products

The [integer API](../../../../Silmaril/Numeric/Superaccumulator/Binned/Thms.lean)
reduces signed significands at their original shifts. The
[packed API](../../../../Silmaril/Numeric/Superaccumulator/Binned/Packed/Thms.lean)
accepts any IEEE `Interchange` format. Import the corresponding `Defs`
module for executable code alone.

For example, in binary64 let `L` be the largest finite number and `u` the
least positive subnormal. The dot product of `[(L,L), (u,u), (-L,L)]`
leaves two bins. At shift 4090 the count is two and the coefficient is
zero. At shift zero the count and coefficient are both one. The integer
result is one, representing $2^{-2148}$. Rounding each product to binary64
would lose the residual and overflow the large products.

## Representation and contract

Write $Q=2^{q_{\min}}$, where $q_{\min}=e_{\min}-(p-1)$, and let $E$
and $f$ be the unsigned exponent and fraction fields of a finite encoding.
For $p=t+1$, `unpack?` extracts

$$
i=\max(E-1,0),\qquad
c=(-1)^s\begin{cases} f & E=0,\\ 2^t+f & E>0.\end{cases}
$$

The value is $c\,2^i Q$. Field 1 and subnormals share key 0.
`product?` returns $(i+j,cd)$ in units of $Q^2$. Both paths read integer
fields without rational decoding, full-grid shifts or floating-point
multiplication. `sum?` and `dot?` stream inputs with `collect?`.
The dot input is a list of pairs. Empty input succeeds. Any infinity or
NaN rejects the entire reduction, even when multiplied by zero.
Both zeros contribute to the count and have coefficient zero.

`Acc` is a Lean standard-library `ExtTreeMap Nat Bin`. `add` updates one
key with `alter`. `merge a b` traverses the occupied bins of `b` and
deposits each count and coefficient into `a`. A cancelled bin stays
present so its count remains auditable. Storage depends on distinct
visited shifts and the sizes of the integers. Only `grid` expands the
coefficients to a common integer, $\sum_i c_i 2^i$. `scaled` multiplies
that observation by a rational unit.

**Merge requires a common unit.** The raw map carries neither format nor
scale. In particular, sum and dot maps of the same format generally use
different units. Map equality is extensional and includes counts. Equal
grid values need not have equal maps because different keys can cancel.

## Checked guarantees

| Question | Public results |
| --- | --- |
| Which bins exist? | `keys_ordered`, `lookup_reduce` give strictly increasing unique keys, exactly the visited indices, counts and signed coefficient sums. |
| Can workers reduce independently? | `lookup_merge`, `merge_assoc`, `merge_comm`, `merge_empty`, `reduce_append`, `reduce_chunks`, `reduce_perm` give equality of maps. `collect_append`, `sum_perm`, `dot_perm` include rejection. |
| Does expansion commute with reduction? | `grid_product`, `grid_add`, `grid_merge`, `grid_reduce`, `collect_grid` refine exact signed integer products and folds. |
| Is the scale correct? | `unpack_exact`, `product_exact`, `sum_exact`, `dot_exact` equate optional scaled observations with the signed IEEE decoder and exact rational arithmetic. |
| How much storage suffices? | `valid_add`, `valid_merge`, `sum_bounds`, `dot_bounds`, `size_valid`, `bin_width`, `bin_capacity` bound shifts, occupied keys, counts and signed coefficients. |

Let $M=2^w-3$ be the largest single-input shift. For sums use
$(k,b)=(M,p)$ and for dots $(k,b)=(2M,2p)$. A successful reduction of
$n$ inputs has at most $\min(n,k+1)$ bins. Each occupied bin has
$i\le k$, $1\le m\le n$ and $|c_i|\le m(2^b-1)$. The bound is preserved
by merge. For any upper bound $N\ge m$, the coefficient round-trips in
$b+\lceil\log_2 N\rceil+1$ signed bits and the count in
$\lceil\log_2(N+1)\rceil$ unsigned bits. Use the total workload as $N$
to cover every partial reduction of a partition, even before cancellation.

Execution uses arbitrary-precision integers. The width results concern
representability, with no proof of a machine-word update loop, carry
schedule, runtime bound or performance advantage. The accumulator returns
no IEEE flags or NaN payloads and retains no sign of zero. The packed
tests compose an in-range dot with
[`Precision.ofRatWith_error`](../../../../Silmaril/Numeric/Ieee754/Precision/Binary/Thms.lean)
for one nearest-even rounding. A separate finalizer can consume `grid`
with the appropriate quantum.

## Related designs

- [IEEE 754-2019, §§3.3–3.4](https://doi.org/10.1109/IEEESTD.2019.8766229)
  specifies the finite value model and interchange fields used here.
- [Neal (2015)](https://arxiv.org/abs/1505.05571) uses overlapping chunks
  in a small exact accumulator and 4096 exponent/sign buckets with
  counters in a large one, transferring their contents to the small
  accumulator. Here opposite signs share a key and coefficients can grow
  without transfers.
- [Collange, Defour, Graillat and Iakymchuk (2015)](https://doi.org/10.1016/j.parco.2015.09.001)
  combine floating-point expansions with a long accumulator for exact
  parallel reductions. This reference implementation deposits integer
  terms directly.
- [Ahrens, Demmel and Nguyen (2020)](https://doi.org/10.1145/3389360)
  obtain order-independent sums with a compact binned number and
  tunable accuracy. Reproducibility alone allows a nonzero approximation
  error. Here the pre-rounding value is exact and the number of stored
  coefficients grows with the visited shifts.

## Verification

The repository's Numeric module globs include both kernel test modules.
From the project root run

```sh
lake build --wfail +Silmaril.Numeric.Superaccumulator.Binned.Tests \
  +Silmaril.Numeric.Superaccumulator.Binned.Packed.Tests
```
