# Finite floating-point expansions

[Definitions](../../../../Silmaril/Numeric/Expansion/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Expansion/Thms.lean) ·
[Kernel examples](../../../../Silmaril/Numeric/Expansion/Tests.lean)

This guide covers the generic repeated-grow algorithms. For other schedules
and for binary64, see the [linear algorithms](expansion-linear.md),
[packed transforms](expansion-packed.md) and
[composition of linear passes](expansion-packed.md#chaining-without-shape-scans).

## Components and transforms

In `Silmaril.Numeric.Expansion`, an expansion is a `List α` in increasing
significance. `value o xs` sums the exact rational observations of its words.
The empty list denotes zero. `emit o x []` constructs a normalized scalar,
dropping either sign of zero. Arbitrary lists also have a value.

An `Ops α` supplies `val : α → ℚ`, `zero : α` and two operations of type
`α → α → Option (Pair α)`. For a packed backend, use finite words and
reject exceptional inputs before constructing the list. The contracts on a
successful pair $(h,l)$ are independent.

- `SumExact o` requires $h+l=x+y$ in the rational observation.
- `ProductExact o` requires $h+l=xy$. A rounded product and a rounded
  fused residual need a representability argument or an exactness check.
  Even a finite normal high word can have an unrepresentable residual.
- `SumSeparated o b` gives the local bit conditions below.
- The empty leading word and estimate use `o.val o.zero = 0`.

The reference adapter `checked o b` checks the corresponding value equation
and, for addition, separation. The two `checked_*_iff` theorems characterize
acceptance exactly. An implementation with proofs of the contracts can omit
the adapter. A rejected intermediate pair propagates as `none`, even if
the final mathematical answer would fit. There is no unconditional success,
flag or encoding theorem.

## Algorithms and length bounds

The source is J. R. Shewchuk,
[*Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric
Predicates*](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf),
*Discrete & Computational Geometry* 18, 305–363 (1997), §§2.1–2.8 and 4.3.
The linked CMU-CS-96-140R PDF has SHA-256
`5f047fd41666e53f6015497f68e42152e3a9d8d04556ab27f8b6fc92c74117d7`.

For input lengths $m,n$, each successful list operation has separate
`*_value`, `*_length` and `*_normal` theorems.

| Operation | Variant | Maximum length | Normal inputs needed for normal output |
| --- | --- | --- | --- |
| `grow? o xs a` | Theorem 10, carry high and emit nonzero low | $m+1$ | `xs` |
| `sum? o xs ys` | §2.4, grow the whole accumulator by each word of `ys` | $m+n$ | `xs` |
| `scale? o xs a` | Distill each exact product, low then high, by repeated grow from empty | $2m$ | None |
| `product? o xs ys` | §2.8, scale by each right word and sum rows from the last row back | $2mn$ | None |
| `compress? o xs` | §2.7, descend with two-sum, then rebuild upward by repeated grow | $m$ | None |

Length bounds require no arithmetic laws. Value proofs use `SumExact` and,
for scale and product, `ProductExact`. All recursion is structural on lists.
In particular, sum recurses on the unconsumed right list even as the left
list grows. Compression freezes the high word on a nonzero residual and
continues downward with the low word. On a zero residual it continues with
the high word. The upward pass starts with the remaining carry.

These reference variants can take quadratic work for scale and compression.
They use unrestricted two-sum, avoid the magnitude precondition of
fast-two-sum, and need no separation law for two-product. The [linear
schedules](expansion-linear.md) have different preconditions.
For binary64, [raw fast sum](expansion-fast-sum.md) on strong inputs
preserves ordinary nonoverlap. [Linear scale](expansion-linear-scale.md)
preserves ordinary nonoverlap and nonadjacency. Both operations have
counterexamples to general strong preservation. Successful linear
compression turns a normal list into a nonadjacent one. Neither family
of algorithms promises minimal length or a unique representation.

## Bit separation and sign

`Bands α` supplies integer endpoints $[L(x),H(x))$. For nonzero $x$,
`Fits o b` requires an integral multiple of $2^{L(x)}$ with
$2^{L(x)} ≤ |x|$ and $|x|+2^{L(x)} ≤ 2^{H(x)}$.
`fitsAt_scaled` proves these facts from a signed coefficient $c$ of
magnitude less than $2^w$ and a scale $2^k$, using endpoints $k,k+w$.
Tight bounds use the least and most significant occupied bits of the
magnitude. Wider bounds can cause the adapter to reject more sums.

`Normal o b xs` excludes zero words and requires $H(x) ≤ L(y)$ for
every earlier/later pair. Adjacent bits are allowed. For a successful
two-sum on carry $a$ and next word $x$, each nonzero output must start
at or above the low endpoint of some nonzero input. If $l ≠ 0$, require
$h ≠ 0$, $H(l) ≤ L(h)$ and $H(l) ≤ H(x)$. This last condition places the
residual below every unread word. The
[separation proof](../../../../Silmaril/Proofs/Numeric/Expansion/Separation.lean)
propagates the common lower endpoint through all later sums, including
cancellations. These local laws suffice for the table's normalization
theorems. Exactness alone does not imply them.

With `Fits`, `normal_order` gives strictly increasing magnitudes.
For a nonempty normal list with last word $z$, `leading_error` gives
$|\mathrm{value}-z| < 2^{L(z)}$. The padded bounds telescope, leaving at
least the first word's quantum to spare. This is a bit-position bound.
The lowest occupied bit may be above the format's unit in the last place.
`leading_sign` proves both strict sign comparisons and that exact zero
is equivalent to the empty list.

## Estimate and predicate consumers

`estimate? o xs` folds from the first word through successive high sums
and returns a word $q$ and the rational radius $r=\sum |l_i|$.
`estimate_error` proves $|\mathrm{value}-q| ≤ r$ even for unordered input.
`estimate_sign` certifies a sign when $q>r$ or $q<-r$.

If each residual satisfies $|l| ≤ u(|x+y|+t)$ with $u ≥ 0$,
`estimate_bound` proves

$$r ≤ ((1+u)^{\max(m-1,0)}-1)\left(\sum_i |x_i| + t\right).$$

For a high word equal to the signed nearest-even grid round,
`nearest_sumBound` instantiates this hypothesis with $u=2^{-p}$ and
$t=2^{e_{\min}}$ using the [IEEE precision bounds](rounding-precision.md).
The absolute allowance $ut$ covers gradual underflow. For sums of two
binary64 grid values, [Packed.estimate_error](expansion-packed.md#proofs)
uses $u=2^{-53}$ with $t=0$. The estimate may lose the sign under cancellation.

The [adaptive orientation predicate](adaptive-orient2d.md) combines a
filter with a full integer-grid fallback. The [expansion refinement](expansion-orient2d.md)
uses coordinate differences and successive groups of signed products.
The [related geometric predicates](expansion-geometry.md) include
orientation, in-circle and in-sphere tests. Each consumer proves its
determinant and sign contracts separately. A rejected expansion carries
no sign information and cannot establish degeneracy.

## Check

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Tests
for m in Silmaril.Numeric.Expansion.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.{Arithmetic,Separation,Estimate}; do
  lake env leanchecker "$m" || exit 1
done
```

The examples use a three-bit nearest-even grid with least subnormal $1/16$
and maximum $14$. They cover both midpoint parities, residual recombination,
exact and inexact cancellation, adjacent and overlapping words, overflow,
and loss of a whole product or only its residual to underflow.
