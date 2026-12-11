# Linear expansion arithmetic

[Definitions](../../../../Silmaril/Numeric/Expansion/Linear/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Expansion/Linear/Thms.lean) ·
[Kernel examples](../../../../Silmaril/Numeric/Expansion/Linear/Tests.lean)

These operations in `Silmaril.Numeric.Expansion.Linear` use the
[finite expansion interface](expansion.md). Words run from low to high,
zero residuals are dropped, and the empty list represents exact zero.
Failure is `none`, including when an intermediate round is rejected.

For binary64, see the [packed implementation](expansion-packed.md#linear-sum-scale-and-compression),
[raw fast-sum guarantees](expansion-fast-sum.md), [scale guarantees](expansion-linear-scale.md)
and [reusable sum, scale and product](expansion-packed.md#chaining-without-shape-scans).

## Source and schedules

J. R. Shewchuk, [*Adaptive Precision Floating-Point Arithmetic and Fast
Robust Geometric Predicates*](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf),
*Discrete & Computational Geometry* 18, 305–363 (1997), §§2.3, 2.4, 2.6,
2.7 and Appendix B. The [reference C routines](https://www.cs.cmu.edu/afs/cs/project/quake/public/code/predicates.c)
are `fast_expansion_sum_zeroelim`, `scale_expansion_zeroelim` and `compress`.
The PDF and C file have SHA-256 digests
`5f047fd41666e53f6015497f68e42152e3a9d8d04556ab27f8b6fc92c74117d7` and
`f8662c3f407d1c1c5dcd4dd49ea8b8ddd801a71827d65734206ddc3741792029`.

| Operation | Source | Checked input → output | Maximum length |
| --- | --- | --- | --- |
| `fastSum? o f b xs ys` | Theorem 13 | strong, strong → strong | $m+n$ |
| `scale? o f b k xs a` | Theorem 19, Corollary 22 | level $k$ → level $k$ | $2m$ |
| `compress? o f b xs` | Theorem 23 | normal → nonadjacent | $m$ |

- **Fast sum** uses a stable merge by magnitude, left first on ties.
  As in the paper, the first two words go through fast-two-sum, larger
  first, even when one input is exhausted. Every remaining word goes
  through unrestricted two-sum with the carry. `merge_sorted` proves
  the initial fast call is ordered for normal inputs with valid bands.
- **Scale** starts with the first two-product. For each later product
  $(h,l)$, add the carry to $l$ with two-sum, then use fast-two-sum with
  $h$ first and the new sum second. Emit both residuals in that order.
  The backend chooses how to compute the product.
- **Compress** descends from the last word. A nonzero residual freezes
  the high word and becomes the carry. A zero residual leaves the high
  word as carry. Ascend through the frozen words once, emitting residuals
  and finally the carry. The fast call takes the carry first going down
  and the frozen word first going up.

The passes use linear numbers of word operations and linear list space.
Fast sum uses at most $\max(m+n-1,0)$ transforms after merging. Scale
uses $m$ products and at most $2\max(m-1,0)$ additions. Compression uses
at most $2\max(m-1,0)$ additions. These counts follow from the schedules.
The formal bounds are on **output lengths**, independent of arithmetic
laws. There is no machine timing or bit-complexity bound. Observation and
band queries can involve exact rational arithmetic.

## Fast transform and value proofs

Supply `Ops α`, a large-first callback `f : Fast α` and `Bands α`.
`FastExact o f` requires $h+l=x+y$ only on successful calls with
$|y| ≤ |x|$. Even the raw operations check this order before calling
`f`. They reject a violated precondition. They never swap operands
silently. `fastTwoSum? add sub` implements the three operations
$h=\mathrm{add}(x,y)$, $v=\mathrm{sub}(h,x)$, $l=\mathrm{sub}(y,v)$.
`fastTwoSum_exact` reduces its contract to exactness of those two
subtractions on ordered successful paths.

The `*Raw_value` theorems use `FastExact`, plus `SumExact` for fast
sum and scale and `ProductExact` for scale. None requires a shape
check. The `*_spec` theorems combine these identities, length and
output shape for the checked functions. Each `*_iff` states exactly
which input and output checks are added to the raw operation.

## Shape checks and their meaning

All levels of `Shape` require nonzero words, positive band widths and
ordered disjoint half-open bit intervals $[L,H)$. The levels differ
in what happens when one interval ends at the start of the next.

- `.normal` allows touching.
- `.strong` permits isolated touching pairs of one-bit words. No word
  may touch both neighbors. `one_bit` proves that their magnitudes are
  powers of two under `Fits`.
- `.nonadjacent` requires a strict gap between every pair.

With occupied bit endpoints these are the paper's three conditions.
Conservative enclosing intervals can cause extra rejections. The
executable `valid` checks each word, its next neighbor and at most
one triple. `valid_iff` proves equivalence to the all-pairs specification
using positive widths. `shape_normal` gives the original `Normal`
contract, so the order, leading error and sign results apply with
`Fits` and the usual zero observation.

The source assumes in-range arithmetic at precision $p ≥ 4$ and uses
nearest-even rounding for its stronger shape claims. The generic checked
APIs **verify shape on the result**. The source column identifies the
schedules. Its strong-preservation claims in Theorem 13 and Corollary 22
have [binary64 counterexamples](#packed-consumers-and-limits).

The generic tests also reproduce the four-bit examples after Theorem 13
and in Figure 10. Merely normal inputs can lose nonoverlap. Nonadjacent
inputs can yield an isolated adjacent pair. A scale example reaches
length $2m$ despite overlapping intermediate products.

## Shape proved before checking the output

The [stream proof](../../../../Silmaril/Proofs/Numeric/Expansion/Linear/Stream.lean)
derives ordinary nonoverlap on two useful restricted domains.
`fastSumRaw_normal` requires disjoint nonzero bands in the merged stream
after its initial carry. `scaleRaw_normal` requires disjoint nonzero bands
in the concatenated low/high product stream. Both use local
`SumSeparated` for ordinary and reversed fast additions, and `SumZero`
for ordinary addition of zero. These conditions concern the addends.
They do not cover all inputs of Theorems 13 and 19.

The [compression proof](../../../../Silmaril/Proofs/Numeric/Expansion/Linear/Compression.lean)
starts from any `Normal` input. Besides `Fits` and `FastExact`, it uses
two local hypotheses.

- `TightHigh` places the top occupied bit at $H-1$.
- `FastGaps` requires both outputs to inherit a lower bit boundary from
  the nonzero inputs. A nonzero residual $l$ requires a nonzero high
  $h$, $H(l)<L(h)$ and $H(l)<H(x)$ for the larger operand $x$.

`down_invariant` proves the frozen words are normal. For the current
input $x$, carry $q$ and each frozen word $z$ it maintains
$|q|+2^{L(x)} ≤ 2^{L(z)-1}$. The ascending pass propagates strict
residual gaps. `compressRaw_nonadjacent` proves the result is nonadjacent
and `compress_of_raw` shows that the shape checks cannot reject it.
`compressRaw_eq_passes` also proves equality with the two passes without
magnitude guards, including failure. The upward argument uses the
integral-multiple clause of `Fits` to show that a high word cannot
cross a power-of-two ceiling on the exact sum.

## Packed consumers and limits

[Packed.Linear](expansion-packed.md#linear-sum-scale-and-compression)
supplies `fastCore?`, `fastExact`, `fastGaps` and `tightHigh` for
binary64. Its compressor checks the input once. Order and output
nonadjacency follow from the local laws whenever both passes succeed.

| Packed raw schedule | What follows on success without an output scan |
| --- | --- |
| [Fast sum](expansion-fast-sum.md) | Strong inputs give ordinary nonoverlap and the exact leading sign. Strong inputs with occupied widths at most 52 bits give nonadjacency. The merged prefix budget is an alternative sufficient condition. |
| [Scale](expansion-linear-scale.md) | Normal input gives operand order and normal output. Nonadjacent input, or normal input with scalar width at most 52 bits, gives nonadjacency. |

The [fast-sum witness](expansion-fast-sum.md#a-cancellation-counterexample)
leaves $[-1,-6]$ from nonadjacent inputs. The
[mixed-sign scale witness](expansion-linear-scale.md#a-mixed-sign-counterexample-to-strong-preservation)
starts with an isolated touching pair and ends with a unit residual
touching a multi-bit carry. Both results are normal and fail the strong
filter. The two cases rule out assuming strong preservation for the
next operation.

For repeated operations use [Packed.Linear.Compose](expansion-packed.md#chaining-without-shape-scans).
Validate nonadjacency at entry or compress normal input. Sum compresses
the raw result before reuse. Both Dekker and FMA scale preserve the
vacant bits. Product combines scaled rows with the same repaired sum.
The generic raw passes retain dynamic order tests. For standalone scale
on normal input, `Linear.Scale.dekker?` and `fused?` omit them.
Range failures remain possible. There is no optimal compression or
format-ulp error claim.

## Check

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Linear.Tests
for m in Silmaril.Numeric.Expansion.Linear.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Linear.{Arithmetic,Shape,Stream,Compression}; do
  lake env leanchecker "$m" || exit 1
done
```
