# Binary64 linear scale from input nonoverlap

[Definitions](../../../../Silmaril/Numeric/Expansion/Linear/Scale/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Expansion/Linear/Scale/Thms.lean) ·
[Proofs](../../../../Silmaril/Proofs/Numeric/Expansion/Linear/Scale) ·
[Kernel examples](../../../../Silmaril/Numeric/Expansion/Linear/Scale/Tests.lean)

`Silmaril.Numeric.Expansion.Linear.Scale.dekker?` and `fused?` validate
a finite scalar and an increasing, zero-free, nonoverlapping expansion.
They run the [linear scale schedule](expansion-linear.md) with the
[packed binary64 operations](expansion-packed.md). There is **no
magnitude test at FastTwoSum and no output shape check**.
`dekker_eq_checked` and `fused_eq_checked` prove equality with the
corresponding packed scale at level `.normal`, including rejection and
all returned bits.

## Guarantees

On success the output sums exactly to the input value times the scalar.
Its length is at most twice the input length. Both product backends and
the three-operation FastTwoSum satisfy the local rounded-head and
exact-tail contracts. No hypothesis separates the intermediate products.

| Input condition | Proven output shape |
| --- | --- |
| Ordinary nonoverlap | Ordinary nonoverlap |
| Nonadjacency | Nonadjacency, hence strong nonoverlap |
| Ordinary nonoverlap and scalar occupied width at most 52 bits | Nonadjacency, hence strong nonoverlap |
| Strong nonoverlap alone | Ordinary nonoverlap. Strong preservation can fail. |

These are `raw_normal`, `raw_nonadjacent` and `nonadjacent_of_short`
on `Linear.scaleRaw?`. Use `split_backend` or `fused_backend` with
`fast_ordered`. `run_eq_raw` transports the results to the new pass.
`checked_eq_raw` removes the shape filter at levels `.normal` and
`.nonadjacent` with input shape at that level. `run_spec` includes
the value, length and shape conclusions.

Rounding is nearest, ties to even, with gradual underflow. Success
still requires the selected product and sum guards. The
[Dekker window](eft-product.md) is conservative. The
[fused product](eft-fused.md) allows subnormals and requires alignment
of the exact product and a finite rounded head. A sum or virtual addend
can overflow. There is no unconditional acceptance or hardware claim.

## Carry, order and separation

Write $[L(x),H(x))$ for the occupied band of a nonzero word. At a step
with component $x$, scalar $a$ and incoming carry $q$, let
$B=2^{L(x)}|a|$ and $C=2^{H(x)}|a|$. The prefix invariant gives
$|q|\le B$, and $|xa|+B\le C$. Success of TwoProduct implies
least-subnormal alignment. Thus $B$, $C/2$ and $C$ are on the binary
grid, even when $C$ exceeds the finite delivery range.

Let $(h,l)$ be the product and $(t,d)$ the TwoSum of $q$ and $l$.
For a one-bit $x$, $l=0$ and $|h|=B$. Otherwise $|h|\ge 2B$ and
$|l|\le |h|/2$. Comparing the inner rounding with $|h|$ gives
$|t|\le |h|$. This proves order before the FastTwoSum call.

Also $C/2\le |h|\le C$. The Sterbenz difference $C-|h|$ is a grid
point. Comparing the signed inner round with this difference or its
negative proves $|h+t|\le C$. The outgoing rounded carry is therefore
at most $C$ in magnitude. This argument does not require monotonicity
of a composition of rounds as the product changes.

The product residual and final addition residual are both smaller in
magnitude than $2^{H(x)+L(a)}$ for nonzero $a$. The middle residual
satisfies $|d|\le |l|$. Each lies below every remaining product's
lower bit. Local nearest-even gaps separate each residual from its
head, and $d$ also clears the current product head. All subsequent
operations inherit any common lower bit boundary. A vacant input bit
or one unused scalar significand bit leaves a vacant output bit.

## Zeros

`ordered_steps` covers every reachable fast addition, even on a run
that later fails. A zero scalar gives zero carries. With a zero
*component* after a nonzero carry, the original order guard can fail.
`order_at_zero` proves it passes at a zero product exactly when the
incoming carry has value zero. Neither zero sign changes this criterion.
For finite input with padding, `withoutZeros_spec` proves that dropping
both zero encodings preserves the value and converts `Disjoint` to
`Normal`. The empty list represents zero.

## A mixed-sign counterexample to strong preservation

Shewchuk's Theorem 19 gives ordinary nonoverlap and preservation of
nonadjacency. Corollary 22 additionally claims strong preservation.
`strong_counterexample` disproves that additional claim for this
schedule with mixed signs. Both packed product backends give the same
witness. Scale $[23/64,1,-2]$ by $2^{53}-5=9007199254740987$.

| Component | Nonzero residual emitted | Outgoing carry |
| --- | --- | --- |
| $23/64$ | $13/64$ | $3236962232172542$ |
| $1$ | $1$ | $12244161486913528$ |
| $-2$ | none | $-5770237022568446$ |

The input has one isolated adjacent pair of one-bit words. The final
sum is exact. Its multi-bit carry has lowest bit 1, adjacent to bit 0
of the preceding unit residual. The argument about two successive
*residuals* in Corollary 22 does not exclude this contact with the
final *carry*. Ordinary nonoverlap survives. For a strong result,
use a proved sufficient condition above, keep the strong shape filter,
or compress the normal output if the compression guards succeed.

## Source and checks

J. R. Shewchuk, [*Adaptive Precision Floating-Point Arithmetic and
Fast Robust Geometric Predicates*](https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf),
*Discrete & Computational Geometry* 18 (1997), 305–363, §2.6,
Theorem 19, Lemmas 20–21 and Corollary 22.
The published [C implementation](https://www.cs.cmu.edu/afs/cs/project/quake/public/code/predicates.c)
of `scale_expansion_zeroelim` independently returned the same three
words with GCC 14.2, `-O0 -std=gnu89 -ffp-contract=off -fno-fast-math`
and `exactinit()`. [Source hashes](expansion-linear.md#source-and-schedules)
identify the paper and code. The Lean witness is independent of the C run.

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Linear.Scale.Tests
for m in Silmaril.Numeric.Expansion.Linear.Scale.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Linear.Scale.{Backend,Bounds,Carry,Prefix,Shape,Pass,Counterexample}; do
  lake env leanchecker "$m" || exit 1
done
```
