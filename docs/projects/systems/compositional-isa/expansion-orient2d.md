# Adaptive orient2d with determinant expansions

[Definitions](../../../../Silmaril/Numeric/Expansion/Integration/Orient2d/Defs.lean) ·
[Theorems](../../../../Silmaril/Numeric/Expansion/Integration/Orient2d/Thms.lean) ·
[Binary64 examples](../../../../Silmaril/Numeric/Expansion/Integration/Orient2d/Tests.lean)

In `Silmaril.Numeric.Expansion.Orient2d`, `orient2d k a b c` returns
the orientation of three packed points. Under `Laws k`, `orient2d_spec`
identifies its sign with that of the rational determinant of their decoded
coordinates. Positive means counterclockwise. Both signed zeros denote zero.
NaN or infinity in any coordinate gives `none`.

## Decision order

`orient2d_path` characterizes the outer decision independently of the backend
laws. The [rounded coordinate filter](adaptive-orient2d.md) runs first. Only
on a miss does `Predicate.orient2dWith` call `refine k`. If a required
conversion, sum or product fails, the predicate computes the determinant
on the full integer grid. This includes overflow and unrepresentable
residuals when the backend rejects them. The sign theorem needs no range
or noncollinearity assumption.

For the intermediate decision, `expand?` returns the stage and its words.
`differences?` translates by $c$ using four TwoSum calls on a coordinate
and a negated coordinate. Write $a-c=A+u$ and $b-c=B+v$, with head vectors
$A,B$ and tail vectors $u,v$. Let $[X,Y]=X_xY_y-X_yY_x$.

| Stage | Terms added to the running expansion | Maximum words | Products still omitted |
| --- | --- | ---: | ---: |
| `.heads` | $[A,B]$ | 4 | 6 |
| `.linear` | $[u,B]+[A,v]$ | 12 | 2 |
| `.full` | $[u,v]$ | 16 | 0 |

`differences_spec` and `decomposition` prove the identity with the decoded
determinant. Each nonzero product contributes its low and high words via
[zero-eliminating expansion addition](expansion.md). `accumulate_spec`
proves value, length and nonoverlap. `stages_iff` gives necessary and
sufficient conditions for each successful path, including all previous
guard misses. `stages_spec` accounts for the omitted terms. At every exit,
`expand_spec` identifies the sign of the leading word with the orientation.
At the full stage it also identifies the entire expansion value with the
determinant. An empty expansion at a successful exit means collinear.

## Stopping without evaluating the omitted products

For a nonempty normal expansion with first word $w$, set $Q=2^{L(w)}$,
where $L$ and $H$ are the lower and exclusive upper bit positions in
`Bands`. The theorem `quantum_le` bounds the absolute expansion value
below by $Q$. To see why, the suffix starting at the next word has magnitude
at least $2^{H(w)}$ by induction and separation, while
$|w|+Q\le 2^{H(w)}$. This allows either sign for each word.

The guard `Safe` accepts each omitted product $xy$ if either operand
denotes zero or $H(x)+H(y)\le L(w)-3$. In the latter case
$|xy|\le Q/8$. Fewer than eight products remain, so even their combined
magnitude is strictly below $Q$. With an empty expansion the guard requires
a zero factor in every omitted product. In particular, four zero tails
always allow a successful head expansion to decide (`zero_tails`).
`safe_error` and `safe_sign` justify these tests using `leading_sign`.
Neither the guard nor sign extraction sums the expansion in rationals or
evaluates the rational determinant.

## Scope and source

The algorithm follows Jonathan Richard Shewchuk,
[Adaptive Precision Floating-Point Arithmetic and Fast Robust Geometric
Predicates](https://doi.org/10.1007/PL00009321), *Discrete & Computational
Geometry* 18 (1997), 305–363, and
[`orient2dadapt` in predicates.c](https://www.cs.cmu.edu/afs/cs/project/quake/public/code/predicates.c).
It uses the same head, mixed and tail product groups. Here the initial
filter rounds on a common grid, the subtraction tails are recovered together
with the heads, and a bit-position guard replaces the floating error constants
and approximate first-order correction. The mixed terms are accumulated
exactly by repeated grow. The integer fallback extends the decision to all
finite exponents. No claim is made about the C program's execution or timing.

`Backend F α` supplies coordinate conversion, negation, `Ops` and `Bands`.
`Laws` requires value preservation on successful finite reads, exact
negation and zero, exact successful sum and product pairs, local sum
separation and valid bit bands. Nearest rounding of the heads is a backend
choice. The generic proof uses only the pair identities and separation.
The test-only backend rounds each scalar and residual using the binary64
nearest-even reference grid and checks the pair contracts. It uses rational
scalar operations and proves `Laws` for all inputs. A packed implementation
can instantiate the same contracts without changing the predicate proof.

## Reproduce

```bash
lake build --wfail +Silmaril.Numeric.Expansion.Integration.Orient2d.Tests
for m in Silmaril.Numeric.Expansion.Integration.Orient2d.{Defs,Thms,Tests} \
         Silmaril.Proofs.Numeric.Expansion.Integration.Orient2d.{Guard,Stages,Correctness}; do
  lake env leanchecker "$m" || exit 1
done
```

The kernel examples check a product residual of $-2^{-104}$, both sides of
the exponent guard, a first-order decision with nonzero quadratic remainder,
a purely quadratic sign, and exact cancellation. They also distinguish a
safely omitted subnormal product from one that must reach the integer
fallback, and cover overflow on translation, signed zero and NaN.
