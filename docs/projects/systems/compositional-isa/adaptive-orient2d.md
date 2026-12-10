# Adaptive orientation of packed binary points

[`orient2d a b c`](../../../../Silmaril/Numeric/Expansion/Predicate/Defs.lean)
takes three `Point F` values in the same IEEE binary interchange format.
It returns `none` if any coordinate is infinite or NaN. Otherwise it returns
an `Answer` with a sign and the path that decided it. For Cartesian axes with
y increasing upwards, `.gt` means counterclockwise, `.lt` clockwise and
`.eq` collinear, including coincident points. Both signed zeros denote zero.

[`orient2d_spec`](../../../../Silmaril/Numeric/Expansion/Predicate/Thms.lean)
identifies the sign with that of the exact rational determinant
`D = (ax − cx)(by − cy) − (ay − cy)(bx − cx)` on the decoded coordinates.
`collinear_iff` characterizes the zero result and its path. There are no
restrictions on separation, exponent spread or the size of intermediate
products. The domain is the encoded coordinates themselves.

## First decision

The [filter](../../../../Silmaril/Numeric/Expansion/Filter/Defs.lean) rounds
to a common fixed-point scale on each axis. Let `q = 2^qmin` be the least
quantum. A finite coordinate has magnitude `m · 2^s · q`, where `s` is the
biased exponent minus one, clamped at zero. The significand `m` includes
the implicit leading one only for normal numbers.

For the three coordinates on each axis choose
`d = max(sa, sb, sc) + max(0, p − 29)`, where `p` is the format precision.
In units of `H = 2^d · q`, round the magnitude by taking
`(((2m) >> (d − s)) + 1) / 2` with integer division, then restore the sign.
This rounds to nearest, ties away from zero. The [coordinate theorems](../../../../Silmaril/Numeric/Expansion/Filter/Thms.lean)
bound the absolute error by half a unit, using
[`Precision.signed_error`](rounding-precision.md) to transfer the magnitude
bound. Even a gap of thousands of exponent steps requires only a right shift
of the doubled significand.

Let `X, Y` and `U, V` be the rounded coordinates of a and b after subtracting
the rounded coordinates of c. Each translated difference has error at most
one. For the first product the linear terms contribute at most `|X| + |V|`
and the product of the errors at most one. Combining both products gives

```text
C = X·V − Y·U
R = |X| + |V| + |Y| + |U| + 2
|D / (Hx·Hy) − C| ≤ R
```

`enclosure` proves this inequality. Since both units are positive,
`filter_sound` certifies a sign when `C > R` or `C < −R`. Touching zero
is inconclusive. The filter computes neither the rational units nor the
full grid indices. The 29-bit choice bounds each rounded magnitude by 2²⁹
including a carry, each difference by 2³⁰ and each product by 2⁶⁰.
`estimate_bound` gives `|C| ≤ 2⁶¹` and `0 ≤ R ≤ 2³² + 2`.
A large common offset can erase small differences and increase fallback use.

## Exact decision and refinement

On a miss, `gridDet` translates and multiplies signed indices `±(m << s)`
using Lean integers. `gridDet_exact` gives `D = gridDet · q²`.
`gridDet_bound` states that the magnitude is strictly below `2^(2B + 3)` units,
where `B = p + expMax − 2` and `expMax` is the all-ones exponent field.
For binary64, `B = 2098` and the determinant needs at most 4199 magnitude
bits. Neither stage depends on floating-point product range, ambient
rounding modes or exception flags. The proofs concern Lean arithmetic.
There is no machine-code, timing or hardware floating-point claim.

`orient2dWith refine` inserts a partial decision between the two stages.
`orient2dWith_spec` requires `Sound refine`, meaning every returned sign
agrees with `orientation` on finite inputs. A future packed expansion
can return `none` whenever its range or error-free transform conditions
fail. The default skips refinement. The same coordinate bounds could serve
`orient3d` or `incircle`, each of which needs a separate determinant error proof.
For `incircle`, squared distances also require a common scale or explicit
axis weights.

## Relation to Shewchuk

The determinant, sign convention and adaptive sign decision follow
Jonathan Richard Shewchuk, [*Adaptive Precision Floating-Point Arithmetic and
Fast Robust Geometric Predicates*](https://doi.org/10.1007/PL00009321),
Discrete & Computational Geometry 18 (1997), 305–363. See the
[author's overview](https://www.cs.cmu.edu/~quake/robust.html) and
[`predicates.c`](https://www.cs.cmu.edu/afs/cs/project/quake/public/code/predicates.c)
(`exactinit`, `orient2d`, `orient2dadapt`, SHA-256
`f8662c3f407d1c1c5dcd4dd49ea8b8ddd801a71827d65734206ddc3741792029`).

Shewchuk uses floating-point differences and products, a first error
coefficient `(3 + 16ε)ε` and adaptive floating-point expansions. Here the
first bound comes from rounding coordinates to fixed-point grids, and the
fallback computes an integer determinant. The proof covers this alternative
algorithm only. The packed input interpretation follows
[IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/) §3.4.

## Check

The [kernel examples](../../../../Silmaril/Numeric/Expansion/Predicate/Tests.lean)
exercise both signs, degeneracy, a rounded center with the wrong sign,
cancellation to zero, interval endpoints, ties, nonfinite rejection,
subnormal and extreme inputs, and a sound partial refinement.

```sh
lake build --wfail +Silmaril.Numeric.Expansion.Predicate.Thms +Silmaril.Numeric.Expansion.Predicate.Tests
```
