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

The namespace is `Silmaril.Numeric.Expansion.Predicate`. Choose the first
stage explicitly. Both entry points share the sign contract and fallback.

| Entry point | Format | First stage |
| --- | --- | --- |
| [`Packed.orient2d`](../../../../Silmaril/Numeric/Expansion/Predicate/Packed/Defs.lean) | binary64 | Nearest-even arithmetic with Shewchuk’s first coefficient |
| `orient2d` | Any `Std.Interchange` | Bounded fixed-point arithmetic |

## Packed binary64 filter

`Packed.estimate?` performs the following operations, with `RN` denoting
a **separate** binary64 nearest-even rounding each time.

```text
L = RN(RN(ax − cx) · RN(by − cy))
R = RN(RN(ay − cy) · RN(bx − cx))
C = RN(L − R)
s = RN(|L| + |R|)
B = RN(A · s)
```

Here `u = 2⁻⁵³` and `A = (3 + 16u)u`. The packed constant
`0x3cb8000000000004` has exactly that value. `Packed.filter?` returns
the sign bit of `C` as an ordering only when `B < |C|`.
The [primitives](../../../../Silmaril/Numeric/Expansion/Filter/Packed/Defs.lean)
use the bit-preserving `Binary64.equivF64` and Lean's `F64` arithmetic,
comparison and sign mask. Its software model uses integer significands
and exponents. The first stage performs no rational arithmetic, fixed-point
rescaling, grid determinant or fused operation.

### Runtime range checks

The dispatcher rejects all nonfinite inputs. Subnormal coordinates are
allowed. Every primitive checks its packed output. A normal result passes.
A zero difference passes only for numerically equal operands. A zero product
passes only with a zero operand. The magnitude sum must be normal.
Consequently a nonzero product rounded to zero, any subnormal result and
any overflow (including in the sum) cause a miss. The threshold multiplication
has the same product guard. Guard failures return `none` from the filter,
so a finite triple remains eligible for refinement or the exact fallback.

### Why the rounded threshold suffices

The [local bounds](../../../../Silmaril/Numeric/Expansion/Filter/Packed/Thms.lean)
use `v = u / (1 − u)`. For each accepted rounded result `r` of an exact
operation `z`, they prove `|z − r| ≤ v·|r|`. Finiteness excludes overflow
because the model packs infinity on nearest-even overflow. This discharges
the range premise of the [IEEE bridge](../../../../Silmaril/Numeric/Ieee754/Std/CoreBridge.lean).
For normal exact magnitudes, [`Precision.normal_error`](rounding-precision.md)
gives `u·|z|`. An exact magnitude below 2⁻¹⁰²² can round up to the least
normal. In that case `Precision.subnormal_error` gives an absolute bound
of 2⁻¹⁰⁷⁵, at most `u·|r|`. Accepted zero results are exact.

The two subtractions and multiplication per product give a total error
of at most `α·|L|` or `α·|R|`, where `α = (1 + v)³ − 1`.
Both rounds computing `B` can decrease the result. The local bounds give
`A·(|L| + |R|) ≤ (1 + v)²·B`. The kernel checks the binary64 constant
inequality `α·(1 + v)² ≤ (1 − v)·A`. Including the final subtraction,
[`Packed.enclosure`](../../../../Silmaril/Numeric/Expansion/Predicate/Packed/Thms.lean)
proves

```text
B ≥ 0
|D − C| ≤ (1 − v)·B + v·|C|
```

Thus `B` is a **sign threshold**. The right-hand side is the certified
absolute error radius. When `B < |C|`, that radius is strictly smaller
than `|C|`. `Packed.filter_sound` proves the sign decision,
`Packed.orient2d_spec` covers every input and `Packed.collinear_iff`
characterizes degeneracy and its exact path.

## Common-scale filter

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
bits. The fallback is independent of floating-point product range,
ambient rounding modes and exception flags. The proofs concern Lean arithmetic.
There is no machine-code, timing or hardware floating-point claim.

`Packed.orient2dWith refine` and `orient2dWith refine` accept the same
partial refinement. `Packed.orient2dWith_path` specifies the order of
decisions. Each sign theorem requires `Sound refine`, meaning every returned
sign agrees with `orientation` on finite inputs. For an
[expansion backend](expansion-orient2d.md) satisfying `Orient2d.Laws k`,
pass `Orient2d.refine k` and use `Orient2d.refine_sound` to discharge
this condition. The packed tests check this composition. The default skips
refinement. The same coordinate bounds could serve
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

The packed binary64 filter uses Shewchuk's operation order for the determinant
and his `ccwerrboundA`. It always checks the absolute sum and threshold,
omitting the early exits for opposite signs or a zero product in the C code.
It requires strict separation, adds range checks and uses the backward
error argument above. The fixed-point filter has its own bound.
Both default predicates fall back to the integer grid. Shewchuk's
`orient2dadapt` uses progressively more accurate floating-point expansions.
The theorems cover the Lean algorithms only. The packed input interpretation follows
[IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/) §3.4.

## Check

The [kernel examples](../../../../Silmaril/Numeric/Expansion/Predicate/Tests.lean)
exercise both signs, degeneracy, a rounded center with the wrong sign,
cancellation to zero, interval endpoints, ties, nonfinite rejection,
subnormal and extreme inputs, and a sound partial refinement.
The [packed examples](../../../../Silmaril/Numeric/Expansion/Predicate/Packed/Tests.lean)
also check a positive center for a negative determinant, a sum and threshold
that both round down, the three- and four-ulp decisions near one, and
rejection of differences, products or sums outside the safe range.

```sh
lake build --wfail +Silmaril.Numeric.Expansion.Predicate.Packed.Thms \
  +Silmaril.Numeric.Expansion.Predicate.Packed.Tests +Silmaril.Numeric.Expansion.Predicate.Tests
```
