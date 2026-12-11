# Adaptive 3D orientation, in-circle and in-sphere tests

Use [`Geometry.decide64`](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Binary64/Defs.lean)
for all three stages on binary64, or [`Geometry.decideGrid`](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Defs.lean)
for two stages on any interchange format. Pass a query such as
`.insphere a b c d e`. All coordinates are packed binary
words of the same IEEE interchange format. The result is `none` exactly when
an input is infinite or NaN. Both signed zeros denote zero. Otherwise the
result records a sign (`.lt`, `.eq`, `.gt`) and a path (`.filter`, `.refinement` or `.exact`).
[`Geometry.adaptive`](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Expansion.lean)
accepts a custom expansion backend.

## Order and meaning

The [specification](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Matrices.lean)
takes the determinant of the following rows in argument order. The last
argument is the point being tested. Axes use right-handed Cartesian coordinates.

| Query | Row for each point | Positive sign |
| --- | --- | --- |
| `orient3d a b c d` | x, y, z, 1 | d below the oriented plane abc |
| `incircle a b c d` | x, y, x²+y², 1 | d inside for counterclockwise abc |
| `insphere a b c d e` | x, y, z, x²+y²+z², 1 | e inside for positive `orient3d a b c d` |

[`polynomial_eq_det`](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Thms.lean)
identifies each plan with Mathlib's signed permutation determinant
(`Matrix.det_apply`). The three permutation theorems include moving the
last point. Odd permutations negate the determinant. `orient3d_normal`
identifies the first polynomial with −((b−a) × (c−a)) · (d−a).
Given a center equidistant from the defining points, `incircle_power` and
`insphere_power` factor the determinant into the defining orientation times
(squared radius − squared distance to the test point). In the
nondegenerate case zero means on the plane, circle or sphere. The API
returns the algebraic sign even for degenerate defining points. It does
not construct a center or assume a unique circle or sphere in that case.

## One plan per predicate

Translate the defining points by the last point. Write `ab = ax·by − ay·bx`
for the xy minor, `abc = az·bc − bz·ac + cz·ab` for the volume, and L for
the squared length of a translated point. Orientation returns `abc`.
The circle plan returns `La·bc − Lb·ac + Lc·ab`. The sphere plan reuses
six xy minors to compute `(Ld·abc − Lc·abd) + (Lb·acd − La·bcd)`.

The [determinant proof](../../../../Silmaril/Proofs/Numeric/Expansion/Integration/Geometry/Determinant.lean)
changes the lift column by a linear combination of the Cartesian and
constant columns, subtracts the last row from the others and expands
along the constant column. The [plan proof](../../../../Silmaril/Proofs/Numeric/Expansion/Integration/Geometry/Plan.lean)
transports any relation preserved by equal-degree sums and differences
and degree-adding products. This gives homogeneity, integer-to-rational
conversion, enclosures, size bounds and expansion correctness without
requiring the approximate operations to satisfy ring laws.

## Decision stages

1. **Common-scale filter.** Use the [packed coordinate rounding and precision bound](adaptive-orient2d.md)
   with a single shift d across all axes. Independent axis scales would
   change the relative weights in the lifts. With precision p and input
   shifts s, choose d = max(s) + max(0, p−29). In units of H = 2ᵈ times
   the least quantum, round to nearest with ties away from zero. Represent
   twice the rounded value by an integer center and radius 1. The input
   ball encloses twice the exact coordinate divided by H.
2. **Optional expansion.** On a filter miss, encode each original coordinate
   as a zero-eliminated singleton. Evaluate with [expansion sums and
   products](expansion.md), negating the right words for subtraction.
   `expansion_spec` proves exact value and nonoverlap from `Backend.Lawful`.
   `refine_sound` reads only the leading word, including the empty zero.
   An encoding or transform may return `none`, for example on overflow
   or a residual below its working range. The whole query then falls back.
3. **Exact grid.** Use signed integer indices of the original packed words.
   `gridDet_exact` proves that multiplying the integer result by the positive
   least quantum raised to the degree reconstructs the rational determinant.

The [filter proof](../../../../Silmaril/Proofs/Numeric/Expansion/Integration/Geometry/Filter.lean)
adds radii for sums and differences. For centers a, b and radii r, s,
the product has center ab and radius |a|s + r|b| + rs. The final closed
ball contains the determinant scaled by (2/H) raised to the degree.
Accept only if the ball excludes zero. This branch uses right shifts
and integer ball arithmetic. It never builds the exact grid indices,
evaluates the rational determinant or calls the refinement.

| Query | Degree k | Terms T | Filter magnitude bits | Expansion length bound |
| --- | ---: | ---: | ---: | ---: |
| `orient3d` | 3 | 6 | 96 | 192 |
| `incircle` | 4 | 12 | 128 | 1,536 |
| `insphere` | 5 | 72 | 162 | 36,864 |

Replacing subtraction by addition and every input by M bounds the final
center magnitude plus radius by T(2M)ᵏ, with M = 2³⁰ + 1. Each reported
bit bound is exclusive at the corresponding power of two. For the exact
integer magnitude use M = 2 raised to `Filter.indexBits F`.
[`expansion_length`](../../../../Silmaril/Proofs/Numeric/Expansion/Integration/Geometry/Refinement.lean)
bounds successful output length by T·4ᵏ/2 even without backend laws.
These are conservative bounds. Wide exponent gaps, large offsets and
cancellation can force a miss. Expansion products use repeated sums and
can be expensive. There is no runtime or fixed machine-word claim.

## Binary64 products and leading sign

`decide64 q` defaults to `.split`. Use `decide64 q .fused` to select
an explicitly fused product residual throughout the expansion. Both
modes use the [packed backend](expansion-packed.md) and its guarded
unordered TwoSum. Splitting requires a conservative exponent window
for nonzero products. The fused transform instead checks a finite
rounded head and alignment to the least subnormal quantum. Neither
mode retries with the other.

The [binary64 contracts](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Binary64/Thms.lean)
discharge all backend laws. On success, emptiness gives zero and the
last word's sign bit gives the strict sign. No final normalization,
band scan or exact sum is needed. The list routines still observe
component values for zero elimination, and packed arithmetic uses the
library's IEEE model. The algorithm has no hardware FMA requirement.

`decide64_spec` is unconditional. `decide64_sign` proves agreement
with the grid decision for either mode. `decide64_exact_iff` characterizes
the grid path by finiteness, an inconclusive filter and a rejected
expansion. For instance, the least subnormal times one is outside the
split window but the fused product succeeds. Its square is below the
binary64 lattice and forces fallback if the plan needs it.

## Proof boundary and checks

`decideGrid_spec` is unconditional for all packed queries. `adaptive_spec`
requires exact encoding and negation, exact successful pairs, sum separation,
valid word bands and a zero word. The generic layer leaves the choice of
packed transforms to the backend. It evaluates the full translated expansion
on a miss and does not implement Shewchuk's successive tail corrections.

The [kernel examples](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Tests.lean)
check paths as well as signs, including a rounded center of the wrong sign,
one-ULP neighbors on each side of the unit circle and sphere, subnormal
powers, an overflowing coordinate difference, degeneracies and specials.
The [binary64 examples](../../../../Silmaril/Numeric/Expansion/Integration/Geometry/Binary64/Tests.lean)
also check a surviving −2⁻¹⁰⁴ residual, squared tangential displacements,
empty expansions and the two product guards.

```sh
lake build --wfail +Silmaril.Numeric.Expansion.Integration.Geometry.Tests \
  +Silmaril.Numeric.Expansion.Integration.Geometry.Binary64.Tests
```

## References

Jonathan Richard Shewchuk, [*Adaptive Precision Floating-Point Arithmetic
and Fast Robust Geometric Predicates*](https://doi.org/10.1007/PL00009321),
Discrete & Computational Geometry 18 (1997), 305–363. See the
[author's overview](https://www.cs.cmu.edu/~quake/robust.html) and
[`predicates.c`](https://www.cs.cmu.edu/afs/cs/project/quake/public/code/predicates.c)
(`orient3dfast`, `incirclefast`, `inspherefast` and the corresponding
adaptive predicates, SHA-256
`f8662c3f407d1c1c5dcd4dd49ea8b8ddd801a71827d65734206ddc3741792029`).
The conventions agree with these predicates. The filter bounds above
come from fixed-point rounding and ball arithmetic. The proofs cover
this Lean algorithm and do not certify the published floating-point
constants or the C implementation. Packed inputs follow
[IEEE 754-2019](https://standards.ieee.org/ieee/754/6210/) §3.4.
