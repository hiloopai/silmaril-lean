# Exact-real S2 quadratic cells

Import `Silmaril.Science.Geodesy.S2.Thms` and open `Silmaril.Science.Geodesy.S2`.
The model describes the charts and closed cell footprints of S2 Geometry
v0.13.1 with exact real numbers. Cartesian points and Euclidean distance use
Silmaril's existing `Prelude.Geometry3` API.

## Source pin

The source is Google S2 Geometry v0.13.1 at
`a37aba69f14af676e9605cd9515c8aca6cef8342`. The Lean definitions specialize to
the upstream default quadratic projection and number faces 0 through 5 as
`posX`, `posY`, `posZ`, `negX`, `negY`, `negZ`.
[Release commit](https://github.com/google/s2geometry/commit/a37aba69f14af676e9605cd9515c8aca6cef8342)

| Lean model | Pinned source |
| --- | --- |
| ST and UV intervals, maximum level 30 | [`s2coords.h` lines 127–147](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2coords.h#L127-L147) |
| Quadratic projection and square-root inverse | [`s2coords.h` lines 282–288 and 320–330](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2coords.h#L282-L330) |
| Six signed coordinate permutations and incident faces | [`FaceUVtoXYZ`](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2coords.h#L362-L371), [`kFaceUVWFaces`](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2coords_internal.h#L119-L130) |
| Geometric bounds and normalization of the projected ST center | [`s2cell_id.cc` lines 376–415](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell_id.cc#L376-L415), [`S2CellId::ToPoint`](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell_id.h#L146-L166), [`S2Cell::Subdivide`](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell.cc#L80-L112) |

## Verified geometry

- `stToUV` and `uvToST` are strictly increasing inverse maps between `[0,1]` and
  `[-1,1]`. The forward secant bounds are `4/3` and `8/3`, including intervals
  crossing the quadratic branch point.
- `faceUVToXYZ` gives raw cube directions. `faceUVChart` and `faceSTChart`
  normalize them to radius `R ≥ 0`. The `seams` table records all twelve
  edges with the incident faces and free-coordinate directions. `seam_uv`
  proves equality of the raw directions and `seam_st` proves equality of the
  normalized charts. Reversals use `w ↦ -w` in UV and `w ↦ 1-w` in ST.
- A level-`L` axis index `i` has closed interval
  `[i/2^L, (i+1)/2^L]`. UV bounds are exactly the coordinatewise image
  of the ST rectangle. Subdivision uses indices `2i` and `2i+1`.
  The four child footprints union to the parent, and the parent center lies
  on the boundary of all four children. Every positive-radius sphere point
  belongs to at least one cell at every supported level. Closed footprints
  can overlap along cell edges, face seams and corners.
  [Upstream point containment at shared face boundaries](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell.cc#L283-L306)
- `Cell.chord_center_le` puts the whole closed footprint in the Euclidean ball
  about the chart image of its ST midpoint, with radius `R (4√2/3) / 2^L`.
  The ST midpoint is taken before projection. The ST half-diagonal is
  `√2 / (2 · 2^L)`, the quadratic map contributes `8/3`, and common-face
  normalization contributes at most `1` on the unit sphere. For raw vectors
  `x,y` with lengths `a,b ≥ 1`, the proof uses
  `‖x-y‖² = (a-b)² + ab ‖x/a-y/b‖²`. Scaling the resulting points contributes
  the factor `R`.

The certified distance is the straight-line chord in Cartesian coordinates.
Great-circle length and ellipsoidal geodesics are separate distance models.
The Lean API leaves out floating-point conformance, IJ indexing and clipping
(including the composed UV-to-IJ conversion), face selection and tie-breaking,
Hilbert order, CellID encoding, and the S2 coverer.
[Upstream clipping and face selection](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2coords.h#L336-L406)
[Upstream coverer interface](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2region_coverer.h#L30-L82)

## Generic cover adapter

For a cover interface that takes pieces, representatives and per-piece chord
error, instantiate the piece with `Cell.footprint R`, the representative
with `Cell.center R`, and the error with `centerChordBound R c.level`.
`Cell.center_mem` gives the representative witness and
`Cell.chord_center_le` gives the uniform error proof. For a shared tolerance
`δ`, supply the inequality `centerChordBound R c.level ≤ δ` for each
selected cell. A cover of a target subset also needs a separate witness that
every target point belongs to some selected footprint. The level-coverage
theorem supplies that witness when taking all cells at one supported level
and the target lies on the positive-radius sphere. The adapter only requires
set membership and allows shared boundaries. The module relies on the
existing Prelude and Mathlib pins.

## Checks

```sh
lake build --wfail +Silmaril.Science.Geodesy.S2.Thms +Silmaril.Science.Geodesy.S2.Tests
make check CHECK_TARGETS='+Silmaril.Science.Geodesy.S2.Thms +Silmaril.Science.Geodesy.S2.Tests'
```

The fixtures exercise both quadratic branches, all six orientations,
preserving and reversing seams, a shared sibling boundary and a level-two
corner with a radius-scaled chord bound.
