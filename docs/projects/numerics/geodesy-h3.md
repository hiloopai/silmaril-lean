# H3 v4.4.1 cell words and a planar hexagon

## Cell word contract

Import `Silmaril.Science.Geodesy.H3.Thms` for the cell-word API. The source is
Uber H3 v4.4.1 at commit `70d4c9e5007d74d77714afa44d5a2e52606828bf`.
The input `Index` is a 64-bit word. `isValidCell` decides `Index.Valid` by
checking the extracted fields. The specification expresses the field rules
directly, leaving the C implementation's word-parallel digit checks to the
upstream implementation. [H3 field definitions](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/include/h3Index.h#L28-L88)
and [validation](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/lib/h3Index.c#L207-L380).

| Bits (most to least significant) | Field and valid values |
| --- | --- |
| 63 | High bit, 0 |
| 62–59 | Mode, 1 for cells |
| 58–56 | Reserved, 0 |
| 55–52 | Resolution, 0 through 15 |
| 51–45 | Base cell, 0 through 121 |
| 44–0 | Fifteen three-bit digits. Active digits are 0 through 6. Unused digits are 7. |

`Index.digit` uses a zero-based `Fin 15` slot. Slot 0 is the upstream
resolution-1 digit (bits 44–42). The active slots form a prefix whose length is
the resolution. For the twelve pentagon bases (4, 14, 24, 38, 49, 58, 63, 72,
83, 97, 107, 117), the first nonzero active digit must be in 2 through 6 if it
exists. An all-zero prefix is legal, as is digit 1 after an active nonzero
digit. [Pentagon table](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/lib/h3Index.c#L36-L39),
[deleted subsequence](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/lib/h3Index.c#L316-L336)
and [digit extraction](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/include/h3Index.h#L126-L142).

`cellToParent` first checks the word and returns `.invalidCell` on failure.
This is a Lean API guard. On valid words its integer target checks and packed
result follow the upstream operation. A target outside 0 through 15 gives
`.resolutionDomain`, and an in-range target finer than the input gives
`.resolutionMismatch`. The packed update changes the resolution and sets the
suffix after the target to 7. An already unused digit is 7 by validity.
`cellToParent_spec` gives the validity and fields of a successful result.
`Index.atResolution_self` and `Index.atResolution_atResolution` give identity
and composition of the packed truncation. [Upstream parent operation](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/lib/h3Index.c#L409-L432).

## Geometry and containment

H3 uses inverse face-centered gnomonic projection onto a sphere. Face seams
can require additional boundary vertices. In particular, the Class III
boundary paths handle edges crossing icosahedron faces, and the pentagon
boundary uses its own face-overage handling. The hierarchy above gives exact
logical ancestry. The upstream documentation describes geographic containment
across resolutions as approximate. This development makes no claims about
Earth footprints, point indexing, or neighbors. [H3 overview](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/core-library/overview.md#L8-L18),
[hexagon seam handling](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/lib/faceijk.c#L672-L708),
[pentagon boundary handling](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/h3lib/lib/faceijk.c#L499-L526)
and [hierarchical containment](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/highlights/indexing.md#L8-L21).

`Silmaril.Science.Geodesy.PlanarHex.Thms` describes an independent Euclidean
model. The filled hexagon is the convex hull of six explicit vertices
in `EuclideanSpace ℝ (Fin 2)`. They are scaled by a circumradius and translated
to the supplied center. The hull is compact and therefore closed. For a
nonnegative circumradius `r`, the center
replacement error is at most `r`, the exact diameter is `2 * r`, and a reported
center within `ε` of the model center has error at most `r + ε` over the whole
hexagon. The zero-radius case is included. All lengths use the units of the
plane.

## Generic cover adapter

For a metric space `X`, supply a footprint `F i : Set X`, a representative
`c i : X`, and a radius upper bound `R i` for each selected identifier `i`.
Prove `dist x (c i) ≤ R i` for every `x ∈ F i`. A cover of a query set `Q`
additionally needs evidence that `Q ⊆ ⋃ i ∈ selected, F i`. Together these
certificates give each query point a selected representative within the
corresponding radius. For footprints in the planar model, the center theorem
supplies the radius certificate, and the reported-center theorem allows
location error.

An H3 application would first need a verified footprint and center in the
chosen metric and CRS. For example, a single-chart transfer would need a
verified chart on the entire footprint and its center, containment of the
chart image in an appropriate planar hexagon, a proven resolution-dependent
scale in chart units, and an upper Lipschitz bound `L` for the inverse chart
on the relevant domain. These hypotheses would transfer a chart radius `r`
to a metric radius `L * r`. An offset between the chart's model center and
the chart image of the reported center needs its own bound. A seam-crossing
cell needs certified pieces and a common representative with bounds valid
for all pieces. Pentagon cases need separately justified enclosures. H3 word
validity and logical ancestry provide none of these geometric certificates.

## Checking

```sh
lake build --wfail +Silmaril.Science.Geodesy.H3.Tests \
  +Silmaril.Science.Geodesy.PlanarHex.Tests
```

The word fixtures include upstream's `setH3Index(5, 12, 1)` literal, the
deleted paths `[1]` and `[0, 1]` on pentagon bases, a legal path `[0, 2, 1]`,
an all-zero path at resolution 15, and the parent operation's payload and
resolution errors. The literals and parent results can be checked using
`isValidCell`, `setH3Index`, and `cellToParent` from the pinned C source.
[Upstream validation fixtures](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/apps/testapps/testH3Index.c#L46-L163),
[packed literal](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/apps/testapps/testH3Index.c#L190-L204)
and [parent fixtures](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/src/apps/testapps/testCellToParent.c#L22-L56).

H3 is a source reference. The cell-word model uses Lean core and the planar
development uses the repository's pinned Mathlib.

SHA-256 of the upstream field header and index implementation at the pinned
commit, with paths relative to the H3 checkout.

```text
160d07ff25a534452b1a935f21dd5351968d486e5e09f17a5bad317b7c937002  src/h3lib/include/h3Index.h
3bb188244c103db9f35ec7755fa361eba4b5e4c6651b6369fc89d6f127910a64  src/h3lib/lib/h3Index.c
```
