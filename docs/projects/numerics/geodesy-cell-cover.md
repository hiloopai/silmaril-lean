# Geodesy cell covers

`Silmaril.Science.Geodesy.CellCover.Thms` exposes a generic spatial cell model and
conditional error bounds for replacing points with cell representatives. It uses
Mathlib from the root Lake project's existing pins. S2, H3, and local hex grids
can supply independent adapters. [Definitions](../../../Silmaril/Science/Geodesy/CellCover/Defs.lean) · [Theorems](../../../Silmaril/Science/Geodesy/CellCover/Thms.lean)

## Cell and cover contract

- `CellGeometry` assigns each cell an owned footprint, a topologically closed
  footprint containing it, and a representative. The representative is a caller
  choice, such as a grid center. The radius proofs also work for representatives
  outside the footprint.
- `OwnedDisjoint` certifies pairwise disjoint ownership for a specified family,
  typically the cells at one resolution. `Covers` means that each target point
  lies in a selected footprint. `CoverChoice` supplies a containing selected
  cell for each target point. Disjoint ownership makes this choice unique for
  an owned cover. Closed footprints can share edges or vertices, and a closed
  cover can admit several choices there. `CoverChoice.ofCovers` supplies a
  classical choice when the caller only has the existence proof.
- A logical hierarchy is a caller-supplied relation on cell IDs, with the
  ancestor first. `Nested` is inclusion of the child's footprint in the
  parent's under the specified boundary convention. `HierarchyRespectsNesting`
  expresses the separate implication that an adapter can establish for its
  model and convention.

## Error bounds

`RadiusBound` supplies a nonnegative real radius `r` and evidence that every
point of the footprint has distance at most `r` to the representative.
`dist_to_representative_le` gives the point-to-center bound when the chosen
representative is the center. `dist_le_twice_radius` bounds every within-cell
pair by `2 * r`, and `diam_le_twice_radius` gives the same bound on `Metric.diam`.
These are upper bounds. The proofs require no witness attaining a radius or
diameter and apply to empty footprints as well. A closed-footprint certificate
also applies to the owned footprint. [Mathlib diameter source](https://github.com/leanprover/downstream-lean4/blob/569134c2fc750d92baa85d50cd925a7e20a93dd2/mathlib4/Mathlib/Topology/MetricSpace/Bounded.lean#L396-L454)

If `ε` certifies the chosen boundary convention for every selected cell, then
every target point is within `ε` of the representative returned by any
`CoverChoice`. Individual radii can be raised to a common `ε` with
`RadiusBound.mono`. This bound is from target points to their assigned
representatives. To compose it with model error, map every input to a model
point in the covered target and compare that point with the input's reference
point in the same pseudometric. An error of at most `δ` from reference to model
then gives at most `δ + ε` from reference to reconstructed representative. A
metric is a special case. Spherical angular, chordal, projected and ellipsoidal
bounds need an explicit conversion when their metrics or units differ.

## Adapter notes

- **S2.** Use valid `S2CellId`s and the ID parent or range API for the logical
  relation. Use `S2Cell` geometry for closed footprints and certify nesting for
  the modeled subdivision. `S2CellId` point indexing supplies a deterministic
  leaf choice at shared edges. A fixed-level ownership rule can use that
  choice and its ancestor, with a proof of closed membership. `GetCenter` is
  the subdivision center in S2's parameterization. `GetCovering` returns an
  exterior cover, and `GetInteriorCovering` returns cells contained in the
  target. Relate the modeled exterior cover to `Covers` and certify radius
  bounds in the metric used for reconstruction. [ID source](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell_id.h#L105-L124) · [ID hierarchy](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell_id.h#L256-L293) · [Cell subdivision and center](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell.h#L175-L192) · [Closed containment](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2cell.h#L263-L283) · [Region coverer](https://github.com/google/s2geometry/blob/a37aba69f14af676e9605cd9515c8aca6cef8342/src/s2/s2region_coverer.h#L177-L195)
- **H3.** Use `cellToParent` for logical ancestry. H3 describes geographic
  containment across resolutions as approximate. At a fixed resolution,
  `latLngToCell` can supply ownership on its valid domain once closed membership
  is proved. Use the region enclosed by `cellToBoundary` for the closed footprint
  and `cellToLatLng` for the grid representative, accounting for projection
  distortion in the radius certificate. The default polygon fill uses a
  center-based rule. For a region cover, choose a suitable fill mode and prove
  that its selected footprints cover the target. [Hierarchy and geographic containment](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/highlights/indexing.md#L5-L32) · [Parent API](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/api/hierarchy.mdx#L14-L19) · [Point indexing](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/api/indexing.mdx#L9-L17) · [Grid center](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/api/indexing.mdx#L116-L125) · [Boundary](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/api/indexing.mdx#L220-L222) · [Default fill](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/api/regions.mdx#L13-L22) · [Experimental fill modes](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/api/regions.mdx#L255-L265)
- **Local hex.** A planar adapter can use a Euclidean circumradius certified
  for the entire modeled hexagon and a boundary tie rule for ownership. To
  transport those bounds to geographic points, specify the chart domain and
  certify the distance conversion there. An adapter using H3 Local IJ needs a
  common origin and an admissible neighborhood, including treatment of failures
  near pentagons or chart seams. [H3 coordinate systems](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/core-library/coordsystems.md#L32-L54) · [Grid distance domain](https://github.com/uber/h3/blob/70d4c9e5007d74d77714afa44d5a2e52606828bf/website/docs/api/traversal.mdx#L14-L24)

## Checking

The regression module uses two adjacent real intervals with disjoint ownership
and two valid closed-cover choices at their shared boundary. It also exhibits a
logical edge whose child footprint extends beyond its parent, and checks the
radius, diameter and composed model-error bounds. [Regression module](../../../Silmaril/Science/Geodesy/CellCover/Tests.lean)

```sh
lake build --wfail +Silmaril.Science.Geodesy.CellCover.Thms +Silmaril.Science.Geodesy.CellCover.Tests
```
