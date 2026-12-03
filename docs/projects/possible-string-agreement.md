# Possible string agreement

The generic agreement API lives in `Silmaril.Prelude.PossibleString.Agreement`.
`AgreeOn region left right` is equality of the complete possible-value set at
each address. `SubOn` and `SameDefinedOn` expose weakening and support
conditions separately. `RefinesOnSameSupport` combines those conditions, while
`OverlapAgreesOn` and `CompatibleOn` compare addresses defined by both points.
`ActualSupportOn` records the support actually present in a point after
restriction to a region. `SameDeclaredFootprint` remains a separate relation,
since equal declared regions do not imply equal actual supports for partial
points.
The range lemmas use `Set.Ico`, require the ordering needed for a split, and
include an explicit empty-range theorem. `product_eq_without_agreement` is a
kernel-checked witness that an everywhere-empty factor can hide a disagreement
in a product. Equality compares cells, while a product factor can discard
information at holes.

The public laws include the equivalences between full agreement, mutual
`SubOn`, support equality plus one-sided exactness, and support equality plus
overlap agreement. Directed exactness and overlap agreement become equivalent
under the stated support-inclusion and determinism hypotheses. The
`optionPoint` lemmas provide the common `some` and `none` membership interface
for byte and Option exercises. Overlap compatibility remains a relation on
the common support and does not become full equality for nondeterministic
points. The checked witnesses `sameDeclaredFootprint_not_sameActualSupport`
and `sameActualSupport_not_agree` keep declared bounds, actual support and
value equality distinct. `optionPoint` is the explicit-hole-tag embedding from
`Point` to `Point (Option α)`. It remains separate from a future shared reader
to-Point embedding.

This slice depends on provisional core commit `e7323b0f8ad4451de7cdb1d9d12e94c79e99adb3`
from [PR #7475](https://github.com/hiloopai/silmaril-lean/pull/7475). The final
import should follow the reviewed split of that core module.

The generic definitions are ready for a later adapter that maps wrapped
`Memory.footprint` values to `ActualSupportOn` and maps exact byte reads to
`AgreeOn`. That adapter belongs with the reviewed wrapped footprint and
canonical Memory modules. This PR does not duplicate those types or codecs.

## Checking

```text
docker build --network host -f .devcontainer/Dockerfile --target development -t silmaril-dev .
docker run --network host --rm --user root \
  -v "$PWD:/workspaces/silmaril" -w /workspaces/silmaril silmaril-dev \
  lake build --wfail +Silmaril.Prelude.PossibleString.Agreement.Thms
```
