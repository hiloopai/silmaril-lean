# Possible string agreement

The generic agreement API lives in `Silmaril.Prelude.PossibleString.Agreement`.
`AgreeOn region left right` is equality of the complete possible-value set at
each address. `SubOn` and `SameDefinedOn` expose weakening and support
conditions separately. `RefinesOnSameSupport` combines those conditions, while
`OverlapAgreesOn` and `CompatibleOn` compare addresses defined by both points.
The range lemmas use `Set.Ico`, require the ordering needed for a split, and
include an explicit empty-range theorem. `product_eq_without_agreement` is a
kernel-checked witness that an everywhere-empty factor can hide a disagreement
in a product. Equality compares cells, while a product factor can discard
information at holes.

This slice depends on provisional core commit `e7323b0f8ad4451de7cdb1d9d12e94c79e99adb3`
from [PR #7475](https://github.com/hiloopai/silmaril-lean/pull/7475). The final
import should follow the reviewed split of that core module.

## Checking

```text
docker build --network host -f .devcontainer/Dockerfile --target development -t silmaril-dev .
docker run --network host --rm --user root \
  -v "$PWD:/workspaces/silmaril" -w /workspaces/silmaril silmaril-dev \
  lake build --wfail +Silmaril.Prelude.PossibleString.Agreement.Thms
```
