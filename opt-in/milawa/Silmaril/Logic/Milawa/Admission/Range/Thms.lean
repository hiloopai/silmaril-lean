module

public import Silmaril.Logic.Milawa.Admission.Range.Defs

public section

namespace Silmaril.Milawa.Admission

/-- A range can extend the checked prefix only after full structural equality
with the proposed entry history. Model existence comes from the live prefix. -/
theorem CheckedRange.link_hasModel {live proposed : State} (same : live = proposed)
    (model : live.HasModel) (range : CheckedRange proposed) : range.finish.HasModel :=
  range.preserves (same ▸ model)

end Silmaril.Milawa.Admission
