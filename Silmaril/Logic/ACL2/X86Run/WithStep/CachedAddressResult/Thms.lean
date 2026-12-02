module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult

open Standard Object

/-- The equation uses the original ACL2 IF test and returns the supplied miss object unchanged. -/
theorem select_equation (linear entry state miss : Object) :
    selectResult linear entry state miss = eval Source.resultFormals Source.result (by decide)
      ![linear, entry, state, miss] := rfl

theorem select_present (linear entry state miss : Object) (present : entry ≠ nil) :
    selectResult linear entry state miss = ofList [nil, cachedAddress linear entry, state] := by
  simp [selectResult, present]

end Silmaril.Logic.ACL2.X86Run.WithStep.CachedAddressResult
