module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Semantics.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix

open GuardBinding.Semantics.Decision (wireName minName maxName)

/-- Unlike the original-return implication, success here *supplies* truth of
all selected installed roots in the extension, including the converter roots. -/
theorem replay (v : Valuation) (s : Slice) (e : Enumerator.Capture) (it : Enumerator.Iteration)
    (g : Projected.Execution) (a : Arithmetic) (selected : CatSource.Semantics.Selected v)
    (checked : check v s e it g 23 a = true) :
    let w := extend v 23 a
    linked s e it g = true ∧
      (∀ q ∈ s.slots, eval w s q.installed = some (.bool true)) ∧
      eval w s s.guard = some (.bool true) ∧
      eval w s s.original = some (.loadedInt (.specified 23)) := by
  simp only [check, satisfied, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨_, link⟩, hasCore⟩, _⟩, lo⟩, hi⟩, roots, guard⟩ := checked
  cases hc : core s with
  | none => simp [hc] at hasCore
  | some c =>
    let w := extend v 23 a
    have h : CatSource.Semantics.Selected w :=
      ⟨selected.guardSource, selected.guardValue, selected.yesActive, selected.noInactive,
        selected.resultSource, selected.resultValue, selected.forwardClock, selected.forwardMo⟩
    exact ⟨link, roots, guard, original_of_selected w s c h lo hi
      (roots _ c.slotsMem.2.2) (roots _ c.slotsMem.2.1) (roots _ c.slotsMem.1)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.ReturnJoin.Prefix
