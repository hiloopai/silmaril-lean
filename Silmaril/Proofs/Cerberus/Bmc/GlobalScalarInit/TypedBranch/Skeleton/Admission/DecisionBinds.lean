module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds

theorem replay {w : ReturnJoin.Valuation} {s : Slice} {e : Enumerator.Capture}
    {it : Enumerator.Iteration} {g : GuardBinding.Capture} (h : check w s e it g = true) : Holds w s e it g := by
  simp only [check, Bool.and_eq_true] at h
  intro i mem
  have root := List.all_eq_true.mp h.2 i mem
  cases eq : atSlot s i with
  | none => simp [eq] at root
  | some q =>
    simp [eq, Bool.and_eq_true] at root
    exact ⟨q, rfl, root⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds
