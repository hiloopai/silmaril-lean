module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds

theorem replay {w : ReturnJoin.Valuation} {s : Slice} {e : Enumerator.Capture}
    {it : Enumerator.Iteration} {c : WritePayload.Capture} (h : check w s e it c = true) : Holds w s e it c := by
  simp only [check, Bool.and_eq_true] at h
  refine ⟨h.1.2, ?_⟩
  intro p mem
  have row := List.all_eq_true.mp h.2 p mem
  cases eq : atSlot s (93 + p.slot) with
  | none => simp [eq] at row
  | some q =>
    simp [eq, Bool.and_eq_true] at row
    exact ⟨q, rfl, row⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.StoreBinds
