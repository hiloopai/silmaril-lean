module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

theorem certify {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (old : CommonRest.Holds a k d src p en it) (inventory : indexed src p it = true)
    (ok : check a p en it = true) : Holds a k d src p en it := by
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨old, inventory, ⟨beq_iff_eq.mp ok.1.1.2, beq_iff_eq.mp ok.1.2⟩, ?_⟩
  rintro ⟨i,r⟩ hr
  have h := List.all_eq_true.mp ok.2 (i,r) hr
  cases slot : atSlot p.scalar i with
  | none => simp [slot] at h
  | some q =>
    simp only [slot, Option.any_some, Bool.and_eq_true] at h
    exact ⟨q,rfl,h.1.1,beq_iff_eq.mp h.1.2,beq_iff_eq.mp h.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail
