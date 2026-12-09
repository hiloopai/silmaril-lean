module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

theorem certify {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    {base : Int} {m : Enumerator.Pnvi} (old : BindTail.Holds a k d src p en it)
    (inventory : indexed src p en it = true) (prior : replays (apply a base m) src p en = true)
    (ok : check a k.bindings p en it base m = true) : Holds a k d src p en it base m := by
  simp only [replays, Bool.and_eq_true] at prior
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨old, inventory, fun r hr => beq_iff_eq.mp (List.all_eq_true.mp prior.1 r hr),
    beq_iff_eq.mp prior.2, ?_, beq_iff_eq.mp ok.1.2, ?_⟩
  · exact ok.1.1.1.1.1.1.2
  · rintro ⟨⟨i,r⟩,f⟩ hr
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 ((i,r),f) hr)
    exact ⟨h.1, beq_iff_eq.mp h.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven
