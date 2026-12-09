module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

theorem certify {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (old : TargetImpl.Holds a k d src p en it) (inventory : indexed src p it = true)
    (ok : check (apply a u k.bindings) u k.bindings en it = true) :
    Holds (apply a u k.bindings) k d src p en it := by
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨TargetImpl.preserve_fallback _ old, inventory, ok.1.1.1.2,
    ⟨beq_iff_eq.mp ok.1.1.2, beq_iff_eq.mp ok.1.2⟩, ?_⟩
  rintro ⟨⟨c,r⟩,i⟩ hr
  have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 ((c,r),i) hr)
  exact ⟨h.1, beq_iff_eq.mp h.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest
