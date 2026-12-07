module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BinaryPowers.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

theorem certify {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (source : Dependencies.Checks k d) (old : BinaryPowers.Holds a src p en it)
    (inventory : indexed src p it = true)
    (ok : check (apply a k.bindings k.shape) k.bindings k.shape d en it = true) :
    Holds (apply a k.bindings k.shape) k d src p en it := by
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨BinaryPowers.preserve_fallback _ old, source.projected, inventory,
    ⟨beq_iff_eq.mp ok.1.1.1.2, beq_iff_eq.mp ok.1.1.2⟩, ok.1.2, ?_⟩
  rintro ⟨⟨c,r⟩,i⟩ hr
  have h := List.all_eq_true.mp ok.2 ((c,r),i) hr
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid
