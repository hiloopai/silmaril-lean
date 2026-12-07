module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

theorem replay (k : Skeleton.Certificate tc o first u es) (m : MemoryAssertions.Capture)
    (a : Algebra) (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (previous : CommonWindow.Holds a src p en it)
    (ok : check k m a src p en it = true) : Holds a src p en it := by
  simp only [check, Bool.and_eq_true] at ok
  refine ⟨previous, ok.1.2, ?_⟩
  intro r hr
  have has := List.all_eq_true.mp ok.2 r hr
  cases h : atSlot p.scalar r.ordinal with
  | none => simp [h] at has
  | some q =>
    simp only [h, Option.any_some, Bool.and_eq_true] at has
    exact ⟨q, rfl, has.1, beq_iff_eq.mp has.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport
