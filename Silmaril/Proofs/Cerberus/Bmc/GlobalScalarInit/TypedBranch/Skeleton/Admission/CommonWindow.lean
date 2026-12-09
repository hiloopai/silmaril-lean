module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow.Defs

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow

open OrdinaryVerdicts.Reverse

theorem replay (w : ReturnJoin.Valuation) (x : Extension) (shape : Branch.Shape)
    (m : MemoryAssertions.Capture) (src : Inputs) (p : Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (ok : check w x shape m src p en it = true) : Holds (apply w x) src p en it := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  have prior := ok.1.2
  simp only [replays, Bool.and_eq_true, beq_iff_eq] at prior
  refine ⟨ok.1.1.1.2, ?_, prior.2, ?_⟩
  · intro r hr
    exact beq_iff_eq.mp (List.all_eq_true.mp prior.1 r hr)
  · intro r hr
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 r hr)).imp_right beq_iff_eq.mp

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow
