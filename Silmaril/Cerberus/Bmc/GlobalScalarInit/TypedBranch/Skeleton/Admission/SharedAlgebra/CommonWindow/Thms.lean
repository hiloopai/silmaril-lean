module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CommonWindow

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow

open OrdinaryVerdicts.Reverse

/-- The reconciled algebra satisfies the attached Common roots and every
previously selected root, and still evaluates the original return to 23.
This is truth preservation at the roots, not agreement at all applications. -/
theorem joint (w : ReturnJoin.Valuation) (x : Extension) (shape : Branch.Shape)
    (m : MemoryAssertions.Capture) (src : Inputs) (p : Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (ok : check w x shape m src p en it = true) : Holds (apply w x) src p en it :=
  replay w x shape m src p en it ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonWindow
