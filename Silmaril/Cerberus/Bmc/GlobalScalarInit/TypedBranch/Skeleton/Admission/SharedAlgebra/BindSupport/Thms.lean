module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.BindSupport

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Skeleton.Emission}

/-- Add the checked BindLet support without changing `a` or any of the
prior receipt-local root references. -/
theorem joint (k : Skeleton.Certificate tc o first u es) (m : MemoryAssertions.Capture)
    (a : Algebra) (src : Inputs) (p : CommonWindow.Prior) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (previous : CommonWindow.Holds a src p en it)
    (ok : check k m a src p en it = true) : Holds a src p en it :=
  replay k m a src p en it previous ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindSupport
