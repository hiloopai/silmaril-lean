module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.CommonRest

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

/-- Check the remaining Common roots and keep the prior certified values. -/
theorem joint {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (old : TargetImpl.Holds a k d src p en it) (inventory : indexed src p it = true)
    (ok : check (apply a u k.bindings) u k.bindings en it = true) :
    Holds (apply a u k.bindings) k d src p en it := certify old inventory ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.CommonRest
