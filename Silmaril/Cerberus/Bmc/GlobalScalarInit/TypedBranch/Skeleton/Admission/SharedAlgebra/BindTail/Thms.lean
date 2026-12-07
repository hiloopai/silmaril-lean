module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.BindTail

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

/-- Add the typed non-allocator BindLet tail without changing the
interpretation, prior root references, or the original return. -/
theorem joint {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (old : CommonRest.Holds a k d src p en it) (inventory : indexed src p it = true)
    (ok : check a p en it = true) : Holds a k d src p en it := certify old inventory ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.BindTail
