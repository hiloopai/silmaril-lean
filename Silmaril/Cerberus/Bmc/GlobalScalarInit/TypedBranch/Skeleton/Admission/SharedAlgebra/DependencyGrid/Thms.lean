module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DependencyGrid

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

/-- Add the complete dependency definitions using the rooted graph and the
actual installed typed roots, preserving the prior interpretation. -/
theorem joint {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (source : Dependencies.Checks k d) (old : BinaryPowers.Holds a src p en it)
    (inventory : indexed src p it = true)
    (ok : check (apply a k.bindings k.shape) k.bindings k.shape d en it = true) :
    Holds (apply a k.bindings k.shape) k d src p en it := certify source old inventory ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.DependencyGrid
