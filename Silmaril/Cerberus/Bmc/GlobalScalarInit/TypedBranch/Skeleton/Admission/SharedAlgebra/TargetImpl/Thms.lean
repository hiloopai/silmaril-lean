module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.TargetImpl

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

/-- Check the full target implementation batch, count agreement at the two
overlapping prefix roots only once, and preserve all previous values. -/
theorem joint {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (old : DependencyGrid.Holds a k d src p en it) (inventory : indexed src p it = true)
    (replay : replays (restrict a) src p en = true) (ok : check (apply a) p en it = true) :
    Holds (apply a) k d src p en it := certify old inventory replay ok

theorem preserve_fallback {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    (fallback : Algebra) (old : Holds a k d src p en it) : Holds (merge a fallback) k d src p en it := extend fallback old

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.TargetImpl
