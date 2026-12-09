module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PnviSeven

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat}
  {u : Skeleton.Upstream} {es : List Emission}

/-- The seven installed PNVI roots and the unchanged prior root inventory
hold in a single interpretation. No post-pop replay is involved. -/
theorem joint {a : Algebra} {k : Skeleton.Certificate tc o first u es} {d : Dependencies.Capture}
    {src : Inputs} {p : CommonWindow.Prior} {en : Enumerator.Capture} {it : Enumerator.Iteration}
    {base : Int} {m : Enumerator.Pnvi} (old : BindTail.Holds a k d src p en it)
    (inventory : indexed src p en it = true) (prior : replays (apply a base m) src p en = true)
    (ok : check a k.bindings p en it base m = true) : Holds a k d src p en it base m :=
  certify old inventory prior ok

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra.PnviSeven
