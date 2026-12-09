module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr

open Silmaril.Logic.Smt

/-- Accepted packets preserve the value of the conjunction of the ordered
assertions and the effective tracker, under every shared interpretation of
complete typed subterms. This does not authenticate the native capture or
bind either packet to a proof-emitting check. -/
theorem validate_sound {d e : ByteArray} (h : validate d e = true) (v : SE → Bool) :
    ∃ a b, decode false d = some a ∧ decode true e = some b ∧
      a.datatypes = b.datatypes ∧ a.tracker = b.tracker ∧ a.eval v = b.eval v :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.validate_sound h v

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr
