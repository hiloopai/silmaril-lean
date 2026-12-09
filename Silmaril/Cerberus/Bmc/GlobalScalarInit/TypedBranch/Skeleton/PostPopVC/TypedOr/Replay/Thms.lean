module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay

/-- Under one interpretation of the installed inputs and the effective tracker,
every accepted row concludes a true term. This is not a theorem about any
unsubmitted node, the native proof root, or UNSAT. -/
theorem validate_sound {dag asserted table : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted table = some r) (inputs : InputsHold r.packet m) :
    TableHolds r.terms m r.entries :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Replay.validate_sound h inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay
