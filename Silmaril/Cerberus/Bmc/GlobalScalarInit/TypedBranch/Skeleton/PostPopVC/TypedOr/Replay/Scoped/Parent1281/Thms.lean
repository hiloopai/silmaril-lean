module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Parent1281

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281

/-- Under one typed PNVI interpretation, the two exact installed input
bindings suffice for this closed non-null conclusion. This is neither a
refutation nor a transfer from arbitrary native installed-query models. -/
theorem typed_sound {dag asserted table : ByteArray} {r : Scoped.Result}
    (h : Scoped.validate dag asserted table = some r) (q : Linked r) (m : Replay.Model)
    (b : pnviDenote m q.pointer = pnviDenote m q.allocated)
    (a : pnviDenote m q.aliased = pnviDenote m q.pointer) :
    pnviDenote m q.aliased ≠ .null :=
  Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Parent1281.typed_sound h q m b a

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Parent1281
