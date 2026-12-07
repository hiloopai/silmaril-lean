module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi121.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi121

/-- Both triangle leaves are independent of the unresolved equality parents of 118 and 120. -/
theorem leaves {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) :
    Replay.Holds r.terms m 8109 ∧ Replay.Holds r.terms m 8112 :=
  ⟨validate_row h site.row119 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.row121 (fun _ e => nomatch e) (fun _ e => nomatch e)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi121
