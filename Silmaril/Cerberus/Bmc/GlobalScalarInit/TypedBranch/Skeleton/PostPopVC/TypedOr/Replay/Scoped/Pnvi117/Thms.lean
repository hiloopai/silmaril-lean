module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi117.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi117

/-- Both native theory leaves are closed in the shared replay model.
This gives no evidence for the unsupported substitution 115. -/
theorem leaves {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) :
    Replay.Holds r.terms m 8100 ∧ Replay.Holds r.terms m 8108 :=
  ⟨validate_row h site.row109 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.row117 (fun _ e => nomatch e) (fun _ e => nomatch e)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi117
