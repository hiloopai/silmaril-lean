module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi130.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi130

/-- Exact constructor-selector identity and its native symmetry, without assumptions. -/
theorem leaves {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) :
    Replay.Holds r.terms m 8115 ∧ Replay.Holds r.terms m 8116 :=
  ⟨validate_row h site.row130 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.row129 (fun _ e => nomatch e) (fun _ e => nomatch e)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi130
