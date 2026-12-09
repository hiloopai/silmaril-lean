module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi83.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi83

/-- The checked Boolean leaves in the location test, not the test itself. -/
theorem leaves {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) :
    Replay.Holds r.terms m 8070 ∧ Replay.Holds r.terms m 8075 ∧
    Replay.Holds r.terms m 8076 ∧ Replay.Holds r.terms m 8077 :=
  ⟨validate_row h site.def83 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.rewrite88 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.def90 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.def92 (fun _ e => nomatch e) (fun _ e => nomatch e)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi83
