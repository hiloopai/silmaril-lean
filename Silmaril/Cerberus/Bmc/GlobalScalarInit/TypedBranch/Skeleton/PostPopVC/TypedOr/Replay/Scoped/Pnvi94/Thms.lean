module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94

/-- These exact arithmetic and datatype conclusions require neither
asserted inputs nor hypotheses. This does not establish 95 or 97. -/
theorem leaves {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) :
    Replay.Holds r.terms m 8089 ∧ Replay.Holds r.terms m 8092 ∧ Replay.Holds r.terms m 8094 ∧
    Replay.Holds r.terms m 8096 ∧ Replay.Holds r.terms m 8097 :=
  ⟨validate_row h site.row94 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.row96 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.row105 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.row107 (fun _ e => nomatch e) (fun _ e => nomatch e),
   validate_row h site.row106 (fun _ e => nomatch e) (fun _ e => nomatch e)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi94
