module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi82.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi82

theorem sound87 {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) : Replay.Holds r.terms m 8078 :=
  validate_row h site.rewrite87 (fun _ e => nomatch e) (fun _ e => nomatch e)

/-- Native 82 is the implication clause for the normalized location test.
Only slot 448 is needed in the replay model. -/
theorem sound {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar)
    (inputs : InputsOn r.packet m support) : Replay.Holds r.terms m 8079 :=
  validate_row h site.clause (fun _ e => nomatch e) inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Pnvi82
