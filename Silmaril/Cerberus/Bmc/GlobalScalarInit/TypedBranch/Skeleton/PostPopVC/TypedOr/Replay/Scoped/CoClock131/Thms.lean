module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock131.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock131

theorem triangle137 {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) : Replay.Holds r.terms m 8047 :=
  validate_row h site.triangle (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

theorem rewrite135 {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) : Replay.Holds r.terms m 8045 :=
  validate_row h site.greater (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

/-- Row 131 derives ref 8015 in the shared replay model, conditional only
on its two computed asserted inputs. It does not show native transfer. -/
theorem sound {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar)
    (inputs : InputsOn r.packet m support) : Replay.Holds r.terms m 8015 :=
  validate_row h site.clause (fun _ bad => nomatch bad) inputs

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock131
