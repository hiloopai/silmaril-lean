module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock132.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock132

/-- Native row 132 holds in every shared replay model with no local
assumptions or asserted support. -/
theorem sound {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar) : Replay.Holds r.terms m 8043 :=
  validate_row h site.clause (fun _ bad => nomatch bad) (fun _ bad => nomatch bad)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.CoClock132
