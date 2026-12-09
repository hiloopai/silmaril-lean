module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event346.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event346

/-- Native 346 excludes the `#E_5` tester. Discharging its local tester
hypothesis preserves all asserted support. -/
theorem sound {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar)
    (inputs : InputsOn r.packet m support) : Replay.Holds r.terms m 7608 :=
  validate_row h site.result (fun _ bad => nomatch bad) inputs

/-- Use both closed exclusions on the same wire, leaving the finite
application premise and the open exclusion at 54 explicit. This does not
accept native 52 or 53. -/
theorem clause_of_remaining {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar)
    (inputs311 : InputsOn r.packet m Event311.support) (inputs346 : InputsOn r.packet m support)
    (range : Event52.InRange m)
    (at54 : Event52.locals.Holds r.terms m → Replay.Holds r.terms m 7602) :
    Replay.Holds r.terms m 7614 :=
  Event311.clause_of_remaining h site.self inputs311 range at54 (fun _ => sound h site inputs346)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event346
