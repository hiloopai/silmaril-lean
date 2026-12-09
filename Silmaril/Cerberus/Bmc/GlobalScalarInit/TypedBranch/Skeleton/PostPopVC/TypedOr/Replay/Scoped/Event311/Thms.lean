module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event52.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311

/-- Native 311 closes its own local tester and retains the exact support of
314. This exclusion does not require finite Event coverage. -/
theorem sound {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar)
    (inputs : InputsOn r.packet m support) : Replay.Holds r.terms m 7605 :=
  validate_row h site.result (fun _ bad => nomatch bad) inputs

/-- Supply the 311 premise of the 52 bridge from the same accepted wire.
The finite premise, checked support of 311, and open 54/346 remain premises. -/
theorem clause_of_remaining {dag asserted wire sidecar : ByteArray} {r : Result} {m : Model}
    (h : validate dag asserted wire = some r) (site : Linked r wire sidecar)
    (inputs : InputsOn r.packet m support) (range : Event52.InRange m)
    (at54 : Event52.locals.Holds r.terms m → Replay.Holds r.terms m 7602)
    (at346 : Event52.locals.Holds r.terms m → Replay.Holds r.terms m 7608) :
    Replay.Holds r.terms m 7614 :=
  Event52.clause_of_frontier site.coverage range ⟨at54,fun _ => sound h site inputs,at346⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Replay.Scoped.Event311
