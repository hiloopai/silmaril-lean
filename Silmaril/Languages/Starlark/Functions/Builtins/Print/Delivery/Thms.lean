module

public import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.PrintDelivery

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery

open Lists

/-- The independent delivery rules give the exact value or fault and state. -/
theorem delivers_iff (actual : Actual) (state : State) (out : Result) :
    Delivers actual state out ↔ deliver actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.PrintDelivery.delivers_iff actual state out

/-- The unique change made by successful delivery is one trace append. -/
theorem deliver_append {actual : Actual} {state : State} {bytes : Array UInt8} {trace : Array (Array UInt8)}
    (ready : Prepares state.heap actual (.ok bytes)) (sink : state.printTrace = some trace)
    (room : trace.size < eventLimit) :
    deliver actual state = .ok (.scalar .none) { state with printTrace := some (trace.push bytes) } :=
  (delivers_iff ..).mp (.append ready sink room)

/-- Every fault retains all reached effects and the current lexical frame. -/
theorem deliver_error_state {actual : Actual} {state final : State} {fault : Fault}
    (ran : deliver actual state = .error fault final) : final = state := by
  have direct := (delivers_iff ..).mpr ran
  cases direct <;> rfl

/-- After equal expansion in related states, delivery agrees including the
trace and all nonscratch state. No source resolver rule is introduced here. -/
theorem deliver_staged (actual : Actual) {start : Nat} {source staged : State}
    (same : Lowering.StateMatch start source staged) :
    Related start (deliver actual source) (deliver actual staged) :=
  Proofs.Languages.Starlark.Functions.Builtins.PrintDelivery.deliver_staged actual same

end Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery
