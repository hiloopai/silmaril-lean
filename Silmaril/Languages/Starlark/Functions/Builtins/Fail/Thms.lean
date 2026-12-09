module

public import Silmaril.Languages.Starlark.Functions.Builtins.Fail.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Fail

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

theorem failSeparates_iff (seen : Option (Array UInt8)) (keywords : List (String × Lists.Value))
    (out : Except Error (Array UInt8)) : FailSeparates seen keywords out ↔ failSeparator seen keywords = out :=
  Proofs.Languages.Starlark.Functions.Builtins.failSeparates_iff seen keywords out

theorem failWrites_iff (heap : Heap) (sep : Array UInt8) (written : Array UInt8) (first : Bool) (values : List Lists.Value)
    (out : Except Error (Array UInt8)) : FailWrites heap sep written first values out ↔
    failWrite heap sep written first values = out :=
  Proofs.Languages.Starlark.Functions.Builtins.failWrites_iff heap sep written first values out

theorem failCalls_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    FailCalls actual state out ↔ failCall actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.failCalls_iff actual state out

/-- Even an explicit failure leaves the reached heap, frames and the entire
iterator list untouched. It has no successful return or write to a sink. -/
theorem failCall_preserves (actual : Actual) (state : State) :
    ∃ error, failCall actual state = .error error state := by
  unfold failCall
  cases (failSeparator none actual.keywords >>= fun sep => failWrite state.heap sep failPrefix true actual.positional) <;>
    exact ⟨_, rfl⟩

end Silmaril.Languages.Starlark.Functions.Builtins
