module

public import Silmaril.Languages.Starlark.Functions.Builtins.Ordinal.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Ordinal

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem ordinalCounts_iff (cursor : RuneCursor) (result : Nat) :
    Ordinal.Counts cursor result ↔ Ordinal.countFrom cursor 0 = result :=
  Proofs.Languages.Starlark.Functions.Builtins.ordinalCounts_iff cursor result

theorem readsTextOrdinal_iff (cursor : RuneCursor) (result : Except Error Nat) :
    Ordinal.ReadsText cursor result ↔ Ordinal.text cursor = result :=
  Proofs.Languages.Starlark.Functions.Builtins.readsTextOrdinal_iff cursor result

theorem readsBinaryOrdinal_iff (payload : Array UInt8) (result : Except Error Nat) :
    Ordinal.ReadsBinary payload result ↔ Ordinal.binary payload = result :=
  Proofs.Languages.Starlark.Functions.Builtins.readsBinaryOrdinal_iff payload result

theorem ordinals_iff (state : State) (value : Lists.Value) (out : Outcome Lists.Value) :
    Ordinals state value out ↔ ordAt value state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.ordinals_iff state value out

/-- Success or failure returns all state reached by the operands unchanged. -/
theorem ordAt_state (value : Lists.Value) (state : State) :
    (match ordAt value state with | .ok _ final | .error _ final => final) = state :=
  Proofs.Languages.Starlark.Functions.Builtins.ordAt_state value state

theorem ordCalls_iff (state : State) (actual : Actual) (out : Outcome Lists.Value) :
    OrdCalls state actual out ↔ invoke .ord actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.ordCalls_iff state actual out

end Silmaril.Languages.Starlark.Functions.Builtins
