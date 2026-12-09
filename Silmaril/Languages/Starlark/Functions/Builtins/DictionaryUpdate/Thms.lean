module

public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.DictionaryUpdate

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists

/-- A single update write agrees with the canonical guarded edit. -/
theorem updateWrites_iff_writeDict (state : State) (address : Address) (key value : Lists.Value)
    (out : Outcome Unit) : UpdateWrites state address key value out ↔ writeDict address key value state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.updateWrites_iff_writeDict state address key value out

/-- Checked update agrees on the ordered write prefix, first reached failure
and the full reached store after iterator restoration. -/
theorem dictUpdates_iff_updateCall (address : Address) (state : State) (actual : Actual)
    (out : Outcome Lists.Value) : DictUpdates address state actual out ↔ updateCall address actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.dictUpdates_iff_updateCall address state actual out

/-- The update engine keeps a mutable dictionary receiver present, even
when a later write or cursor read fails. -/
theorem dictUpdates_keeps_receiver {address : Address} {state : State} {actual : Actual} {out : Outcome Lists.Value}
    (run : DictUpdates address state actual out) (receiver : ∃ rows, state.heap[address]? = some ⟨.dict rows, false⟩) :
    ∃ rows, (Iteration.finishState out).heap[address]? = some ⟨.dict rows, false⟩ :=
  Proofs.Languages.Starlark.Functions.Builtins.dictUpdates_keeps_receiver run receiver

end Silmaril.Languages.Starlark.Functions.Builtins
