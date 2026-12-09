module

public import Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ModuleObject

@[expose] public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject

open Lists

theorem call_iff (actual : Actual) (state : State) (out : Outcome Lists.Value) :
    Calls actual state out ↔ call actual state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.ModuleObject.call_iff actual state out

/-- A reached field returns its stored original value, not a rebound method. -/
theorem field_exact (state : State) (name : Array UInt8) (fields : List (String × Lists.Value))
    (selector : Attribute) (value : Lists.Value)
    (found : fields.find? (fun field => field.1 == selector.name) = some (selector.name, value)) :
    let after := { state with heap := state.heap.push ⟨.moduleObj name fields, false⟩ }
    selector.select [.moduleObj state.heap.size] after = .ok value after :=
  Proofs.Languages.Starlark.Functions.Builtins.ModuleObject.field_exact state name fields selector value found

/-- The fields have ascending decoded names, which preserve UTF-8 byte order. -/
theorem ordered (actual : Actual) : (members actual).Pairwise (fun a b => a.1 ≤ b.1) :=
  Proofs.Languages.Starlark.Functions.Builtins.ModuleObject.ordered actual

end Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject
