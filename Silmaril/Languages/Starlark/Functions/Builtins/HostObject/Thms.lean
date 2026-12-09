module

public import Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.HostObject

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins.HostObject

open Lists

/-- Allocation installs precisely one empty cell and preserves every prior cell. -/
theorem appended (state : State) (kind : HostObjectKind) :
    let next := state.heap.push ⟨.hostObject kind [], false⟩
    next[state.heap.size]? = some ⟨.hostObject kind [], false⟩ ∧
    ∀ address : Address, address < state.heap.size → next[address]? = state.heap[address]? :=
  Proofs.Languages.Starlark.Functions.Builtins.HostObject.appended state kind

/-- No field can be read successfully from the newly constructed object. -/
theorem emptyField (state : State) (kind : HostObjectKind) (name : String) :
    let next : Heap := state.heap.push ⟨.hostObject kind [], false⟩
    next.objectAttr state.heap.size name = .error (.missingEmptyHostField kind name) :=
  Proofs.Languages.Starlark.Functions.Builtins.HostObject.emptyField state kind name

/-- Read the live field itself, irrespective of the cell's freeze bit. -/
theorem readField (heap : Heap) (address : Address) (kind : HostObjectKind)
    (fields : List (String × Lists.Value)) (frozen : Bool) (name : String) (field : String × Lists.Value)
    (live : heap[address]? = some ⟨.hostObject kind fields, frozen⟩)
    (found : fields.find? (fun entry => entry.1 == name) = some field) :
    heap.objectAttr address name = .ok field.2 :=
  Proofs.Languages.Starlark.Functions.Builtins.HostObject.readField heap address kind fields frozen name field live found

end Silmaril.Languages.Starlark.Functions.Builtins.HostObject
