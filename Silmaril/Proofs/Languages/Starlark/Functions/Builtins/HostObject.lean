module

public import Silmaril.Languages.Starlark.Functions.Builtins.HostObject.Defs

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.HostObject

open Silmaril.Languages.Starlark.Lists

theorem appended (state : State) (kind : HostObjectKind) :
    let next := state.heap.push ⟨.hostObject kind [], false⟩
    next[state.heap.size]? = some ⟨.hostObject kind [], false⟩ ∧
    ∀ address : Address, address < state.heap.size → next[address]? = state.heap[address]? := by
  constructor
  · simp
  · intro address old
    simp [Array.getElem?_push, old, Nat.ne_of_lt old]

theorem emptyField (state : State) (kind : HostObjectKind) (name : String) :
    let next : Heap := state.heap.push ⟨.hostObject kind [], false⟩
    next.objectAttr state.heap.size name = .error (.missingEmptyHostField kind name) := by
  simp [Heap.objectAttr, Heap.objectData, bind, Except.bind]
  rfl

theorem readField (heap : Heap) (address : Address) (kind : HostObjectKind)
    (fields : List (String × Value)) (frozen : Bool) (name : String) (field : String × Value)
    (live : heap[address]? = some ⟨.hostObject kind fields, frozen⟩)
    (found : fields.find? (fun entry => entry.1 == name) = some field) :
    heap.objectAttr address name = .ok field.2 := by
  simp [Heap.objectAttr, Heap.objectData, live, found, bind, Except.bind, pure, Except.pure]

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.HostObject
