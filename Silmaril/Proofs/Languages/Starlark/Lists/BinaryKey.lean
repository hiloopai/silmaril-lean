module

public import Silmaril.Languages.Starlark.Lists.Comparison.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Lists.BinaryKey

open Silmaril.Languages.Starlark.Lists

private theorem no_field_cache (state : State) (fields : List Value) (bytes : Array UInt8)
    (member : .bytes bytes ∈ fields) : fields.mapM state.tupleFieldKey = none := by
  induction fields with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same | later
    · subst head
      simp [State.tupleFieldKey]
    · rw [List.mapM_cons, ih later]
      cases state.tupleFieldKey head <;> rfl

theorem tuple_no_key (state : State) (fields : List Value) (bytes : Array UInt8)
    (member : .bytes bytes ∈ fields) : allocateTuple fields state =
      .ok (.tuple state.heap.size) {state with heap := state.heap.push ⟨.tuple fields none, false⟩} := by
  simp [allocateTuple, no_field_cache state fields bytes member]

theorem lookup_of_cell (state : State) (address : Address) (entries : List Entry)
    (frozen : Bool) (payload : Array UInt8) (cell : state.heap[address]? = some ⟨.dict entries, frozen⟩) :
    Comparison.lookupDictionary state.heap address (.bytes payload) = .ok (findEntry [.binary payload] entries) := by
  simp [Comparison.lookupDictionary, Comparison.dictionaryEntries, cell, State.keyOf,
    bind, Except.bind, pure, Except.pure]

theorem read_of_cell (state : State) (address : Address) (entries : List Entry)
    (frozen : Bool) (payload : Array UInt8) (cell : state.heap[address]? = some ⟨.dict entries, frozen⟩) :
    readDict address (.bytes payload) state = match findEntry [.binary payload] entries with
      | some row => .ok row.value state
      | none => .error (.missingKey (.bytes payload)) state := by
  simp [readDict, dictEntries, projectCell, getCell, cell, State.keyOf, bind, EStateM.bind,
    pure, EStateM.pure] <;> rfl

theorem write_of_cell (state : State) (address : Address) (entries : List Entry)
    (frozen : Bool) (payload : Array UInt8) (value : Value)
    (cell : state.heap[address]? = some ⟨.dict entries, frozen⟩) :
    writeDict address (.bytes payload) value state =
      if frozen then .error (.frozen address) state
      else if state.iterators.contains address then .error (.activeIteration address) state
      else
        let rows := putEntry ⟨.bytes payload, [.binary payload], value⟩ entries
        .ok () { state with heap := state.heap.setIfInBounds address ⟨.dict rows, false⟩ } := by
  cases frozen <;> simp [writeDict, editCell, getCell, cell, State.keyOf, bind, EStateM.bind,
    Except.bind, pure, Except.pure, Contents.sameMutableKind]

end Silmaril.Proofs.Languages.Starlark.Lists.BinaryKey
