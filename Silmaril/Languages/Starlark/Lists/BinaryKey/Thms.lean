module

public import Silmaril.Languages.Starlark.Lists.Comparison.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.BinaryKey

public section

namespace Silmaril.Languages.Starlark.Lists.BinaryKey

theorem encode (state : State) (payload : Array UInt8) : state.keyOf (.bytes payload) = .ok [.binary payload] := rfl

/-- The code equality observes original bytes, not a text encoding or hash word. -/
theorem code_eq_iff (left right : Array UInt8) :
    ([.binary left] : Key) = [.binary right] ↔ left.toList = right.toList := by
  simp [Array.toList_inj]

theorem code_ne_text (payload : Array UInt8) (text : String) :
    ([.binary payload] : Key) ≠ [.string text] := by simp

theorem code_ne_rawText (payload : Array UInt8) (text : RawString) :
    ([.binary payload] : Key) ≠ [.rawString text] := by simp

/-- A tuple display containing bytes still has no cached key. -/
theorem tuple_no_key (state : State) (fields : List Value) (bytes : Array UInt8)
    (member : .bytes bytes ∈ fields) : allocateTuple fields state =
      .ok (.tuple state.heap.size) {state with heap := state.heap.push ⟨.tuple fields none, false⟩} :=
  Proofs.Languages.Starlark.Lists.BinaryKey.tuple_no_key state fields bytes member

/-- Display insertion uses the same code as lookup, but rejects duplicates. -/
theorem display (state : State) (entries : List Entry) (payload : Array UInt8) (value : Value) :
    addDisplayEntry entries (.bytes payload) value state =
      if (findEntry [.binary payload] entries).isSome then .error (.duplicateKey (.bytes payload)) state
      else .ok (entries ++ [⟨.bytes payload, [.binary payload], value⟩]) state := rfl

/-- Membership and `.get` use this hit-or-miss observation. -/
theorem lookup_of_cell (state : State) (address : Address) (entries : List Entry)
    (frozen : Bool) (payload : Array UInt8) (cell : state.heap[address]? = some ⟨.dict entries, frozen⟩) :
    Comparison.lookupDictionary state.heap address (.bytes payload) = .ok (findEntry [.binary payload] entries) :=
  Proofs.Languages.Starlark.Lists.BinaryKey.lookup_of_cell state address entries frozen payload cell

/-- Subscripts retain the reached state on both a hit and a typed miss. -/
theorem read_of_cell (state : State) (address : Address) (entries : List Entry)
    (frozen : Bool) (payload : Array UInt8) (cell : state.heap[address]? = some ⟨.dict entries, frozen⟩) :
    readDict address (.bytes payload) state = match findEntry [.binary payload] entries with
      | some row => .ok row.value state
      | none => .error (.missingKey (.bytes payload)) state :=
  Proofs.Languages.Starlark.Lists.BinaryKey.read_of_cell state address entries frozen payload cell

/-- A write retains the existing guard order and changes only its dictionary.
`putEntry_keys` describes the replacement and insertion order. -/
theorem write_of_cell (state : State) (address : Address) (entries : List Entry)
    (frozen : Bool) (payload : Array UInt8) (value : Value)
    (cell : state.heap[address]? = some ⟨.dict entries, frozen⟩) :
    writeDict address (.bytes payload) value state =
      if frozen then .error (.frozen address) state
      else if state.iterators.contains address then .error (.activeIteration address) state
      else
        let rows := putEntry ⟨.bytes payload, [.binary payload], value⟩ entries
        .ok () { state with heap := state.heap.setIfInBounds address ⟨.dict rows, false⟩ } :=
  Proofs.Languages.Starlark.Lists.BinaryKey.write_of_cell state address entries frozen payload value cell

end Silmaril.Languages.Starlark.Lists.BinaryKey
