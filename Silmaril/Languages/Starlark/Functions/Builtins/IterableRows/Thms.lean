module

public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

/-- The ordered tuple allocation judgment fixes the complete reached state. -/
theorem allocatesTupleRows_iff (state final : State) (rows : List (List Lists.Value)) (refs : List Lists.Value) :
    AllocatesTupleRows state rows refs final ↔ allocateTupleRows rows state = .ok refs final :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.tupleRows_iff state final rows refs

theorem allocatesTupleRows_total (rows : List (List Lists.Value)) (state : State) :
    ∃ refs final, AllocatesTupleRows state rows refs final :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.tupleRows_complete rows state

/-- Cursor iteration and materialization agree exactly with the denotation. -/
theorem enumeratesCursor_iff (index : Int64) (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    EnumeratesCursor index cursor state out ↔ enumerateCursor index cursor state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.cursor_iff index cursor state out

/-- Counted traversal and unknown-length bounded-prefix traversal both
agree with materialization on the entire outcome and reached state. -/
theorem enumeratesSequential_iff (index : Int64) (cursor : SequentialCursor) (state : State)
    (out : Outcome Lists.Value) :
    EnumeratesSequential index cursor state out ↔ enumerateSequential index cursor state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.sequential_iff index cursor state out

/-- Validated codepoint acquisition starts at byte zero without a guard. -/
theorem acquireEnumerate_codepoints (ordinal : Bool) (bytes : Array UInt8) (state : State) :
    acquireEnumerate (.stringCodepoints ordinal bytes) state = .ok (none, .runes ordinal ⟨⟨bytes⟩, 0⟩) state := rfl

/-- Phase order, fault category and the entire reached state agree. -/
theorem enumerates_iff (state : State) (source : Lists.Value) (start : Option Lists.Value) (out : Outcome Lists.Value) :
    Enumerates state source start out ↔ enumerateAt source start state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.enumerate_iff state source start out

/-- The rows append only fresh tuple cells, in the given order, whose fields
preserve the original value references. -/
theorem allocatesTupleRows_layout {state final : State} {rows : List (List Lists.Value)} {refs : List Lists.Value}
    (ran : AllocatesTupleRows state rows refs final) :
    refs = tupleRowRefs state.heap.size rows ∧
      final.heap.size = state.heap.size + rows.length ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      tupleRowFields final.heap state.heap.size rows :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.tupleRows_layout ran

/-- Allocate a fresh mutable list after already allocated consecutive tuple rows. -/
theorem materializedTupleRows_layout {state next : State} {rows : List (List Lists.Value)} {refs : List Lists.Value}
    (ran : AllocatesTupleRows state rows refs next) :
    let address := state.heap.size + rows.length
    let final := finishState (allocate refs next)
    allocate refs next = .ok (.list address) final ∧
      final.heap.size = address + 1 ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
      tupleRowFields final.heap state.heap.size rows :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.materialize_layout ran

/-- One fresh list follows the ordered fresh pairs. Input cells and the
identity of each cursor item are preserved. -/
theorem enumeratesCursor_layout {index : Int64} {cursor : Cursor} {state final : State} {value : Lists.Value}
    (ran : EnumeratesCursor index cursor state (.ok value final)) :
    let rows := indexedRows index cursor.collect
    let address := state.heap.size + cursor.remaining
    value = .list address ∧
      final.heap.size = address + 1 ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
      tupleRowFields final.heap state.heap.size rows :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.cursor_layout ran

/-- Codepoint enumeration materializes exactly the visited values once its
frontier is exhausted, keeping the heap prefix and ordered row fields. -/
theorem enumeratesRunes_layout {index : Int64} {ordinal : Bool} {cursor : RuneCursor}
    {state final : State} {value : Lists.Value}
    (ran : EnumeratesSequential index (.runes ordinal cursor) state (.ok value final)) :
    ∃ values tail, BoundedPrefix enumerateLimit (.runes ordinal cursor) values tail ∧
      SequentialSteps tail none ∧
      let rows := indexedRows index values
      let address := state.heap.size + rows.length
      value = .list address ∧ final.heap.size = address + 1 ∧
        (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
        final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
        tupleRowFields final.heap state.heap.size rows :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.runes_layout ran

/-- Validation errors, acquisition failures and both acquired exits keep the
exact original guard stack, including duplicate outer guards. -/
theorem enumerate_iterators (state : State) (source : Lists.Value) (start : Option Lists.Value) :
    (finishState (enumerateAt source start state)).iterators = state.iterators :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.enumerate_iterators state source start

end Silmaril.Languages.Starlark.Functions.Builtins
