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

/-- Cursor iteration and materialization agree exactly with the denotation. -/
theorem enumeratesCursor_iff (index : Int64) (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    EnumeratesCursor index cursor state out ↔ enumerateCursor index cursor state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.cursor_iff index cursor state out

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

/-- Validation errors, acquisition failures and both acquired exits keep the
exact original guard stack, including duplicate outer guards. -/
theorem enumerate_iterators (state : State) (source : Lists.Value) (start : Option Lists.Value) :
    (finishState (enumerateAt source start state)).iterators = state.iterators :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows.enumerate_iterators state source start

end Silmaril.Languages.Starlark.Functions.Builtins
