module

public import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists Lists.Iteration

theorem acquiresZip_iff (position : Nat) (values : List Lists.Value) (state : State)
    (out : Outcome (List SequentialCursor)) :
    (∃ guards, AcquiresZip position values state out guards) ↔ zipAcquire position values state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.acquires_iff position values state out

/-- Setup logs owned guards in argument order on success and on later failure. -/
theorem acquiresZip_state {position : Nat} {values : List Lists.Value} {state : State}
    {out : Outcome (List SequentialCursor)} {guards : List Address} (ran : AcquiresZip position values state out guards) :
    finishState out = { state with iterators := guards.reverse ++ state.iterators } :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.acquires_state ran

/-- The acquisition phase changes only the iterator stack. -/
theorem acquiresZip_readonly {position : Nat} {values : List Lists.Value} {state : State}
    {out : Outcome (List SequentialCursor)} {guards : List Address} (ran : AcquiresZip position values state out guards) :
    { finishState out with iterators := state.iterators } = state :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.acquires_readonly ran

theorem zipsRows_iff (cursors : List Cursor) (state : State) (out : Outcome Lists.Value) :
    ZipsRows cursors state out ↔ zipRows cursors state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.rows_iff cursors state out

theorem zipColumns_iff (columns : List SequentialCursor) (result : Option (List Cursor)) :
    ZipColumns columns result ↔ zipCountedColumns columns = result :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.columns_iff columns result

/-- All-counted input reaches exactly the pre-existing row action. -/
theorem zipSequentialRows_counted (cursors : List Cursor) : zipSequentialRows (cursors.map .counted) = zipRows cursors :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.counted_schedule cursors

theorem zipsSequentialRows_iff (columns : List SequentialCursor) (state : State) (out : Outcome Lists.Value) :
    ZipsSequentialRows columns state out ↔ zipSequentialRows columns state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.sequential_iff columns state out

/-- Phase order, row materialization and cleanup agree on exact outcomes. -/
theorem zips_iff (state : State) (values : List Lists.Value) (out : Outcome Lists.Value) :
    Zips state values out ↔ zipAt values state = out :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.zip_iff state values out

/-- An error, including a row cutoff, returns the state reached by argument evaluation. -/
theorem zips_error_preserves {state final : State} {values : List Lists.Value} {error : Error}
    (ran : Zips state values (.error error final)) : final = state :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.errors_preserve ran

/-- Retirement preserves all outer guards, including aliases and duplicate guards. -/
theorem zip_iterators (state : State) (values : List Lists.Value) :
    (finishState (zipAt values state)).iterators = state.iterators :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.restores state values

/-- A fresh list follows the consecutive tuple cells. The tuple fields are
exactly the cursor yields, including the identities of referenced objects. -/
theorem zipsRows_layout {cursors : List Cursor} {state final : State} {value : Lists.Value}
    (ran : ZipsRows cursors state (.ok value final)) :
    let rows := synchronizedRows (commonRemaining cursors) cursors
    let address := state.heap.size + commonRemaining cursors
    value = .list address ∧
      final.heap.size = address + 1 ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
      tupleRowFields final.heap state.heap.size rows :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.rows_layout ran

/-- Only complete rows from the mixed scan occupy fresh cells. The fields
retain their order and original references, and the old heap is unchanged. -/
theorem zipsSequentialRows_layout {columns : List SequentialCursor} {state final : State} {value : Lists.Value}
    (mixed : ZipColumns columns none) (ran : ZipsSequentialRows columns state (.ok value final)) :
    ∃ rows stop, ScansSequentialRows zipLimit columns rows stop ∧
      let address := state.heap.size + rows.length
      value = .list address ∧ final.heap.size = address + 1 ∧
        (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
        final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
        tupleRowFields final.heap state.heap.size rows :=
  Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip.sequential_layout mixed ran

end Silmaril.Languages.Starlark.Functions.Builtins
