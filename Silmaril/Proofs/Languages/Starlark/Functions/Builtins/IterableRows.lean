module

public import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Operational.Defs
public import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows

open Silmaril.Languages.Starlark
open Functions.Builtins Lists Lists.Iteration

private theorem tupleRows_sound {state final : State} {rows : List (List Lists.Value)} {refs : List Lists.Value}
    (ran : AllocatesTupleRows state rows refs final) : allocateTupleRows rows state = .ok refs final := by
  induction ran with
  | empty => rfl
  | step allocated _ ih => simp [allocateTupleRows, bind, EStateM.bind, allocated, ih, pure, EStateM.pure]

private theorem tupleRows_complete (rows : List (List Lists.Value)) (state : State) :
    ∃ refs final, AllocatesTupleRows state rows refs final := by
  induction rows generalizing state with
  | nil => exact ⟨[], state, .empty state⟩
  | cons row rows ih =>
    let next := finishState (allocateTuple row state)
    have alloc : allocateTuple row state = .ok (.tuple state.heap.size) next := rfl
    obtain ⟨refs, final, ran⟩ := ih next
    exact ⟨_, final, .step alloc ran⟩

theorem tupleRows_iff (state final : State) (rows : List (List Lists.Value)) (refs : List Lists.Value) :
    AllocatesTupleRows state rows refs final ↔ allocateTupleRows rows state = .ok refs final := by
  constructor
  · exact tupleRows_sound
  · intro h
    obtain ⟨_, _, ran⟩ := tupleRows_complete rows state
    rw [tupleRows_sound ran] at h
    cases h
    exact ran

theorem cursor_iff (index : Int64) (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    EnumeratesCursor index cursor state out ↔ enumerateCursor index cursor state = out := by
  constructor
  · intro ran
    cases ran with
    | cutoff limit => rw [enumerateCursor, ite_eq_right (Nat.not_le.mpr limit)]; rfl
    | rows limit collected allocated =>
      simp [enumerateCursor, limit, bind, EStateM.bind, (cursorCollects_iff_collect ..).mp collected, tupleRows_sound allocated]
  · rintro rfl
    by_cases limit : cursor.remaining ≤ enumerateLimit
    · obtain ⟨_, _, ran⟩ := tupleRows_complete (indexedRows index cursor.collect) state
      simpa [enumerateCursor, limit, bind, EStateM.bind, tupleRows_sound ran] using
        EnumeratesCursor.rows limit ((cursorCollects_iff_collect cursor _).mpr rfl) ran
    · rw [enumerateCursor, ite_eq_right limit]
      exact EnumeratesCursor.cutoff (Nat.lt_of_not_ge limit)

theorem enumerate_iff (state : State) (source : Lists.Value) (start : Option Lists.Value)
    (out : Outcome Lists.Value) : Enumerates state source start out ↔ enumerateAt source start state = out := by
  constructor
  · intro ran
    cases ran with
    | carrier h => simp [enumerateAt, h]; rfl
    | startError h checked => simp [enumerateAt, h, checked]; rfl
    | acquireError h checked acquired => simp [enumerateAt, h, checked, acquired, bind, EStateM.bind]
    | run h checked acquired scanned => simp [enumerateAt, h, checked, acquired, bind, EStateM.bind, (cursor_iff ..).mp scanned]
  · rintro rfl
    cases carrier : isIterable source with
    | false =>
      simp only [enumerateAt, carrier, Bool.false_eq_true, ite_false]
      exact Enumerates.carrier carrier
    | true =>
      cases checked : enumerateStart start with
      | error =>
        simp only [enumerateAt, carrier, ite_true, checked]
        exact Enumerates.startError carrier checked
      | ok index =>
        cases acquired : acquireIterator source state with
        | error => simpa [enumerateAt, carrier, checked, acquired, bind, EStateM.bind] using
            Enumerates.acquireError carrier checked acquired
        | ok pair next =>
          obtain ⟨guard, cursor⟩ := pair
          simpa [enumerateAt, carrier, checked, acquired, bind, EStateM.bind] using Enumerates.run carrier checked acquired
            ((cursor_iff index cursor (enterIterator next guard) _).mpr rfl)

theorem tupleRows_layout {state final : State} {rows : List (List Lists.Value)} {refs : List Lists.Value}
    (ran : AllocatesTupleRows state rows refs final) :
    refs = tupleRowRefs state.heap.size rows ∧
      final.heap.size = state.heap.size + rows.length ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      tupleRowFields final.heap state.heap.size rows := by
  induction ran with
  | empty => simp [tupleRowRefs, tupleRowFields]
  | @step state next final row rows refs alloc _ ih =>
    simp only [allocateTuple, EStateM.Result.ok.injEq, true_and] at alloc
    subst next
    obtain ⟨rfl, size, keep, fields⟩ := ih
    refine ⟨by simp [tupleRowRefs], by simp at size ⊢; omega, ?_, ?_⟩
    · intro i old
      rw [keep i (by simp; omega), Array.getElem?_push_lt old, Array.getElem?_eq_getElem old]
    · refine ⟨?_, by simpa using fields⟩
      unfold Heap.tupleFields
      rw [keep _ (by simp), Array.getElem?_push_size]

private theorem tupleRowFields_push (heap : Heap) (base : Address) (rows : List (List Lists.Value)) (cell : Cell)
    (inside : base + rows.length ≤ heap.size) (fields : tupleRowFields heap base rows) :
    tupleRowFields (heap.push cell) base rows := by
  induction rows generalizing base with
  | nil => trivial
  | cons row rows ih =>
    obtain ⟨here, there⟩ := fields
    have inside' : base + rows.length + 1 ≤ heap.size := by
      simpa only [List.length_cons, Nat.add_assoc] using inside
    have h : base < heap.size := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) inside'
    refine ⟨?_, ih (base + 1) (by simpa only [Nat.add_right_comm base 1 rows.length] using inside') there⟩
    simpa only [Heap.tupleFields, Array.getElem?_push_lt h, Array.getElem?_eq_getElem h] using here

theorem cursor_layout {index : Int64} {cursor : Cursor} {state final : State} {value : Lists.Value}
    (ran : EnumeratesCursor index cursor state (.ok value final)) :
    let rows := indexedRows index cursor.collect
    let address := state.heap.size + cursor.remaining
    value = .list address ∧
      final.heap.size = address + 1 ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
      tupleRowFields final.heap state.heap.size rows := by
  cases ran with
  | @rows values refs next bound collected allocated =>
    obtain ⟨rfl, size, keep, fields⟩ := tupleRows_layout allocated
    have count : (indexedRows index values).length = cursor.remaining :=
      (indexedRows_length _ _).trans (cursorCollects_length collected)
    have size' : next.heap.size = state.heap.size + cursor.remaining := size.trans (congrArg _ count)
    dsimp only [allocate]
    rw [(cursorCollects_iff_collect ..).mp collected]
    refine ⟨congrArg _ size', by simp [size'], ?_, ?_, ?_⟩
    · intro i old
      have h : i < next.heap.size := by omega
      rw [Array.getElem?_push_lt h, ← Array.getElem?_eq_getElem h, keep i old]
    · rw [← size', Array.getElem?_push_size]
    · exact tupleRowFields_push _ _ _ _ (Nat.le_of_eq size.symm) fields

private theorem acquire_keeps (source : Lists.Value) (state : State) :
    finishState (acquireIterator source state) = state := by
  cases source <;> simp [acquireIterator, iterationSource, map_finishState, listElements,
    tupleElements, dictEntries, projectCell_finishState] <;> rfl

theorem enumerate_iterators (state : State) (source : Lists.Value) (start : Option Lists.Value) :
    (finishState (enumerateAt source start state)).iterators = state.iterators := by
  suffices ∀ out, Enumerates state source start out → (finishState out).iterators = state.iterators from
    this _ ((enumerate_iff state source start _).mpr rfl)
  intro out ran
  cases ran with
  | carrier | startError => rfl
  | acquireError _ _ acquired => simpa only [acquired, finishState] using congrArg State.iterators (acquire_keeps source state)
  | run _ _ acquired scanned =>
    have kept := congrArg State.iterators (acquire_keeps source state)
    simp only [acquired, finishState] at kept
    cases scanned <;> exact kept

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.IterableRows
