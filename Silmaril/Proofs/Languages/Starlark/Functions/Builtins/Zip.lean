module

public import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Synchronized.Sequential.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem acquires_sound {position : Nat} {values : List Value} {state : State}
    {out : Outcome (List SequentialCursor)} {guards : List Address}
    (ran : AcquiresZip position values state out guards) : zipAcquire position values state = out := by
  induction ran with
  | empty => rfl
  | carrier admitted => simp [zipAcquire, admitted]; rfl
  | readError admitted read => simp [zipAcquire, admitted, read, bind, EStateM.bind]
  | tailError admitted read _ ih | column admitted read _ ih =>
    simp [zipAcquire, admitted, read, bind, EStateM.bind, ih, pure, EStateM.pure]

private theorem acquires_complete (position : Nat) (values : List Value) (state : State) :
    ∃ guards, AcquiresZip position values state (zipAcquire position values state) guards := by
  induction values generalizing position state with
  | nil => exact ⟨[], .empty _ _⟩
  | cons value rest ih =>
    cases admitted : zipIterable value with
    | false =>
      simp only [zipAcquire, admitted, Bool.false_eq_true, ite_false]
      exact ⟨[], .carrier admitted⟩
    | true =>
      cases read : acquireZipColumn value state with
      | error =>
        refine ⟨[], ?_⟩
        simpa [zipAcquire, admitted, read, bind, EStateM.bind] using
          (AcquiresZip.readError (position := position) (rest := rest) admitted read)
      | ok pair next =>
        obtain ⟨guard, cursor⟩ := pair
        obtain ⟨guards, tail⟩ := ih (position + 1) (enterIterator next guard)
        refine ⟨guard.toList ++ guards, ?_⟩
        cases zipped : zipAcquire (position + 1) rest (enterIterator next guard) with
        | error =>
          rw [zipped] at tail
          simpa [zipAcquire, admitted, read, bind, EStateM.bind, zipped] using AcquiresZip.tailError admitted read tail
        | ok =>
          rw [zipped] at tail
          simpa [zipAcquire, admitted, read, bind, EStateM.bind, zipped, pure, EStateM.pure] using
            AcquiresZip.column admitted read tail

theorem acquires_iff (position : Nat) (values : List Value) (state : State) (out : Outcome (List SequentialCursor)) :
    (∃ guards, AcquiresZip position values state out guards) ↔ zipAcquire position values state = out :=
  ⟨fun ⟨_, ran⟩ => acquires_sound ran, fun h => h ▸ acquires_complete position values state⟩

theorem rows_iff (cursors : List Cursor) (state : State) (out : Outcome Value) :
    ZipsRows cursors state out ↔ zipRows cursors state = out := by
  constructor
  · intro ran
    cases ran with
    | cutoff limit => rw [zipRows, ite_eq_right (Nat.not_le.mpr limit)]; rfl
    | rows bound collected allocated =>
      simp [zipRows, bound, (collectsRows_iff ..).mp collected, (allocatesTupleRows_iff ..).mp allocated, bind, EStateM.bind]
  · rintro rfl
    by_cases bound : commonRemaining cursors ≤ zipLimit
    · obtain ⟨_, _, ran⟩ := allocatesTupleRows_total (synchronizedRows (commonRemaining cursors) cursors) state
      simpa [zipRows, bound, (allocatesTupleRows_iff ..).mp ran, bind, EStateM.bind] using
        ZipsRows.rows bound ((collectsRows_iff ..).mpr rfl) ran
    · rw [zipRows, ite_eq_right bound]
      exact .cutoff (Nat.lt_of_not_ge bound)

private theorem columns_sound {columns result} (ran : ZipColumns columns result) :
    zipCountedColumns columns = result := by
  induction ran with
  | empty | unknown => rfl
  | counted _ _ ih => simp [zipCountedColumns, ih]

private theorem columns_total (columns : List SequentialCursor) : ZipColumns columns (zipCountedColumns columns) := by
  induction columns with
  | nil => exact .empty
  | cons cursor rest ih =>
    cases cursor with
    | counted cursor => exact .counted cursor ih
    | runes ordinal cursor => exact .unknown ordinal cursor rest

theorem columns_iff (columns : List SequentialCursor) (result : Option (List Cursor)) :
    ZipColumns columns result ↔ zipCountedColumns columns = result :=
  ⟨columns_sound, fun eq => eq ▸ columns_total columns⟩

theorem counted_schedule (cursors : List Cursor) : zipSequentialRows (cursors.map .counted) = zipRows cursors := by
  have schedule : zipCountedColumns (cursors.map .counted) = some cursors := by
    induction cursors with
    | nil => rfl
    | cons cursor rest ih => simp [zipCountedColumns, ih]
  simp [zipSequentialRows, schedule]

theorem sequential_iff (columns : List SequentialCursor) (state : State) (out : Outcome Value) :
    ZipsSequentialRows columns state out ↔ zipSequentialRows columns state = out := by
  constructor
  · intro ran
    cases ran with
    | counted schedule rows => simp [zipSequentialRows, columns_sound schedule, (rows_iff ..).mp rows]
    | cutoff schedule stepped =>
      simp only [zipSequentialRows, columns_sound schedule, (scansSequentialRows_iff ..).mp stepped]
      rfl
    | rows schedule stepped done allocated =>
      have alloc := (allocatesTupleRows_iff ..).mp allocated
      cases ‹SequentialRowsStop› <;>
        simp_all [zipSequentialRows, columns_sound schedule, (scansSequentialRows_iff ..).mp stepped, bind, EStateM.bind]
  · rintro rfl
    cases schedule : zipCountedColumns columns with
    | some cursors => simpa only [zipSequentialRows, schedule] using
        ZipsSequentialRows.counted ((columns_iff ..).mpr schedule) ((rows_iff cursors state _).mpr rfl)
    | none =>
      have unknown := (columns_iff ..).mpr schedule
      rcases scan : scanSequentialRows zipLimit columns with ⟨rows, stop⟩
      have stepped := (scansSequentialRows_iff ..).mpr scan
      cases stop with
      | limit =>
        simp only [zipSequentialRows, schedule, scan]
        exact .cutoff unknown stepped
      | eof | empty =>
        obtain ⟨_, _, allocated⟩ := allocatesTupleRows_total rows state
        simpa [zipSequentialRows, schedule, scan, (allocatesTupleRows_iff ..).mp allocated, bind, EStateM.bind] using
          ZipsSequentialRows.rows unknown stepped trivial allocated

theorem zip_iff (state : State) (values : List Value) (out : Outcome Value) :
    Zips state values out ↔ zipAt values state = out := by
  constructor
  · intro ran
    cases ran with
    | setupError setup => simp [zipAt, acquires_sound setup, bind, EStateM.bind, restoreIterators]
    | run setup rows => simp [zipAt, acquires_sound setup, bind, EStateM.bind, (sequential_iff ..).mp rows]
  · rintro rfl
    cases setup : zipAcquire 1 values state with
    | error =>
      obtain ⟨_, ran⟩ := (acquires_iff ..).mpr setup
      simpa [zipAt, setup, bind, EStateM.bind, restoreIterators] using Zips.setupError ran
    | ok =>
      obtain ⟨_, ran⟩ := (acquires_iff ..).mpr setup
      simpa [zipAt, setup, bind, EStateM.bind] using Zips.run ran ((sequential_iff ..).mpr rfl)

private theorem acquire_readonly {value : Value} {state : State}
    {out : Outcome (Option Address × SequentialCursor)} (read : acquireZipColumn value state = out) :
    finishState out = state := by
  rw [← read]
  cases value <;> simp only [acquireZipColumn.eq_def, map_finishState, acquireIterator_finishState]
  rfl

/-- Guards are pushed in acquisition order; the reached stack reads in reverse. -/
theorem acquires_state {position : Nat} {values : List Value} {state : State}
    {out : Outcome (List SequentialCursor)} {guards : List Address}
    (ran : AcquiresZip position values state out guards) :
    finishState out = { state with iterators := guards.reverse ++ state.iterators } := by
  induction ran with
  | empty | carrier => rfl
  | readError _ read => exact acquire_readonly read
  | @tailError _ _ _ before next _ guard _ _ guards _ read _ ih
    | @column _ _ _ before next _ guard _ _ guards _ read _ ih =>
    have kept : next = before := acquire_readonly read
    subst next
    cases guard <;> simpa [finishState, enterIterator, pushIterator, List.append_assoc] using ih

theorem acquires_readonly {position : Nat} {values : List Value} {state : State}
    {out : Outcome (List SequentialCursor)} {guards : List Address}
    (ran : AcquiresZip position values state out guards) : { finishState out with iterators := state.iterators } = state := by
  rw [acquires_state ran]

theorem errors_preserve {state final : State} {values : List Value} {error : Error}
    (ran : Zips state values (.error error final)) : final = state := by
  suffices ∀ out, Zips state values out →
      match out with | .ok _ _ => True | .error _ final => final = state from this _ ran
  intro out zipped
  cases zipped with
  | setupError setup => exact acquires_readonly setup
  | run setup rows =>
    have kept := acquires_readonly setup
    cases rows with
    | cutoff => exact kept
    | rows => trivial
    | counted _ rows => cases rows <;> first | exact kept | trivial

theorem restores (state : State) (values : List Value) : (finishState (zipAt values state)).iterators = state.iterators := by
  unfold zipAt
  cases (zipAcquire 1 values >>= zipSequentialRows) state <;> rfl

theorem rows_layout {cursors : List Cursor} {state final : State} {value : Value}
    (ran : ZipsRows cursors state (.ok value final)) :
    let rows := synchronizedRows (commonRemaining cursors) cursors
    let address := state.heap.size + commonRemaining cursors
    value = .list address ∧
      final.heap.size = address + 1 ∧
      (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
      final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
      tupleRowFields final.heap state.heap.size rows := by
  cases ran with
  | rows _ collected allocated =>
    obtain ⟨identity, layout⟩ := materializedTupleRows_layout allocated
    have collected' := (collectsRows_iff ..).mp collected
    refine ⟨?_, ?_⟩
    · simpa only [allocate, ← collected', synchronizedRows_common_length] using (EStateM.Result.ok.inj identity).1
    · simpa only [allocate, finishState, ← collected', synchronizedRows_common_length] using layout

theorem sequential_layout {columns : List SequentialCursor} {state final : State} {value : Value}
    (mixed : ZipColumns columns none) (ran : ZipsSequentialRows columns state (.ok value final)) :
    ∃ rows stop, ScansSequentialRows zipLimit columns rows stop ∧
      let address := state.heap.size + rows.length
      value = .list address ∧ final.heap.size = address + 1 ∧
        (∀ i, i < state.heap.size → final.heap[i]? = state.heap[i]?) ∧
        final.heap[address]? = some ⟨.list (tupleRowRefs state.heap.size rows), false⟩ ∧
        tupleRowFields final.heap state.heap.size rows := by
  cases ran with
  | counted schedule _ => have h := (columns_sound mixed).symm.trans (columns_sound schedule); contradiction
  | rows _ stepped _ allocated =>
    obtain ⟨identity, layout⟩ := materializedTupleRows_layout allocated
    exact ⟨_, _, stepped, (EStateM.Result.ok.inj identity).1, layout⟩

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Zip
