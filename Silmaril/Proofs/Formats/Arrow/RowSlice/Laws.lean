module

public import Silmaril.Formats.Arrow.RowSlice.Defs
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.RowSlice

open Silmaril.Formats.Arrow.RowSlice Silmaril.Formats.Arrow.Events Silmaril.Relational

variable {Id Kind Error : Type*} {Value : Kind → Type*} {schema : Scan.Schema Id Kind}

private theorem after_after (window : Window) (left right : Nat) :
    (window.after left).after right = window.after (left + right) := by
  cases window
  simp only [Window.after, Window.mk.injEq]
  omega

private theorem select_append {α : Type*} (window : Window) (left right : List α) :
    window.select (left ++ right) =
      window.select left ++ (window.after left.length).select right := by
  simp only [Window.select, Window.after, List.drop_append, List.take_append, List.length_drop]

private theorem sliceBatch_ofRows (window : Window) (rows : Scan.Table schema Value) :
    sliceBatch window (AlignedColumns.ofRows rows) = AlignedColumns.ofRows (window.select rows) := by
  apply AlignedColumns.ext
  · simp [sliceBatch, AlignedColumns.ofRows, Window.select, Window.keptCount]
  · funext i
    simp [sliceBatch, AlignedColumns.ofRows, Window.select, List.map_take, List.map_drop]

theorem rows_sliceBatch (window : Window) (batch : Batch schema Value) :
    (sliceBatch window batch).toRows = window.select batch.toRows := by
  rw [← AlignedColumns.toRows_ofRows (window.select batch.toRows), ← sliceBatch_ofRows,
    AlignedColumns.ofRows_toRows]

private theorem getBatch (window : Window) (batches : List (Batch schema Value)) (ordinal : Nat) :
    (List.zipWith sliceBatch (window.batchWindows (batches.map (·.rowCount))) batches)[ordinal]? =
      batches[ordinal]?.map (sliceBatch (window.after ((batches.take ordinal).map (·.rowCount)).sum)) := by
  induction batches generalizing window ordinal with
  | nil => simp [Window.batchWindows]
  | cons batch rest ih =>
    cases ordinal with
    | zero => simp [Window.batchWindows, Window.after]
    | succ ordinal =>
      simp only [List.map_cons, Window.batchWindows, List.zipWith_cons_cons, List.getElem?_cons_succ,
        List.take_succ_cons, List.sum_cons, ← after_after]
      exact ih (window.after batch.rowCount) ordinal

theorem getElem?_batches_sliceTrace (window : Window) (trace : Trace schema Value Error)
    (ordinal : Nat) :
    (sliceTrace window trace).batches[ordinal]? =
      trace.batches[ordinal]?.map
        (sliceBatch (window.after ((trace.batches.take ordinal).map (·.rowCount)).sum)) :=
  getBatch window trace.batches ordinal

theorem rows_sliceTrace (window : Window) (trace : Trace schema Value Error) :
    (sliceTrace window trace).rows = window.select trace.rows := by
  rcases trace with ⟨batches, outcome⟩
  induction batches generalizing window with
  | nil => simp [sliceTrace, Trace.rows, Window.batchWindows, Window.select]
  | cons batch rest ih =>
    simp only [sliceTrace, Trace.rows, List.map_cons, Window.batchWindows,
      List.zipWith_cons_cons, List.flatMap_cons, rows_sliceBatch] at ih ⊢
    rw [ih, select_append, AlignedColumns.length_toRows]

theorem collect_sliceEvents (window : Window) (stream : EventStream Id Value Error) :
    (sliceEvents window stream).collect = stream.collect.map (fun observation =>
      ⟨⟨observation.table.schema, window.select observation.table.rows⟩, observation.termination⟩) := by
  rcases stream with error | ⟨schema, trace⟩
  · rfl
  · exact congrArg
      (fun rows => Except.ok (⟨⟨schema, rows⟩, trace.termination⟩ : Observation Id Value Error))
      (rows_sliceTrace window trace)

end Silmaril.Proofs.Formats.Arrow.RowSlice
