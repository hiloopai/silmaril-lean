module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.Defs

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events

open Silmaril.Formats.Arrow
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed
open _root_.Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events
open Silmaril.Relational

variable {Cause : Type}

theorem batch_rows {fields : List Dictionary.MixedValueField} {batch : Values.Batch}
    (aligned : Aligned fields batch) :
    (schema fields).eraseTable (Cell := fun _ => Option Value) (fun _ value => value)
      (batchOf fields batch aligned).toRows = expandedRows batch := by
  unfold PositionalSchema.eraseTable AlignedColumns.toRows expandedRows
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext r
  have width : (schema fields).width = (batch.map (fun column => (cells column)[r.val]?.join)).length := by
    simp [schema, aligned.1]
  apply List.ext_getElem (by simpa using width)
  intro i hi hj
  have within : i < (schema fields).width := by simpa only [Function.comp_apply, List.length_ofFn] using hi
  change (List.ofFn (α := Option Value) (fun j : Fin (schema fields).width =>
    ((batchOf fields batch aligned).values j).get
      (r.cast ((batchOf fields batch aligned).length_eq j).symm)))[i]'(by simpa only [List.length_ofFn] using within) = _
  simp only [List.getElem_ofFn, List.getElem_map]
  have ib : i < batch.length := by simpa using hj
  have inside : r.val < (cells batch[i]).length := by
    rw [aligned.2 _ (List.getElem_mem _)]
    exact r.isLt
  simp [batchOf, List.getElem?_eq_getElem inside]
  rfl

theorem records_exact (fields : List Dictionary.MixedValueField) (stop : Option (Nat × Nat × Cause))
    (ordinal : Nat) (batches : List Values.Batch)
    (aligned : ∀ batch ∈ batches, Aligned fields batch) :
    tableRows (records fields stop ordinal batches).collect.table = batches.flatMap expandedRows ∧
      (records fields stop ordinal batches).termination = termination stop := by
  induction batches generalizing ordinal with
  | nil => exact ⟨rfl, rfl⟩
  | cons batch rest ih =>
    have current := aligned batch (List.mem_cons_self ..)
    obtain ⟨rows, ended⟩ := ih (ordinal + 1) (fun next mem => aligned next (List.mem_cons_of_mem _ mem))
    simp only [records, dite_eq_left current, ended, and_true, List.flatMap_cons]
    change (schema fields).eraseTable (Cell := fun _ => Option Value) (fun _ value => value)
      ((batchOf fields batch current).toRows ++ (records fields stop (ordinal + 1) rest).rows) = _
    rw [PositionalSchema.eraseTable, List.map_append]
    exact congrArg₂ (· ++ ·) (batch_rows current) rows

theorem gather {Trace : Type} (fields : Trace → List Dictionary.MixedValueField)
    (batches : Trace → List Values.Batch) (stop : Trace → Option (Nat × Nat × Cause))
    (trace : Trace) (aligned : ∀ batch ∈ batches trace, Aligned (fields trace) batch) :
    ((ofRead fields batches stop (.ok trace)).collect.map fun observed =>
      (observed.table.schema, tableRows observed.table, observed.termination)) =
      .ok (schema (fields trace), (batches trace).flatMap expandedRows, termination (stop trace)) := by
  obtain ⟨rows, ended⟩ := records_exact (fields trace) (stop trace) 0 (batches trace) aligned
  change Except.ok (_, tableRows (records (fields trace) (stop trace) 0 (batches trace)).collect.table,
    (records (fields trace) (stop trace) 0 (batches trace)).termination) = _
  rw [rows, ended]
  rfl

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events
