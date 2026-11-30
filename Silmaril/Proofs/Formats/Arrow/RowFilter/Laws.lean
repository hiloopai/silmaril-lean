module

public import Silmaril.Formats.Arrow.RowFilter.Defs
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.RowFilter

open Silmaril.Formats.Arrow Silmaril.Formats.Arrow.RowFilter Silmaril.Relational

variable {Id Error : Type*} {source : Scan.Schema Id FieldType}

theorem rows_filterTrace (predicate : Predicate source) (trace : Events.Trace source Scalar Error) :
    (filterTrace predicate trace).rows = Scan.select predicate.eval trace.rows := by
  rcases trace with ⟨batches, termination⟩
  induction batches with
  | nil => rfl
  | cons batch rest ih =>
    simp only [filterTrace, Events.Trace.rows, List.map_cons, List.flatMap_cons,
      filterBatch, batchOfSelectedRows, AlignedColumns.toRows_ofRows, Scan.select,
      List.filter_append] at ih ⊢
    rw [ih]

theorem collect_filterEvents (stream : Events.EventStream Id Scalar Error)
    (predicate : (schema : Scan.Schema Id FieldType) → Predicate schema) :
    (filterEvents stream predicate).collect = stream.collect.map (fun observation =>
      ⟨⟨observation.table.schema,
        Scan.select (predicate observation.table.schema).eval observation.table.rows⟩,
        observation.termination⟩) := by
  rcases stream with error | ⟨schema, trace⟩
  · rfl
  · exact congrArg
      (fun rows => Except.ok (⟨⟨schema, rows⟩, trace.termination⟩ : Events.Observation Id Scalar Error))
      (rows_filterTrace (predicate schema) trace)

end Silmaril.Proofs.Formats.Arrow.RowFilter
