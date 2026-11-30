module

public import Silmaril.Formats.Arrow.RowFilter.Defs
import Silmaril.Formats.Arrow.Events.Projection.Thms
import Silmaril.Proofs.Formats.Arrow.RowFilter.Laws
import Silmaril.Semantics.Relational.Table.Thms

public section

namespace Silmaril.Formats.Arrow.RowFilter

open Silmaril.Relational

variable {Id Error : Type*} {source : Scan.Schema Id FieldType}

/-- A caller with materialized rows can prepare the filtered batch directly. -/
theorem filterBatch_ofRows (predicate : Predicate source) (rows : Scan.Table source Scalar) :
    filterBatch predicate (AlignedColumns.ofRows rows) = batchOfSelectedRows predicate rows := by
  rw [filterBatch, AlignedColumns.toRows_ofRows]

/-- At each ordinal the output contains exactly the selected rows from that
batch. Past the final ordinal the output still has no batch. -/
theorem getElem?_batches_filterTrace (predicate : Predicate source)
    (trace : Events.Trace source Scalar Error) (ordinal : Nat) :
    (filterTrace predicate trace).batches[ordinal]?.map AlignedColumns.toRows =
      trace.batches[ordinal]?.map (fun batch => Scan.select predicate.eval batch.toRows) := by
  simp [filterTrace, filterBatch, batchOfSelectedRows, Option.map_map, Function.comp_def]

/-- A downstream positional projection acts on the filtered batch at the same
ordinal, including an empty batch and projections to width zero. -/
theorem getElem?_batches_project_filterTrace (predicate : Predicate source)
    (trace : Events.Trace source Scalar Error) (projection : Scan.Projection source) (ordinal : Nat) :
    ((filterTrace predicate trace).scan projection (fun _ => some true)).batches[ordinal]? =
      trace.batches[ordinal]?.map (projection.projectColumns ∘ filterBatch predicate) := by
  rw [Events.Trace.getElem?_batches_scan_true]
  simp [filterTrace, Option.map_map]

/-- The flattened event rows agree exactly with stable abstract table selection. -/
theorem rows_filterTrace (predicate : Predicate source) (trace : Events.Trace source Scalar Error) :
    (filterTrace predicate trace).rows = Scan.select predicate.eval trace.rows :=
  Proofs.Formats.Arrow.RowFilter.rows_filterTrace predicate trace

@[simp] theorem termination_filterTrace (predicate : Predicate source)
    (trace : Events.Trace source Scalar Error) :
    (filterTrace predicate trace).termination = trace.termination := rfl

/-- Collection gives the original schema, the abstract selection of its ordered
rows and the original outcome, including any open or terminal error. -/
theorem collect_filterEvents (stream : Events.EventStream Id Scalar Error)
    (predicate : (schema : Scan.Schema Id FieldType) → Predicate schema) :
    (filterEvents stream predicate).collect = stream.collect.map (fun observation =>
      ⟨⟨observation.table.schema,
        Scan.select (predicate observation.table.schema).eval observation.table.rows⟩,
        observation.termination⟩) :=
  Proofs.Formats.Arrow.RowFilter.collect_filterEvents stream predicate

end Silmaril.Formats.Arrow.RowFilter
