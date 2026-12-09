module

public import Silmaril.Formats.Parquet.FlatProjection.Events.Logical.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Events.Thms
import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Semantics.Relational.Scan.Thms
import Silmaril.Proofs.Formats.Parquet.FlatProjection.Events.Logical.Collection

public section

namespace Silmaril.Formats.Parquet.FlatProjection.Events.Logical

open Silmaril.Relational
open Arrow.Dictionary.Stream.Mixed

variable {Cause : Type}

/-- Parquet normalization tags the native flattened rows in order and
preserves the original terminal outcome and source error payload. -/
theorem collect_ofParquet {source : ParquetSchema}
    (trace : Arrow.Events.Trace source FlatProjection.Events.Cell FlatProjection.Events.Error)
    {binding : Binding source} (admitted : bind source = .ok binding) :
    (ofParquet (Cause := Cause) (.ok ⟨source, trace⟩)).collect =
      .ok ⟨⟨binding.schema, trace.rows.map binding.row⟩, mapTermination Error.parquet trace.termination⟩ :=
  Proofs.Formats.Parquet.FlatProjection.Events.Logical.collect_parquet trace admitted

/-- Specialize the collection law to the existing native checked file read. -/
theorem collect_readParquet {limits : FlatProjection.Events.Limits} {input : Bytes} {ordinals : Array Nat}
    {checked : FlatProjection.Events.Checked} {binding : Binding checked.schema}
    (opened : FlatProjection.Events.openFile limits input ordinals = .ok checked)
    (admitted : bind checked.schema = .ok binding) :
    collectRows (readParquet (Cause := Cause) limits input ordinals) =
      .ok (List.ofFn binding.schema.kind,
        Values.Events.tableRows ⟨binding.schema, (checked.trace limits).rows.map binding.row⟩,
        mapTermination Error.parquet (checked.trace limits).termination) := by
  simp only [readParquet, FlatProjection.Events.readAll, opened, Except.map, collectRows]
  rw [collect_ofParquet (Cause := Cause) (checked.trace limits) admitted]

/-- IPC normalization only tags errors while keeping the logical schema and rows. -/
theorem collect_ofIpc (source : Values.Events.EventStream Cause) :
    collectRows (ofIpc source) =
      (Except.mapError Error.ipc (source.collect.map fun
        (observation : Arrow.Events.Observation String Values.Events.Cell (Values.Events.Error Cause)) =>
        (observation.table.schema, Values.Events.tableRows observation.table, observation.termination))).map
          (fun (schema, rows, stop) => (List.ofFn schema.kind, rows, mapTermination Error.ipc stop)) := by
  cases source with
  | error => rfl
  | ok source => cases source; rfl

/-- The finite comparison reflects the shared equivalence, including opening
and terminal outcomes. Disjoint source tags distinguish their failures. -/
theorem equivalent_iff_collectRows {left right : Stream Cause} :
    Arrow.Events.EventStream.Equivalent left right ↔ collectRows left = collectRows right :=
  Proofs.Formats.Parquet.FlatProjection.Events.Logical.equivalent_iff_collectRows

/-- An admitted ordered projection commutes with collection. The mapped
observation preserves the original status, even on a failed suffix. -/
theorem collect_project (source : Stream Cause) (selection : (schema : Schema) → Scan.Projection schema) :
    (project source selection).collect = source.collect.map (fun observation =>
      let p := selection observation.table.schema
      ⟨⟨p.schema, p.project observation.table.rows⟩, observation.termination⟩) := by
  rw [project, Arrow.Events.EventStream.collect_scan]
  simp [Scan.Projection.scan, Scan.select]

/-- Schema and row equality with the same outcome survives any common ordered
selection, independently of how the readers divided the records into batches. -/
theorem project_equivalent {left right : Stream Cause} (same : collectRows left = collectRows right)
    (selection : (schema : Schema) → Scan.Projection schema) :
    Arrow.Events.EventStream.Equivalent (project left selection) (project right selection) :=
  (equivalent_iff_collectRows.mpr same).scan selection (fun _ _ => some true)

/-- Combine the IPC reader's typed expansion theorem with the common collector.
Updates are accounted for in the selected value stored in each original record. -/
theorem collect_replacement {limits : Values.Replacement.Limits} {input : KBytes}
    {trace : Values.Replacement.Trace} (readback : Values.Replacement.read limits input = .ok trace) :
    collectRows (ofIpc (Values.Events.ofReplacement (Values.Replacement.read limits input))) =
      .ok (List.ofFn (Values.Events.schema trace.fields).kind,
        (trace.events.filterMap Values.Events.replacementRecord).flatMap Values.Events.expandedRows,
        mapTermination Error.ipc (Values.Events.termination (Values.Events.replacementFailure trace.termination))) := by
  rw [collect_ofIpc, Values.Events.ofReplacement_collect readback]
  rfl

/-- A checked Parquet file with the IPC reader's expanded schema, rows and EOS
is equivalent after any common selection. The premise says nothing about
the dictionary events, IPC batch cuts or Parquet row-group cuts. -/
theorem replacement_parquet_project {ipcLimits : Values.Replacement.Limits} {ipcInput : KBytes}
    {trace : Values.Replacement.Trace} {offset : Nat}
    (readback : Values.Replacement.read ipcLimits ipcInput = .ok trace)
    (eos : trace.termination = .eos offset) {parquetLimits : FlatProjection.Events.Limits}
    {parquetInput : Bytes} {ordinals : Array Nat}
    (agreement : collectRows (readParquet (Cause := Values.Replacement.Error) parquetLimits parquetInput ordinals) =
      .ok (List.ofFn (Values.Events.schema trace.fields).kind,
        (trace.events.filterMap Values.Events.replacementRecord).flatMap Values.Events.expandedRows, .eos))
    (selection : (schema : Schema) → Scan.Projection schema) :
    Arrow.Events.EventStream.Equivalent
      (project (ofIpc (Values.Events.ofReplacement (Values.Replacement.read ipcLimits ipcInput))) selection)
      (project (readParquet parquetLimits parquetInput ordinals) selection) := by
  apply project_equivalent _ selection
  rw [collect_replacement readback, eos]
  exact agreement.symm

end Silmaril.Formats.Parquet.FlatProjection.Events.Logical
