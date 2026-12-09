module

public import Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning.Defs
import Silmaril.Proofs.Formats.Parquet.ColumnIndex.Signed.Pruning.Correctness

public section

namespace Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning

open Silmaril.Relational
open FlatProjection.Events.Logical (Schema)
open Snapshot.FlatInt32.Pruning (Comparison)

variable {snapshot : Snapshot.Checked} {name : String} {layout : FlatColumn.Layout}
variable {limits : Limits} {binding : FlatColumn.Binding snapshot ⟨name, .int32, layout⟩} {group : Nat}

/-- Prepared execution and the unpruned selected-column query have the same
ordered projected rows and terminal outcome. Preparation establishes that
every original page decodes successfully under the exact reader limits. -/
theorem Checked.scan_equivalent (checked : Checked limits binding group)
    (comparison : Comparison) (value : Int32) (projection : (s : Schema) → Scan.Projection s) :
    Arrow.Events.EventStream.Equivalent (checked.scan comparison value projection)
      (reference limits binding group comparison value projection) :=
  Proofs.Formats.Parquet.ColumnIndex.Signed.Pruning.scan_equivalent checked comparison value projection

/-- Any ordered payload aligned with the complete predicate slots has the
same matching rows after slicing to the certified retained intervals. -/
theorem Checked.filter_retained (checked : Checked limits binding group)
    (comparison : Comparison) (value : Int32) {β : Type}
    (rows : List β) (extract : β → Option Int32) {slots : Slots}
    (full : readFull limits binding group = .ok slots) (aligned : rows.map extract = slots) :
    let passes := fun row => ((extract row).map (comparison.test · value)).getD false
    ((checked.retainedPages comparison value).flatMap (fun item =>
      (rows.drop item.2.location.firstRow).take item.2.rowCount)).filter passes = rows.filter passes :=
  Proofs.Formats.Parquet.ColumnIndex.Signed.Pruning.filter_retained
    checked comparison value rows extract full aligned

end Silmaril.Formats.Parquet.ColumnIndex.Signed.Pruning
