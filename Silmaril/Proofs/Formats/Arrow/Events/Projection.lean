module

public import Silmaril.Formats.Arrow.Events.Defs
import Silmaril.Semantics.Relational.Scan.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Events

open Silmaril.Formats.Arrow.Events Silmaril.Relational

variable {Id Kind Error : Type*} {Value : Kind → Type*} {schema : Scan.Schema Id Kind}

theorem scan_true (trace : Trace schema Value Error) (p : Scan.Projection schema) :
    trace.scan p (fun _ => some true) =
      ⟨trace.batches.map p.projectColumns, trace.termination⟩ := by
  have projectBatch (batch : Batch schema Value) :
      AlignedColumns.ofRows (p.scan (fun _ => some true) batch.toRows) =
        p.projectColumns batch := by
    have rows : (p.projectColumns batch).toRows = p.project batch.toRows :=
      p.rowsEquiv_projectColumns batch
    rw [← AlignedColumns.ofRows_toRows (p.projectColumns batch), rows]
    simp [Scan.Projection.scan, Scan.select]
  simp only [Trace.scan, projectBatch]

end Silmaril.Proofs.Formats.Arrow.Events
