module

public import Silmaril.Formats.Arrow.Events.Thms
import Silmaril.Proofs.Formats.Arrow.Events.Projection
import Silmaril.Semantics.Relational.Scan.Thms

/-! Exact batch and prefix laws for a positional scan that keeps every row. -/

public section

namespace Silmaril.Formats.Arrow.Events.Trace

open Silmaril.Relational

variable {Id Kind Error : Type*} {Value : Kind → Type*} {schema : Scan.Schema Id Kind}

/-- Keeping every row projects each batch's typed columns at their selected
ordinals, retaining batch boundaries and the original terminal outcome. -/
theorem scan_true (trace : Trace schema Value Error) (p : Scan.Projection schema) :
    trace.scan p (fun _ => some true) =
      ⟨trace.batches.map p.projectColumns, trace.termination⟩ :=
  Proofs.Formats.Arrow.Events.scan_true trace p

/-- The batch at each ordinal is the exact column projection of the original
batch at that ordinal. An out-of-range ordinal stays out of range. -/
theorem getElem?_batches_scan_true (trace : Trace schema Value Error) (p : Scan.Projection schema)
    (ordinal : Nat) :
    (trace.scan p (fun _ => some true)).batches[ordinal]? =
      trace.batches[ordinal]?.map p.projectColumns := by
  rw [scan_true]
  exact List.getElem?_map

/-- The ordered batch row counts are preserved, including at output width zero. -/
theorem rowCounts_scan_true (trace : Trace schema Value Error) (p : Scan.Projection schema) :
    (trace.scan p (fun _ => some true)).batches.map (·.rowCount) =
      trace.batches.map (·.rowCount) := by
  simp only [scan_true, List.map_map, Function.comp_def, Scan.Projection.rowCount_projectColumns]

/-- Projection carries every batch in a completed prefix, including explicit
zero-row batches. The trace may end in any terminal outcome. -/
theorem scan_true_prefix (trace : Trace schema Value Error) (p : Scan.Projection schema)
    {batches : List (Batch schema Value)} (completed : List.IsPrefix batches trace.batches) :
    List.IsPrefix (batches.map p.projectColumns) (trace.scan p (fun _ => some true)).batches := by
  rw [scan_true]
  exact completed.map p.projectColumns

end Silmaril.Formats.Arrow.Events.Trace
