module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Join

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows

open Occurrences (Fault)
open Repeated

public section

/-- Projecting the rebuilt rows recovers the exact levels and typed values
from every original leaf, in physical column and slot order. -/
theorem project_exact {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Limits} (result : Checked compiled caps group) :
    Tree.Rows.Projection.traceFor cells (schemaWidths compiled) result.input.leaves.length limits.maxSchemaDepth
      compiled.schema.fields result.observation.rows =
        some ((result.input.leaves.map fun leaf => originalAtoms leaf.bound.carrier leaf.observation).toArray) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.project_exact result

/-- A checked PLAIN page contributes one atom for every original logical
slot. Its values retain the distinction between empty bytes and absence. -/
theorem binary_axes {caps : ByteArray.Limits} {plan : PlainLeaf.Plan} {source : Bytes} {frame : Page.Frame}
    {start : ListPath.Chunk.State} {remaining ceiling : Nat} {decoded : PlainLeaf.Chunk.Decoded Bytes}
    (wire : PlainLeaf.Chunk.DataWire (Plain.ByteArray.decode caps.values) caps.chunk plan source frame
      start remaining ceiling decoded) :
    (Occurrences.Plain.atoms Payload.byteArray decoded).map (fun atom => (atom.repetition, atom.definition)) =
      decoded.repetitions.zip decoded.definitions ∧
    (Occurrences.Plain.atoms Payload.byteArray decoded).map (·.word) = decoded.values.map (·.map Payload.byteArray) :=
  Occurrences.Plain.axes Payload.byteArray wire

theorem readGroup_checked {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Limits} {group : Nat} {batch : Observation}
    (accepted : readGroup compiled caps group = .ok batch) :
    ∃ result, readGroupChecked compiled caps group = .ok result ∧ result.observation = batch := by
  unfold readGroup at accepted
  cases result : readGroupChecked compiled caps group <;> simp [result, Except.map] at accepted
  exact ⟨_, rfl, accepted⟩

theorem Checked.order {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Limits} (result : Checked compiled caps group) :
    result.input.leaves.map CheckedLeaf.column = List.range compiled.leaves.size :=
  result.input.ordered

theorem Checked.rows_exact {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Limits} (result : Checked compiled caps group) :
    result.observation.rows.length = result.observation.rowCount ∧
      result.observation.rowCount = result.input.admission.value.numRows.toNat :=
  ⟨result.exact.count, result.count⟩

theorem Checked.bounded {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Limits} (result : Checked compiled caps group) :
    compiled.leaves.size ≤ caps.rows.maxColumns ∧ result.observation.rowCount ≤ caps.rows.chunk.maxRows ∧
      Tree.Rows.declaredSlots result.input.admission.value ≤ caps.rows.maxSlots ∧
      Tree.Rows.slotCount (tapes result.input) ≤ caps.rows.maxSlots :=
  ⟨result.input.admission.columnLimit, result.count ▸ result.input.admission.rowLimit,
    result.input.admission.slotLimit, result.exact.bounded⟩

/-- A topology boundary resolves to the original checked leaf, its frame
and local slot, or the original exclusive end of its chunk. -/
theorem original_boundary {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Limits} {group : Nat}
    {input : GroupLeaves compiled caps group} {boundary : Occurrences.Boundary}
    (found : Tree.Rows.originalBoundary (tapes input) boundary) :
    ∃ leaf, input.leaves[boundary.point.column.column]? = some leaf ∧
      OriginalBoundary leaf.bound.carrier leaf.observation boundary :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.original_boundary found

theorem leaf_failure {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Limits} {group : Nat} {cause : Physical.Error}
    (read : readGroupLeaves compiled caps group = .error cause) :
    readGroupChecked compiled caps group = .error (.leaf group cause) := by
  unfold readGroupChecked
  split <;> simp_all

/-- The shared assembler reaches the reported disagreement after every
original leaf has been checked, and its boundaries retain their provenance. -/
theorem join_failure {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Limits} {group : Nat} {fault : Fault}
    (read : readGroupChecked compiled caps group = .error (.join group fault)) :
    ∃ input, readGroupLeaves compiled caps group = .ok input ∧
      Tree.Rows.originalFault (tapes input) fault ∧
      (fault.shared → Occurrences.assembleFor cells (schemaWidths compiled) caps.rows.maxSlots limits.maxSchemaDepth
        compiled.schema.fields input.admission.value.numRows.toNat (tapes input) = .error fault) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.join_failure read

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows
