module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Exact
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Failure

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows

open Occurrences (Fault Boundary)

public section

/-- The Boolean slots retain both original level axes and all aligned payload
bits from the checked V1 or V2 page. False remains present. -/
theorem boolean_axes {limits : Boolean.Chunk.Limits} {plan : Boolean.Plan} {source : Bytes}
    {frame : Page.Frame} {start : ListPath.Chunk.State} {remaining ceiling : Nat} {decoded : Boolean.Chunk.Decoded}
    (wire : Boolean.Chunk.DataWire limits plan source frame start remaining ceiling decoded) :
    (booleanAtoms decoded).map (fun atom => (atom.repetition, atom.definition)) =
      decoded.repetitions.zip decoded.definitions ∧
    (booleanAtoms decoded).map (·.word) = decoded.values.map (·.map Payload.boolean) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.boolean_axes wire

/-- Each observed Boolean page carries its original version-specific decoder proof. -/
theorem boolean_page {snapshot : Snapshot.Checked} {plan : Boolean.Plan} {group column : Nat}
    {limits : Boolean.Chunk.Limits} {carrier : Boolean.Chunk.CarrierFor snapshot plan group column}
    {observed : Boolean.Chunk.Observation} (wire : Boolean.Chunk.Wire limits carrier observed)
    {page : Boolean.Chunk.ObservedPage} (member : page ∈ observed.pages) :
    Boolean.Chunk.DataWire limits plan snapshot.bytes page.frame page.start
      (carrier.chunk.metadata.numValues.toNat - page.start.slots) carrier.rowGroup.numRows.toNat page.decoded :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.boolean_page wire member

/-- Reconstructing and then projecting the rows recovers every typed original
slot, in physical leaf order and in original order within each leaf. -/
theorem project_exact {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Tree.Rows.Limits} (result : Checked compiled caps group) :
    Tree.Rows.Projection.traceFor cells (schemaWidths compiled) result.input.leaves.length limits.maxSchemaDepth
      compiled.schema.fields result.observation.rows =
        some ((result.input.leaves.map fun leaf => originalAtoms leaf.bound.carrier leaf.observation).toArray) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.project_exact result

theorem readGroup_checked {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Tree.Rows.Limits} {compiled : Compiled schemaLimits snapshot} {group : Nat} {batch : Observation}
    (accepted : readGroup compiled limits group = .ok batch) :
    ∃ result, readGroupChecked compiled limits group = .ok result ∧ result.observation = batch := by
  unfold readGroup at accepted
  cases result : readGroupChecked compiled limits group <;> simp [result, Except.map] at accepted
  exact ⟨_, rfl, accepted⟩

theorem Checked.order {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Tree.Rows.Limits} (result : Checked compiled caps group) :
    result.input.leaves.map CheckedLeaf.column = List.range compiled.leaves.size :=
  result.input.ordered

theorem Checked.bounded {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Tree.Rows.Limits} (result : Checked compiled caps group) :
    compiled.leaves.size ≤ caps.maxColumns ∧ result.observation.rowCount ≤ caps.chunk.maxRows ∧
      Tree.Rows.declaredSlots result.input.admission.value ≤ caps.maxSlots ∧
      Tree.Rows.slotCount (tapes result.input) ≤ caps.maxSlots :=
  ⟨result.input.admission.columnLimit, result.count ▸ result.input.admission.rowLimit,
    result.input.admission.slotLimit, result.exact.bounded⟩

theorem tape_atoms {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    (carrier : Carrier snapshot width group column leaf) (observed : carrier.Observation) :
    (tape carrier observed).atoms = originalAtoms carrier observed :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.tape_atoms carrier observed

theorem boundary_of_tape {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    (carrier : Carrier snapshot width group column leaf) (observed : carrier.Observation) (boundary : Boundary)
    (found : match boundary with
      | .slot point => ((tape carrier observed).slots[point.slot]?.map (·.point)) = some point
      | .end point => (tape carrier observed).finish = point) :
    OriginalBoundary carrier observed boundary :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.boundary_of_tape carrier observed boundary found

/-- Both kinds of boundary resolve to the original checked leaf, with its
original frame and local slot or its original chunk end. -/
theorem original_boundary {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Tree.Rows.Limits} {group : Nat}
    {input : GroupLeaves compiled caps group} {boundary : Boundary}
    (found : Tree.Rows.originalBoundary (tapes input) boundary) :
    ∃ leaf, input.leaves[boundary.point.column.column]? = some leaf ∧
      OriginalBoundary leaf.bound.carrier leaf.observation boundary :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.original_boundary found

theorem leaf_failure {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Tree.Rows.Limits} {group : Nat} {cause : Mixed.Error}
    (read : readGroupLeaves compiled caps group = .error cause) :
    readGroupChecked compiled caps group = .error (.leaf cause) := by
  unfold readGroupChecked
  split <;> simp_all

/-- Topology faults follow all original leaf reads. The shared traversal
returns the reached disagreement with checked original boundaries. -/
theorem join_failure {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Tree.Rows.Limits} {group : Nat} {fault : Fault}
    (read : readGroupChecked compiled caps group = .error (.join fault)) :
    ∃ input, readGroupLeaves compiled caps group = .ok input ∧
      Tree.Rows.originalFault (tapes input) fault ∧
      (fault.shared → Occurrences.assembleFor cells (schemaWidths compiled) caps.maxSlots limits.maxSchemaDepth
        compiled.schema.fields input.admission.value.numRows.toNat (tapes input) = .error fault) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.join_failure read

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows
