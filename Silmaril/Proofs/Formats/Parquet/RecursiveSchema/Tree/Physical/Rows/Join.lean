module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows

open Silmaril.Formats Parquet
open Parquet.RecursiveSchema.Tree (LeafPlan)
open Parquet.RecursiveSchema.Tree.Physical
open Parquet.RecursiveSchema.Tree.Physical.Rows
open Parquet.RecursiveSchema.Tree.Occurrences (Boundary Fault Tape mapAtom)

private theorem map_atoms {α β : Type} (convert : α → β) (source : Tape α) :
    (source.mapPayload convert).atoms = source.atoms.map (mapAtom convert) := by
  simp [Tape.atoms, Tape.mapPayload, Function.comp_def]

private theorem tape_atoms {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    (carrier : Carrier snapshot width group column leaf) (observed : carrier.Observation) :
    (tape carrier observed).atoms = originalAtoms carrier observed := by
  cases carrier with
  | mixed _ original =>
    exact (map_atoms Payload.mixed _).trans
      (congrArg (List.map (mapAtom Payload.mixed)) (RecursiveSchema.Tree.Mixed.Rows.tape_atoms original observed))
  | byteArray _ original =>
    exact Parquet.RecursiveSchema.Tree.Occurrences.Plain.tape_atoms Payload.byteArray _ original.span observed

public theorem project_exact {limits : Snapshot.Limits} {snapshot : Snapshot.Checked} {group : Nat}
    {compiled : Compiled limits snapshot} {caps : Limits} (result : Checked compiled caps group) :
    RecursiveSchema.Tree.Rows.Projection.traceFor cells (schemaWidths compiled) result.input.leaves.length
      limits.maxSchemaDepth compiled.schema.fields result.observation.rows =
        some ((result.input.leaves.map fun leaf => originalAtoms leaf.bound.carrier leaf.observation).toArray) := by
  simpa [tapes, Function.comp_def, tape_atoms] using result.exact.exact

private theorem original_entry {snapshot : Snapshot.Checked} {width group column : Nat} {leaf : LeafPlan Kind}
    (carrier : Carrier snapshot width group column leaf) (observed : carrier.Observation) (boundary : Boundary)
    (found : match boundary with
      | .slot point => ((tape carrier observed).slots[point.slot]?.map (·.point)) = some point
      | .end point => (tape carrier observed).finish = point) :
    OriginalBoundary carrier observed boundary := by
  cases carrier with
  | mixed _ original =>
    apply RecursiveSchema.Tree.Mixed.Rows.boundary_of_tape original observed boundary
    cases boundary with
    | slot point =>
      simpa only [tape, Tape.mapPayload, Array.getElem?_map, Option.map_map, Function.comp_def] using found
    | «end» point => exact found
  | byteArray _ original =>
    cases boundary with
    | slot _ =>
      exact RecursiveSchema.Tree.Occurrences.Plain.original_slot (span := original.span) found
    | «end» _ => exact found.symm

public theorem original_boundary {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Limits} {group : Nat}
    {input : GroupLeaves compiled caps group} {boundary : Boundary}
    (found : RecursiveSchema.Tree.Rows.originalBoundary (tapes input) boundary) :
    ∃ leaf, input.leaves[boundary.point.column.column]? = some leaf ∧
      OriginalBoundary leaf.bound.carrier leaf.observation boundary := by
  unfold RecursiveSchema.Tree.Rows.originalBoundary tapes at found
  simp only [List.getElem?_toArray, List.getElem?_map] at found
  cases selected : input.leaves[boundary.point.column.column]? with
  | none => simp [selected] at found
  | some leaf =>
    rw [selected] at found
    exact ⟨leaf, rfl, original_entry leaf.bound.carrier leaf.observation boundary found⟩

public theorem join_failure {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Compiled limits snapshot} {caps : Limits} {group : Nat} {fault : Fault}
    (read : readGroupChecked compiled caps group = .error (.join group fault)) :
    ∃ input, readGroupLeaves compiled caps group = .ok input ∧
      RecursiveSchema.Tree.Rows.originalFault (tapes input) fault ∧
      (fault.shared → RecursiveSchema.Tree.Occurrences.assembleFor cells (schemaWidths compiled)
        caps.rows.maxSlots limits.maxSchemaDepth compiled.schema.fields input.admission.value.numRows.toNat
        (tapes input) = .error fault) := by
  unfold readGroupChecked at read
  split at read
  · cases Except.error.inj read
  next input original =>
    cases joined : RecursiveSchema.Tree.Rows.joinFor cells (schemaWidths compiled) caps.rows.maxSlots
        limits.maxSchemaDepth compiled.schema.fields input.admission.value.numRows.toNat (tapes input) with
    | ok rows => simp [joined, Except.mapError, bind, Except.bind, pure, Except.pure] at read
    | error cause =>
      simp [joined, Except.mapError, bind, Except.bind] at read
      subst fault
      exact ⟨input, original, cause.property, RecursiveSchema.Tree.Rows.joinFor_shared_failure joined⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows
