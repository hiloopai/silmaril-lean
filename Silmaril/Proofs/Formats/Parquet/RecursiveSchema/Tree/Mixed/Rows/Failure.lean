module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Defs
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Occurrences.Plain.Thms

namespace Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows

open Silmaril.Formats.Parquet Silmaril.Formats.Parquet.RecursiveSchema
open Tree.Mixed Tree.Mixed.Rows
open Tree.Occurrences (Fault Boundary addressedPage)

private theorem original_slot {snapshot : Snapshot.Checked} {width group column : Nat}
    {leaf : Tree.LeafPlan Tree.Mixed.Kind} (carrier : Carrier snapshot width group column leaf)
    (observed : carrier.Observation) {index : Nat} {point : Repeated.Rows.Point}
    (found : ((tape carrier observed).slots[index]?.map (·.point)) = some point) :
    OriginalBoundary carrier observed (.slot point) := by
  cases carrier with
  | signed kind original exact =>
    simp only [tape, signedTape, Array.getElem?_map, Option.map_map, Function.comp_def] at found
    obtain ⟨entry, indexed, coordinate⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨page, ordinal, localSlot, atPage, atSlot, originalPoint⟩ := Tree.Rows.tape_of_slot indexed
    exact ⟨page, ordinal, localSlot, entry.atom, atPage, atSlot, coordinate.symm.trans originalPoint⟩
  | boolean kind original =>
    exact Tree.Occurrences.Plain.original_slot (span := original.span) found

private theorem original_finish {snapshot : Snapshot.Checked} {width group column : Nat}
    {leaf : Tree.LeafPlan Tree.Mixed.Kind} (carrier : Carrier snapshot width group column leaf)
    (observed : carrier.Observation) {point : Repeated.Rows.Point}
    (found : (tape carrier observed).finish = point) :
    OriginalBoundary carrier observed (.end point) := by
  cases carrier <;> exact found.symm

public theorem boundary_of_tape {snapshot : Snapshot.Checked} {width group column : Nat}
    {leaf : Tree.LeafPlan Tree.Mixed.Kind} (carrier : Carrier snapshot width group column leaf)
    (observed : carrier.Observation) (boundary : Boundary)
    (found : match boundary with
      | .slot point => ((tape carrier observed).slots[point.slot]?.map (·.point)) = some point
      | .end point => (tape carrier observed).finish = point) :
    OriginalBoundary carrier observed boundary := by
  cases boundary with
  | slot _ => exact original_slot carrier observed found
  | «end» _ => exact original_finish carrier observed found

public theorem original_boundary {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Tree.Mixed.Compiled limits snapshot} {caps : Tree.Rows.Limits} {group : Nat}
    {input : GroupLeaves compiled caps group} {boundary : Boundary}
    (found : Tree.Rows.originalBoundary (tapes input) boundary) :
    ∃ leaf, input.leaves[boundary.point.column.column]? = some leaf ∧
      OriginalBoundary leaf.bound.carrier leaf.observation boundary := by
  unfold Tree.Rows.originalBoundary tapes at found
  simp only [List.getElem?_toArray, List.getElem?_map] at found
  cases selected : input.leaves[boundary.point.column.column]? with
  | none => simp [selected] at found
  | some leaf =>
    refine ⟨leaf, rfl, ?_⟩
    rw [selected] at found
    exact boundary_of_tape leaf.bound.carrier leaf.observation boundary found

public theorem join_failure {limits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {compiled : Tree.Mixed.Compiled limits snapshot} {caps : Tree.Rows.Limits} {group : Nat} {fault : Fault}
    (read : readGroupChecked compiled caps group = .error (.join fault)) :
    ∃ input, readGroupLeaves compiled caps group = .ok input ∧
      Tree.Rows.originalFault (tapes input) fault ∧
      (fault.shared → Tree.Occurrences.assembleFor cells (schemaWidths compiled) caps.maxSlots
        limits.maxSchemaDepth compiled.schema.fields input.admission.value.numRows.toNat (tapes input) = .error fault) := by
  unfold readGroupChecked at read
  split at read
  · cases Except.error.inj read
  next input original =>
    cases joined : Tree.Rows.joinFor cells (schemaWidths compiled) caps.maxSlots limits.maxSchemaDepth
        compiled.schema.fields input.admission.value.numRows.toNat (tapes input) with
    | ok rows => simp [joined, Except.mapError, bind, Except.bind, pure, Except.pure] at read
    | error cause =>
      simp [joined, Except.mapError, bind, Except.bind] at read
      subst fault
      exact ⟨input, original, cause.property, Tree.Rows.joinFor_shared_failure joined⟩

end Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows
