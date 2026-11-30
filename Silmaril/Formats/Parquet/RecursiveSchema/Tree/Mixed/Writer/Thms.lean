module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows.Thms
import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer

open Arrow.RecursiveSchema.Batch.Rows (Observation)
open RecursiveSchema.ListPath.Rows (Atom)
open RecursiveSchema.Repeated.Chunk.Writer (encodeSection)
open Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Rows (Payload)

public section

/-- The BOOLEAN footer tag and PLAIN suffix encode only the present
typed values, preserving false and omitting each absent physical slot. -/
theorem boolean_column {limits : Limits} {checksum : Bool} {leaf : LeafPlan Kind}
    {offset : Nat} {atoms : List (Atom Payload)} {column : Tree.Writer.WrittenColumn Kind}
    (wire : Tree.Writer.ColumnWireFor encoding limits checksum leaf offset atoms column)
    (typed : leaf.path.kind = .boolean) :
    let bits := booleanValues (atoms.filterMap (·.word))
    column.index.metadata.metadata.physicalType = .boolean ∧
      bits.map Payload.boolean = atoms.filterMap (·.word) ∧
      column.page.body =
        ((encodeSection (repetitions leaf) (atoms.map (·.repetition))).append
          (encodeSection (definitions leaf) (atoms.map (·.definition)))).append
          (Plain.encodeBoolean bits) :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.boolean_column wire typed

theorem GroupsReadback.group_at {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot} {ordinal : Nat}
    {inputs : List Observation} {groups : List WrittenGroup}
    (wire : GroupsReadback limits compiled ordinal inputs groups)
    {index : Nat} {input : Observation} (found : inputs[index]? = some input) :
    ∃ group, groups[index]? = some group ∧ GroupReadback limits compiled (ordinal + index) input group :=
  Tree.Writer.GroupsReadbackFor.group_at wire found

/-- The actual native decoder returns the exact typed trace in footer leaf order. -/
theorem GroupReadback.original_group {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot} {ordinal : Nat}
    {input : Observation} {group : WrittenGroup} (wire : GroupReadback limits compiled ordinal input group) :
    ∃ result, Rows.readGroupChecked compiled limits.reader ordinal = .ok result ∧
      result.observation = input ∧ originalTraces result = group.traces ∧
      result.input.leaves.map CheckedLeaf.column = List.range compiled.leaves.size := by
  obtain ⟨result, read, rows, traces⟩ := wire
  exact ⟨result, read, rows, traces, result.order⟩

/-- A successful write has canonical construction and independent native readback. -/
theorem emit_wire {limits : Limits} {input : Input} {out : Output}
    (written : emit limits input = .ok out) :
    ∃ groups, Construction limits input out groups ∧ Readback limits input out groups :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer.emit_wire written

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Mixed.Writer
