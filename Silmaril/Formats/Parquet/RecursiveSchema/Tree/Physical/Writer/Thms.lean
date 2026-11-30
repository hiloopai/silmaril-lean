module

public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Rows.Events.Thms
public import Silmaril.Formats.Parquet.RecursiveSchema.Tree.Writer.Thms
import Silmaril.Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer

namespace Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer

open RecursiveSchema.ListPath.Rows (Atom)
open RecursiveSchema.Repeated.Chunk.Writer (encodeSection)
open Arrow.RecursiveSchema.Stream.Events (declarations fieldName)

public section

/-- The BYTE_ARRAY column contains only defined values with their exact
four-byte length prefixes and octets. -/
theorem byteArray_column {limits : Limits} {checksum : Bool} {leaf : LeafPlan Kind}
    {offset : Nat} {atoms : List (Atom Rows.Payload)}
    {column : Tree.Writer.WrittenColumn Kind}
    (wire : Tree.Writer.ColumnWireFor (encoding limits) limits.tree checksum leaf offset atoms column)
    (typed : leaf.path.kind = .byteArray) :
    let words := atoms.filterMap (·.word)
    let bytes := byteArrays words
    ∃ scalars, Plain.ByteArray.encode limits.values bytes = .ok scalars ∧
      bytes.map Rows.Payload.byteArray = words ∧ column.index.metadata.metadata.physicalType = .byteArray ∧
      column.page.body =
        ((encodeSection (repetitions leaf) (atoms.map (·.repetition))).append
          (encodeSection (definitions leaf) (atoms.map (·.definition)))).append scalars :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.byteArray_column wire typed

theorem GroupsReadback.group_at {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot} {ordinal : Nat}
    {inputs : List Observation} {groups : List WrittenGroup}
    (wire : GroupsReadback limits compiled ordinal inputs groups)
    {index : Nat} {input : Observation} (found : inputs[index]? = some input) :
    ∃ group, groups[index]? = some group ∧ GroupReadback limits compiled (ordinal + index) input group :=
  Tree.Writer.GroupsReadbackFor.group_at wire found

/-- Reopened observations and physical atoms are exact at the original
group ordinal and in original leaf order. -/
theorem GroupReadback.original_group {schemaLimits : Snapshot.Limits} {snapshot : Snapshot.Checked}
    {limits : Limits} {compiled : Compiled schemaLimits snapshot} {ordinal : Nat}
    {input : Observation} {group : WrittenGroup} (wire : GroupReadback limits compiled ordinal input group) :
    ∃ result, Rows.readGroupChecked compiled limits.reader ordinal = .ok result ∧
      result.observation.rowCount = input.rowCount ∧ result.observation.rows = input.rows ∧
      originalTraces result = group.traces ∧
      result.input.leaves.map CheckedLeaf.column = List.range compiled.leaves.size := by
  obtain ⟨result, read, rows, traces⟩ := wire
  exact ⟨result, read, congrArg (·.rowCount) rows, congrArg (·.rows) rows, traces, result.order⟩

/-- The existing Physical Tree Events reader recovers the ordered schema,
one observation per supplied group, and a successful terminal event. -/
theorem Readback.events {limits : Limits} {input : Input} {output : Output} {groups : List WrittenGroup}
    (readback : Readback limits input output groups) :
    ∃ events, Rows.Events.read limits.tree.schema.snapshot limits.reader output.bytes = .ok events ∧
      declarations events.1 = input.schema.fields.map (fun field => (fieldName field, field)) ∧
      events.2.batches.map (observation ∘ Rows.Events.eraseBatch) = input.groups ∧ events.2.termination = .eos :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.readback_events readback

theorem emit_wire {limits : Limits} {input : Input} {out : Output}
    (written : emit limits input = .ok out) :
    ∃ groups, Construction limits input out groups ∧ Readback limits input out groups :=
  Proofs.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer.emit_wire written

end

end Silmaril.Formats.Parquet.RecursiveSchema.Tree.Physical.Writer
