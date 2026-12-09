module

public import Silmaril.Formats.Feather.V2.Zstd.Complete.Defs
import Silmaril.Proofs.Formats.Feather.V2.ZstdComplete

/-! # Completeness of the Feather V2 BUFFER/ZSTD reader

Every whole-file witness is read with exactly its table, under the schema
guards (`SchemaAdmitted`) and the guards of every record witness
(`RecordAdmitted`). The relation does not mention these guards, and it does
not mention reader success. -/

public section

namespace Silmaril.Formats.Feather.V2.Zstd

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

/-- One record of the relation is read with the same rows. -/
theorem readRecord_complete {limits : Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (schema : SchemaAdmitted limits input schemaSize)
    (record : RecordWire limits input schemaSize fields block rows)
    (admitted : RecordAdmitted limits input block record.metadataSize record.observed) :
    readRecord limits input schemaSize fields block = .ok rows :=
  Proofs.Formats.Feather.V2.ZstdComplete.readRecord_complete schema record admitted

/-- Completeness of the BUFFER/ZSTD file reader. Every witness of the relation
is read with exactly its table, under the schema guards and the guards of
every record witness of every footer block.

The index, the footer, the record framing and every check of the record
reader beyond those guards follow from the witness. -/
theorem readFile_complete {limits : Limits} {input : KBytes} {table : AbstractTable}
    (wire : WholeWire limits input table)
    (schema : SchemaAdmitted limits input wire.schema.size)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows
      (record : RecordWire limits input wire.schema.size wire.footer.fields block rows),
      RecordAdmitted limits input block record.metadataSize record.observed) :
    readFile limits input = .ok table :=
  Proofs.Formats.Feather.V2.ZstdComplete.readFile_complete wire schema admitted

/-- For any record witness, the computed schema admission is the declarative
bound over the file's fields. -/
theorem schemaAdmitted_iff {limits : Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (record : RecordWire limits input schemaSize fields block rows) :
    SchemaAdmitted limits input schemaSize ↔ SchemaFits limits input schemaSize fields :=
  Proofs.Formats.Feather.V2.ZstdComplete.schemaAdmitted_iff record

/-- `readFile_complete` with the declarative schema guards over the footer
fields. A file without records needs no schema guard, since its reader never
reads the Schema bytes. Taking `SchemaFits` anyway keeps the statement
uniform. -/
theorem readFile_complete_of_fits {limits : Limits} {input : KBytes} {table : AbstractTable}
    (wire : WholeWire limits input table)
    (schema : SchemaFits limits input wire.schema.size wire.footer.fields)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows
      (record : RecordWire limits input wire.schema.size wire.footer.fields block rows),
      RecordAdmitted limits input block record.metadataSize record.observed) :
    readFile limits input = .ok table :=
  Proofs.Formats.Feather.V2.ZstdComplete.readFile_complete_of_fits wire schema admitted

/-- For any record witness, the computed record admission is the declarative
one with the frame-work fit. -/
theorem recordAdmitted_iff {limits : Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row}
    (record : RecordWire limits input schemaSize fields block rows) :
    RecordAdmitted limits input block record.metadataSize record.observed ↔
      RecordFits limits input block record.metadataSize record.observed :=
  Proofs.Formats.Feather.V2.ZstdComplete.recordAdmitted_iff record

/-- Whole-file completeness with every admission premise declarative. -/
theorem readFile_complete_of_charge {limits : Limits} {input : KBytes} {table : AbstractTable}
    (wire : WholeWire limits input table)
    (schema : SchemaFits limits input wire.schema.size wire.footer.fields)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows
      (record : RecordWire limits input wire.schema.size wire.footer.fields block rows),
      RecordFits limits input block record.metadataSize record.observed) :
    readFile limits input = .ok table :=
  Proofs.Formats.Feather.V2.ZstdComplete.readFile_complete_of_charge wire schema admitted

end Silmaril.Formats.Feather.V2.Zstd
