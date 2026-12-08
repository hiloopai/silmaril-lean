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

end Silmaril.Formats.Feather.V2.Zstd
