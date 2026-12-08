module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Defs
public import Silmaril.Formats.Feather.V2.Zstd.Complete.Defs

/-! # Completeness contracts for checked record codecs

A checked record codec is *complete on* an admission predicate when its
reader accepts every record witness of its record codec that the predicate
admits, with exactly the witness's rows. The predicate collects the reader
guards that the record witness does not carry. It is codec-local: it may
depend on the input, the schema size, the fields, the block and the rows.

Completeness of `readFileWith` over a collection (`Complete.Thms`) takes
three things for each entry:

* completeness on the caller's admission predicate, for well-formed input and
  blocks inside it (the file layout supplies both);
* `RecordCodec.Named`: the witness's slot is the one the record's own
  `compression` slot names. The reader dispatches on that slot, and the
  relation's slot is part of the witness. Naming is what makes the two
  agree.
* the admission of every record of the file under the entry the slot
  selects.

Decoder selection needs no extra contract. Both the reader and the relation
take the first entry for an id (`lookup_map`). Soundness alone is never
assumed to give success.

The built-in entries are complete on these predicates:

* `lz4Admitted`: the record-body rope guard;
* `zstdAdmitted`: the schema and record guards of `Zstd.Complete.Defs`.

Uncompressed records go through the reader's plain branch and need no
admission. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

/-- An admission predicate on one record: input, schema size, fields, block
and rows. -/
abbrev RecordAdmission := KBytes → Nat → List Field → FileBlock → List Row → Prop

/-- The reader accepts every admitted record witness, with exactly its rows.
The input is well formed and the block lies inside it: `readFileWith` only
calls an entry on footer blocks, whose extent the file layout guarantees. -/
def CheckedRecordCodec.CompleteOn (checked : CheckedRecordCodec) (admitted : RecordAdmission) :
    Prop :=
  ∀ input schemaSize fields block rows, input.wf = true →
    block.offset + block.metadataLength + block.bodyLength ≤ input.len →
    checked.record.Wire input schemaSize fields block rows →
    admitted input schemaSize fields block rows →
    checked.read input schemaSize fields block = .ok rows

/-- The LZ4_FRAME reader's guard: the record body passes the rope guard. -/
def lz4Admitted : RecordAdmission := fun input _ _ block _ =>
  BodyCompression.Internal.compactSource 32
    (input.slice (block.offset + block.metadataLength) block.bodyLength) = true

/-- The ZSTD reader's guards, for every record witness. -/
def zstdAdmitted (limits : Limits) : RecordAdmission := fun input schemaSize fields block rows =>
  ∀ record : Zstd.RecordWire limits.zstdBatch input schemaSize fields block rows,
    Zstd.SchemaAdmitted limits.zstdBatch input schemaSize ∧
      Zstd.RecordAdmitted limits.zstdBatch input block record.metadataSize record.observed

/-- The ZSTD guards with the declarative schema-name bound, for every record
witness. Equivalent to `zstdAdmitted` (`zstdAdmitted_iff`). -/
def zstdFitted (limits : Limits) : RecordAdmission := fun input schemaSize fields block rows =>
  ∀ record : Zstd.RecordWire limits.zstdBatch input schemaSize fields block rows,
    Zstd.SchemaFits limits.zstdBatch input schemaSize fields ∧
      Zstd.RecordAdmitted limits.zstdBatch input block record.metadataSize record.observed

/-- The ZSTD guards with every premise declarative, for every record
witness: the schema guards of `SchemaFits` and the record guards of
`RecordFits`. Equivalent to `zstdAdmitted` (`zstdAdmitted_iff_charged`). -/
def zstdCharged (limits : Limits) : RecordAdmission := fun input schemaSize fields block rows =>
  ∀ record : Zstd.RecordWire limits.zstdBatch input schemaSize fields block rows,
    Zstd.SchemaFits limits.zstdBatch input schemaSize fields ∧
      Zstd.RecordFits limits.zstdBatch input block record.metadataSize record.observed

/-- The admission of each default entry. -/
def standardAdmitted (limits : Limits) (checked : CheckedRecordCodec) : RecordAdmission :=
  if checked.record.codec = 0 then lz4Admitted else zstdAdmitted limits

end Silmaril.Formats.Feather.V2.Mixed
