module

public import Silmaril.Formats.Feather.V2.Zstd.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Thms
public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs

/-! # Admission guards of the Feather V2 BUFFER/ZSTD reader

`Zstd.WholeWire` does not mention these reader guards. Reader completeness
(`Complete.Thms`) takes them as explicit premises.

The schema guards concern the Schema message at offset 16, and they are
independent of the records:

* the `compactSource 32` rope guard on the schema bytes;
* the schema-name budget: the charge that `schemaNameBytes` computes,
  within `limits.schemaNameBytes`. `SchemaFits` states it declaratively, as
  the total UTF-8 size of the field names, and is equivalent for every file
  with a record.

The record guards hold for each record witness:

* the rope guard on the record metadata and record body bytes;
* the per-buffer and compressed-byte budgets, stated declaratively;
* the frame-work preflight `measureFrameWork` on the record's plans. This is
  a computational premise.

`SchemaFits` and `RecordFits` state all of these declaratively, and are
equivalent to the computed forms for every record witness. With them the
remaining admission premises are exactly:

* representation guards: the `compactSource 32` rope guard on the schema
  bytes, on each record's metadata bytes and on each record's body bytes.
  These are conditions on the `KBytes` tree, not on the bytes;
* arithmetic limits:
  * the total UTF-8 size of the field names within `schemaNameBytes`;
  * each buffer's wire payload plus expanded length within `bufferBytes`;
  * each record's total wire payload within `compressedBytes`;
  * each record's frame-work charge (`PlansCharge`: block count, history
    work, entropy work) within its three budgets. That charge is a formula of
    the block headers. It bounds preflight work, not decoder work.

The wire witnesses themselves still contain parse relations stated as
reader equations:

* in `WholeWire`: `readFileFooter`, `readFooterSpan`, `readEnvelope` and the
  Schema message read of `SchemaWire`;
* in `RecordWire`: `readEnvelope`;
* in `BodyCompression.BatchWire`: `readSchema`, `readMetadata` and
  `Body.checkBudget`.

They are part of the relation's design, not admission premises.

All other reader checks follow from the witness:

* the index and footer;
* the record framing (envelope, metadata length, body extent) and the field
  check;
* the metadata size caps, the body cap, the declared body length and
  alignment, the batch layout and the observation budget;
* every buffer expansion, including the frame input and window guards. -/

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Zstd

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader
open Silmaril.Formats.Arrow.BodyCompression (Observed)

/-- The schema guards of the reader, on the Schema message at offset 16. -/
structure SchemaAdmitted (limits : Limits) (input : KBytes) (schemaSize : Nat) : Prop where
  compact : BodyCompression.Internal.compactSource 32 (input.slice 16 schemaSize) = true
  names : ∃ charged,
    BodyCompression.schemaNameBytes limits.observation.ipc (input.slice 16 schemaSize) =
      .ok charged ∧ charged ≤ limits.schemaNameBytes

/-- The schema guards stated declaratively over the field list: the schema
rope guard, and the total UTF-8 size of the field names within
`limits.schemaNameBytes`. For any record witness, this is exactly
`SchemaAdmitted` (`schemaAdmitted_iff`). -/
structure SchemaFits (limits : Limits) (input : KBytes) (schemaSize : Nat) (fields : List Field) :
    Prop where
  compact : BodyCompression.Internal.compactSource 32 (input.slice 16 schemaSize) = true
  names : (fields.map (·.name.utf8ByteSize)).sum ≤ limits.schemaNameBytes

/-- The guards of the reader on one record, given the record's metadata size
and observation. -/
structure RecordAdmitted (limits : Limits) (input : KBytes) (block : FileBlock)
    (metadataSize : Nat) (observed : Observed) : Prop where
  compactRecord :
    BodyCompression.Internal.compactSource 32 (input.slice (block.offset + 8) metadataSize) = true
  compactBody : BodyCompression.Internal.compactSource 32
    (input.slice (block.offset + block.metadataLength) block.bodyLength) = true
  perBuffer : ∀ buffer ∈ observed.buffers,
    BodyCompression.Internal.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes
  compressed : (observed.buffers.map (BodyCompression.Internal.wireCharge ·.plan)).sum ≤
    limits.compressedBytes
  frameWork : ∃ work, BodyCompression.Internal.measureFrameWork limits
    (input.slice (block.offset + block.metadataLength) block.bodyLength)
    (observed.buffers.map (·.plan)) = .ok work

/-- The record guards with the declarative frame-work fit: every
frame-work charge of the record's plans (`PlansCharge`, accumulated over its
ZSTD frames in plan order) fits the limits. For any record witness this is
exactly `RecordAdmitted` (`recordAdmitted_iff`). The charge bounds preflight
work by a formula of the block headers. It does not measure decoder work. -/
structure RecordFits (limits : Limits) (input : KBytes) (block : FileBlock)
    (metadataSize : Nat) (observed : Observed) : Prop where
  compactRecord :
    BodyCompression.Internal.compactSource 32 (input.slice (block.offset + 8) metadataSize) = true
  compactBody : BodyCompression.Internal.compactSource 32
    (input.slice (block.offset + block.metadataLength) block.bodyLength) = true
  perBuffer : ∀ buffer ∈ observed.buffers,
    BodyCompression.Internal.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes
  compressed : (observed.buffers.map (BodyCompression.Internal.wireCharge ·.plan)).sum ≤
    limits.compressedBytes
  frameWork : ∀ work, BodyCompression.PlansCharge limits
    (input.slice (block.offset + block.metadataLength) block.bodyLength)
    (observed.buffers.map (·.plan)) {} work → work.Fits limits

end Silmaril.Formats.Feather.V2.Zstd
