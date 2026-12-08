module

public import Silmaril.Formats.Feather.V2.Zstd.Defs
public import Silmaril.Formats.Arrow.BodyCompression.Thms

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

end Silmaril.Formats.Feather.V2.Zstd
