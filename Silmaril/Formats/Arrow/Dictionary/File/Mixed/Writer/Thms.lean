module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.Dictionary.File.Mixed.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer

open Stream.Mixed.Utf8 (Batch)
open Stream.Mixed.Utf8.Writer (RecordColumn originalPhysical)

/-- The checked footer descriptors and extents agree with the serialized
layout. The file contains exactly the supplied schema, bases and records. -/
theorem emit_readback {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) : Internal.Readback limits input wire :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Writer.emit_readback written

/-- The public reader recovers the original physical columns and their typed
interpretation. Every indexed read agrees with the sequential observation. -/
theorem emit_roundtrip {limits : Limits} {input : Input} {wire : KBytes}
    (written : emit limits input = .ok wire) :
    ∃ (index : Index limits wire) (batches : List Batch),
      readIndex limits wire = .ok index ∧ index.footer.fields = input.fields ∧ index.bases = input.bases ∧
      reference input = some batches ∧
      batches.map (List.map originalPhysical) =
        input.records.map (List.map (Arrow.Writer.ColumnValues.observe ∘ RecordColumn.physical)) ∧
      index.observe = ⟨batches, none⟩ ∧ ∀ n, index.readBatchAt n = .ok batches[n]? :=
  Proofs.Formats.Arrow.Dictionary.File.Mixed.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Writer
