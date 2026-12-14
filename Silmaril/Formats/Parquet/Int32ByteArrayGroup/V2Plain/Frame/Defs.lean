module

public import Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain.Defs

public section

namespace Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain

/-- Header and slot facts implied by a codec-0 page witness. These are
independent of the reader limits and checksum policy. -/
structure FrameFacts {α : Type} (layout : FlatColumn.Layout) (header : Page.Header)
    (slots : List (Option α)) (info : Page.DataV2) : Prop where
  kind : header.kind = .dataV2 info
  plain : info.encoding = 0
  sizes : header.compressedSize = header.uncompressedSize
  repetitions : info.repetitionBytes = 0
  definitions : info.definitionBytes ≤ header.compressedSize
  rows : info.numRows = info.numValues
  length : slots.length = info.numValues
  nulls : slots.countP Option.isNone = info.numNulls
  required : layout = .required → info.definitionBytes = 0 ∧ info.numNulls = 0 ∧ slots.all Option.isSome

end Silmaril.Formats.Parquet.Int32ByteArrayGroup.V2Plain
