module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.Readback

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer

/-- Successful body emission preserves the physical layout, resource measurements,
length-prefix modes, block counts and ordered logical buffers. -/
theorem emitBody_readback {limits : Multi.Limits} {sources : List ByteArray} {body : EncodedBody}
    (written : emitBody limits sources = .ok body) : Readback limits 0 sources body :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.emitBody_readback written

/-- Exact descriptor slices with zero padding between them. -/
theorem Readback.packed_wire {limits : Multi.Limits} {reserved : Nat} {sources : List ByteArray}
    {body : EncodedBody} (checked : Readback limits reserved sources body) :
    ∃ pieces : List KBytes,
      Arrow.Writer.PackedWire body.bytes.toList 0 pieces body.descriptors ∧
      body.bytes.toList =
        pieces.flatMap (fun piece => piece.toList ++ List.replicate (Arrow.Writer.padding piece.len) 0) :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.packed_wire checked

/-- The public counted reader certifies each original extent and restores
the caller's exact logical buffers in descriptor order. -/
theorem Readback.decoded_wire {limits : Multi.Limits} {reserved : Nat} {sources : List ByteArray}
    {body : EncodedBody} (checked : Readback limits reserved sources body) :
    ∃ buffers,
      Multi.readBody limits body.bytes.len body.bytes body.descriptors = .ok buffers ∧
      Multi.BodyWire limits body.bytes.len body.bytes body.descriptors buffers ∧
      buffers.map (·.bytes.toList) = sources.map (fun source => source.data.toList) :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.decoded_wire checked

/-- Reading the emitted record metadata and expanding its original body restores
the ordered signed Int32 and UTF-8 observations, including nulls. -/
theorem emitRecord_readback {limits : Multi.Limits} {observation : ObservationLimits}
    {input : Arrow.Writer.BatchInput} {record : Record}
    (written : emitRecord limits observation input = .ok record) :
    RecordReadback limits observation input record :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer.emitRecord_readback written

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Writer
