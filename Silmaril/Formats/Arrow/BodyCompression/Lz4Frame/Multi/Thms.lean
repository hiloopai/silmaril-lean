module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.Readback

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi

/-- The original descriptor layout and exact logical bytes share one quota. -/
theorem readBody_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (success : readBody limits declared body wires = .ok buffers) :
    BodyWire limits declared body wires buffers :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.readBody_sound success

/-- The original and expanded slices are selected by the same descriptor ordinal. -/
theorem BodyWire.buffer_at {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (checked : BodyWire limits declared body wires buffers)
    {index : Nat} {wire : Buffer} (selected : wires[index]? = some wire) :
    ∃ buffer, buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits.body body buffer ∧
      let physical := body.slice wire.offset wire.length
      physical.len = wire.length ∧ physical.toList = (body.toList.drop wire.offset).take wire.length :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Multi.buffer_at checked selected

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi
