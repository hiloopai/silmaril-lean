module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Lz4Frame.Readback

public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame

theorem Internal.prepare_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {plans : List Plan} (success : Internal.prepare limits declared body wires = .ok plans) :
    PreparedWire limits declared body wires plans :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.prepare_sound success

/-- Successful expansion preserves the ordered physical layout, accounts for
the byte budgets, and relates every logical output to its original wire. -/
theorem readBody_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (success : readBody limits declared body wires = .ok buffers) :
    BodyWire limits declared body wires buffers :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.readBody_sound success

/-- Select the original physical descriptor and the exact validated logical
output by the same ordinal. The physical view includes the length word. -/
theorem BodyWire.buffer_at {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List Expanded} (checked : BodyWire limits declared body wires buffers)
    {index : Nat} {wire : Buffer} (selected : wires[index]? = some wire) :
    ∃ buffer, buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits body buffer ∧
      let physical := body.slice wire.offset wire.length
      physical.len = wire.length ∧ physical.toList = (body.toList.drop wire.offset).take wire.length :=
  Proofs.Formats.Arrow.BodyCompression.Lz4Frame.buffer_at checked selected

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame
