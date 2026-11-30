module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Readback

public section

namespace Silmaril.Formats.Arrow.BodyCompression

/-- The preflight envelope reads exactly a bounded prefix of the decoded span. -/
theorem framePrefix_exact (body : KBytes) (wire : Buffer) (source : body.wf = true)
    (extent : (payloadSpan wire).offset + (payloadSpan wire).length ≤ body.len) :
    Internal.framePrefix body wire = (payload body wire).toList.take (Internal.frameHeaderLength body wire) :=
  Proofs.Formats.Arrow.BodyCompression.framePrefix_exact body wire source extent

/-- Success retains the checked metadata and consumes its descriptors once in
wire order. All returned lengths fit the aggregate cap and all columns have
the existing Int32 or Utf8 interpretation of their assigned expanded bytes. -/
theorem readBatch_sound {limits : Limits} {schema record body : KBytes} {observed : Observed}
    (success : readBatch limits schema record body = .ok observed) :
    BatchWire limits schema record body observed :=
  Proofs.Formats.Arrow.BodyCompression.readBatch_sound success

/-- Each original descriptor position selects one exact expanded buffer and
still identifies its full original byte interval, including its prefix. -/
theorem BatchWire.buffer_at {limits : Limits} {schema record body : KBytes}
    {observed : Observed} (batch : BatchWire limits schema record body observed)
    {index : Nat} {wire : Buffer} (atIndex : observed.metadata.batch.buffers[index]? = some wire) :
    ∃ buffer, observed.buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits body buffer ∧
      let raw := body.slice wire.offset wire.length
      raw.len = wire.length ∧ raw.toList = (body.toList.drop wire.offset).take wire.length :=
  Proofs.Formats.Arrow.BodyCompression.buffer_at batch atIndex

end Silmaril.Formats.Arrow.BodyCompression
