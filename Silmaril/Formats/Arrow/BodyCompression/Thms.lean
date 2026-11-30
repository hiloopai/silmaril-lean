module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Readback

public section

namespace Silmaril.Formats.Arrow.BodyCompression

theorem Internal.readLengthPrefix_sound {body : KBytes} {wire : Buffer} {length : LengthPrefix}
    (success : Internal.readLengthPrefix body wire = .ok length) : length.Wire body wire :=
  Proofs.Formats.Arrow.BodyCompression.readLengthPrefix_sound success

theorem Internal.pack_sound (bytes : List UInt8) :
    (Internal.pack bytes).wf = true ∧ (Internal.pack bytes).toList = bytes :=
  Proofs.Formats.Arrow.BodyCompression.pack_sound bytes

/-- The preflight envelope reads exactly a bounded prefix of the decoded span. -/
theorem framePrefix_exact (body : KBytes) (wire : Buffer) (source : body.wf = true)
    (extent : (payloadSpan wire).offset + (payloadSpan wire).length ≤ body.len) :
    Internal.framePrefix body wire = (payload body wire).toList.take (Internal.frameHeaderLength body wire) :=
  Proofs.Formats.Arrow.BodyCompression.framePrefix_exact body wire source extent

/-- The stream reader can share checked preflight and materialization with the
standalone reader after framing the record and opening the same schema. -/
theorem Internal.decodePrepared_sound {limits : Limits} {fields : List Field}
    {metadata : Metadata} {schema record body : KBytes} {prepared : Internal.Prepared} {observed : Observed}
    (schemaOk : readSchema limits.observation.ipc schema = .ok fields)
    (metadataOk : readMetadata limits.observation.ipc fields record = .ok metadata)
    (cap : body.len ≤ limits.observation.ipc.bodyBytes)
    (preparedOk : Internal.prepare limits fields metadata body = .ok prepared)
    (decoded : Internal.decodePrepared limits fields metadata body prepared = .ok observed) :
    BatchWire limits schema record body observed ∧ observed.fields = fields ∧
    observed.metadata = metadata ∧
    (observed.buffers.map (·.bytes.len)).sum = (prepared.plans.map BufferPlan.expandedLength).sum :=
  Proofs.Formats.Arrow.BodyCompression.decodePrepared_sound schemaOk metadataOk cap preparedOk decoded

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
