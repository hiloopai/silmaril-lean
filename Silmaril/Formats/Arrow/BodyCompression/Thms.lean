module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Readback
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Unique
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Complete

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

theorem Internal.readColumnsUsing_sound {Buffer : Type} {bytes : Buffer → KBytes}
    {fields : List Field} {nodes : List FieldNode} {buffers : List Buffer}
    {columns : List Column} {index : Nat}
    (success : Internal.readColumnsUsing bytes index fields nodes buffers = .ok columns) :
    ColumnsWireUsing bytes fields nodes buffers columns :=
  Proofs.Formats.Arrow.BodyCompression.readColumnsUsing_sound success

/-- The compressed column observation preserves field count and row positions. -/
theorem ColumnsWireUsing.shape {Buffer : Type} {bytes : Buffer → KBytes}
    {fields : List Field} {nodes : List FieldNode} {buffers : List Buffer}
    {columns : List Column} {rows : Nat}
    (wire : ColumnsWireUsing bytes fields nodes buffers columns)
    (lengths : ∀ pair ∈ fields.zip nodes, pair.2.length = rows) :
    columns.length = fields.length ∧ ∀ column ∈ columns, column.length = rows :=
  Proofs.Formats.Arrow.BodyCompression.columns_shape wire lengths

theorem Internal.expandPrepared_sound {limits : Limits} {body : KBytes} {wires : List Buffer}
    {prepared : Internal.Prepared} {buffers : List ExpandedBuffer}
    (source : body.wf = true) (layout : BuffersFit body.len 0 wires)
    (preparedOk : Internal.prepareBuffers limits body wires = .ok prepared)
    (buffersOk : Internal.expandBuffers limits body 0 prepared.plans = .ok buffers) :
    BuffersWire limits body wires buffers ∧
      (buffers.map (·.bytes.len)).sum = (prepared.plans.map BufferPlan.expandedLength).sum :=
  Proofs.Formats.Arrow.BodyCompression.expandPrepared_sound source layout preparedOk buffersOk

theorem BuffersWire.buffer_at {limits : Limits} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (checked : BuffersWire limits body wires buffers)
    {index : Nat} {wire : Buffer} (selected : wires[index]? = some wire) :
    ∃ buffer, buffers[index]? = some buffer ∧ buffer.plan.wire = wire ∧
      BufferWire limits body buffer ∧
      (body.slice wire.offset wire.length).toList = (body.toList.drop wire.offset).take wire.length :=
  Proofs.Formats.Arrow.BodyCompression.buffers_buffer_at checked selected

/-- A body accepted by the standalone expander retains the physical
descriptor vector and exact logical buffer interpretation. -/
theorem readBuffers_sound {limits : Limits} {declared : Nat} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (success : readBuffers limits declared body wires = .ok buffers) :
    BuffersWire limits body wires buffers :=
  Proofs.Formats.Arrow.BodyCompression.readBuffers_sound success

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

/-- For one body and descriptor, a BUFFER/ZSTD expanded buffer is determined:
its plan (empty, `-1` passthrough, or announced decompressed size) and, by
contents, its logical bytes. A Zstd payload is one dictionary-free Huffman
frame bounded by `zstdLimits`, determinate by
`CheckedFrame.Huffman.FrameWire.unique`. -/
theorem BufferWire.unique {limits : Limits} {body : KBytes} {buffer buffer' : ExpandedBuffer}
    (wire : BufferWire limits body buffer) (wire' : BufferWire limits body buffer')
    (descriptor : buffer.plan.wire = buffer'.plan.wire) :
    buffer.plan = buffer'.plan ∧ buffer.bytes.toList = buffer'.bytes.toList :=
  Proofs.Formats.Arrow.BodyCompression.Unique.bufferWire_unique wire wire' descriptor

/-- Lists of expanded buffers over one body, with the same descriptors in
order, have the same plans and byte contents. -/
theorem BufferWire.list_unique {limits : Limits} {body : KBytes}
    {buffers buffers' : List ExpandedBuffer}
    (descriptors : buffers.map (·.plan.wire) = buffers'.map (·.plan.wire))
    (wire : ∀ buffer ∈ buffers, BufferWire limits body buffer)
    (wire' : ∀ buffer ∈ buffers', BufferWire limits body buffer) :
    buffers.map (·.plan) = buffers'.map (·.plan) ∧
      buffers.map (·.bytes.toList) = buffers'.map (·.bytes.toList) :=
  Proofs.Formats.Arrow.BodyCompression.Unique.buffers_unique descriptors wire wire'

/-- For one body and descriptor list, the expanded buffers have the same plans
and byte contents, in order. -/
theorem BuffersWire.unique {limits : Limits} {body : KBytes} {wires : List Buffer}
    {buffers buffers' : List ExpandedBuffer} (wire : BuffersWire limits body wires buffers)
    (wire' : BuffersWire limits body wires buffers') :
    buffers.map (·.plan) = buffers'.map (·.plan) ∧
      buffers.map (·.bytes.toList) = buffers'.map (·.bytes.toList) :=
  Proofs.Formats.Arrow.BodyCompression.Unique.buffers_unique
    (wire.descriptors.trans wire'.descriptors.symm) wire.exact wire'.exact

/-- The typed column reader is complete for `ColumnsWireUsing`, for any
buffer type and projection. -/
theorem Internal.readColumnsUsing_complete {Buffer : Type} {bytes : Buffer → KBytes}
    {fields : List Field} {nodes : List FieldNode} {buffers : List Buffer}
    {columns : List Column} (index : Nat)
    (wire : ColumnsWireUsing bytes fields nodes buffers columns) :
    Internal.readColumnsUsing bytes index fields nodes buffers = .ok columns :=
  Proofs.Formats.Arrow.BodyCompression.Complete.readColumnsUsing_complete index wire

end Silmaril.Formats.Arrow.BodyCompression
