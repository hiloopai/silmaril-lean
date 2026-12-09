module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
public import Silmaril.Formats.Arrow.BodyCompression.FrameWork.Defs
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Readback
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Unique
import Silmaril.Proofs.Formats.Arrow.BodyCompression.Complete
import Silmaril.Proofs.Formats.Arrow.BodyCompression.BufferComplete
import Silmaril.Proofs.Formats.Arrow.BodyCompression.BatchComplete
import Silmaril.Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork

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

/-! ## Completeness of the BUFFER/ZSTD buffer stage

Descriptor planning and per-buffer expansion accept every buffer of the
relation with the same plans and logical bytes; the expanded byte trees are
well formed but may differ from the witness's. The ZSTD frame reader's input
guard (the payload length) and window guard (`BufferWire` bounds the window)
follow from the witness, and so do the frame's per-block budgets and the
declared-length check (`decode_complete` and `bytes.len = declared`). The
aggregate expansion budget follows from `BuffersWire.expandedBound`
(`checkExpansion_of_buffersWire`). The buffer-byte and compressed-byte
budgets are reader caps that the relation does not mention: they are
characterized declaratively (`measureBufferBytes_complete`). The
frame-work budgets (`measureFrameWork`: block count, history work and
entropy work) are reader caps too, and are not characterized here. -/

theorem Internal.readLengthPrefix_complete {body : KBytes} {wire : Buffer} {mode : LengthPrefix}
    (wired : mode.Wire body wire) : Internal.readLengthPrefix body wire = .ok mode :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.readLengthPrefix_complete wired

theorem Internal.planBuffers_complete {body : KBytes} {index : Nat} {plans : List BufferPlan}
    (wired : ∀ plan ∈ plans, EncodingWire body plan.wire plan.encoding) :
    Internal.planBuffers body index (plans.map (·.wire)) = .ok plans :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.planBuffers_complete wired

theorem Internal.checkExpansion_of_buffersWire {limits : Limits} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (wire : BuffersWire limits body wires buffers) :
    Internal.checkExpansion limits.expandedBytes (buffers.map (·.plan)) = .ok () :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.checkExpansion_of_buffersWire wire

/-- The wire payload a buffer charges against the compressed-byte budget, as
`measureBufferBytes` computes it: the payload after the length word of a
compressed buffer, and nothing for empty or `-1` passthrough buffers. -/
@[expose] def Internal.wireCharge (plan : BufferPlan) : Nat :=
  match plan.encoding with
  | .zstd _ => (payloadSpan plan.wire).length
  | _ => 0

theorem Internal.measureBufferBytes_complete {limits : Limits} {plans : List BufferPlan}
    (perBuffer : ∀ plan ∈ plans,
      Internal.wireCharge plan + plan.expandedLength ≤ limits.bufferBytes)
    (aggregate : (plans.map Internal.wireCharge).sum ≤ limits.compressedBytes) :
    Internal.measureBufferBytes limits plans = .ok (plans.map Internal.wireCharge).sum :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.measureBufferBytes_complete perBuffer
    aggregate

theorem Internal.expandBuffer_complete {limits : Limits} {body : KBytes}
    {buffer : ExpandedBuffer} (source : body.wf = true)
    (inside : buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len)
    (wire : BufferWire limits body buffer) :
    ∃ out, Internal.expandBuffer limits body buffer.plan = .ok out ∧ out.plan = buffer.plan ∧
      out.bytes.wf = true ∧ out.bytes.toList = buffer.bytes.toList :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.expandBuffer_complete source inside wire

theorem Internal.expandBuffers_complete {limits : Limits} {body : KBytes}
    (source : body.wf = true) {index : Nat} {buffers : List ExpandedBuffer}
    (valid : ∀ buffer ∈ buffers,
      buffer.plan.wire.offset + buffer.plan.wire.length ≤ body.len ∧
      BufferWire limits body buffer) :
    ∃ out, Internal.expandBuffers limits body index (buffers.map (·.plan)) = .ok out ∧
      out.map (·.plan) = buffers.map (·.plan) ∧
      out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
      ∀ buffer ∈ out, buffer.bytes.wf = true :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.expandBuffers_complete source valid

/-- Completeness of `readBuffers` over `BuffersWire`, with the exact logical
buffer outputs. The relation supplies the body well-formedness, the
descriptor layout, every buffer's length word and logical bytes, and the
aggregate expansion budget. The remaining admission premises are reader caps
or representation guards that it does not mention:

* the body-size cap and the descriptor-count cap;
* the declared body length and its 8-byte alignment;
* the `compactSource 32` rope guard;
* the per-buffer and compressed-byte budgets, stated declaratively;
* the frame-work preflight `Internal.measureFrameWork`, the only
  computational premise. Its block-count, history-work and entropy-work
  charges are computed by a scanner over the raw block headers and are not
  characterized declaratively. -/
theorem readBuffers_complete {limits : Limits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (wire : BuffersWire limits body wires buffers)
    (bodyBound : body.len ≤ limits.observation.ipc.bodyBytes)
    (countBound : wires.length ≤ descriptorCap limits)
    (extent : declared = body.len) (aligned : body.len % 8 = 0)
    (compact : Internal.compactSource 32 body = true)
    (perBuffer : ∀ buffer ∈ buffers,
      Internal.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes)
    (compressed : (buffers.map (Internal.wireCharge ·.plan)).sum ≤ limits.compressedBytes)
    (frameWork : ∃ work,
      Internal.measureFrameWork limits body (buffers.map (·.plan)) = .ok work) :
    ∃ out, readBuffers limits declared body wires = .ok out ∧
      out.map (·.plan) = buffers.map (·.plan) ∧
      out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
      ∀ buffer ∈ out, buffer.bytes.wf = true :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.readBuffers_complete wire bodyBound
    countBound extent aligned compact perBuffer compressed frameWork

/-- Completeness of the BUFFER/ZSTD record reader over `BatchWire`. The
reader returns the witness's fields, metadata and typed columns exactly, and
buffers with the same plans and logical bytes. The buffer byte trees are well
formed but may differ from the witness's; the columns are carried across
equal byte contents.

The witness discharges these guards:

* the schema and record metadata size caps, since the schema and metadata
  reads check them (`readSchema_len`, `readMetadata_len`);
* the body cap, the declared length and alignment, and body well-formedness;
* the batch layout and the observation budget;
* descriptor planning, the aggregate expansion budget and every expansion.

The remaining admission premises are guards that `BatchWire` does not
mention:

* the `compactSource 32` rope guard on the schema, record and body bytes;
* the schema-name budget, a computational premise: the name charge that
  `schemaNameBytes` computes, within `limits.schemaNameBytes`;
* the per-buffer and compressed-byte budgets, stated declaratively;
* the frame-work preflight `Internal.measureFrameWork` on the witness's
  plans, a computational premise. -/
theorem readBatch_complete {limits : Limits} {schema record body : KBytes}
    {observed : Observed} (wire : BatchWire limits schema record body observed)
    (compactSchema : Internal.compactSource 32 schema = true)
    (compactRecord : Internal.compactSource 32 record = true)
    (compactBody : Internal.compactSource 32 body = true)
    (names : ∃ charged, schemaNameBytes limits.observation.ipc schema = .ok charged ∧
      charged ≤ limits.schemaNameBytes)
    (perBuffer : ∀ buffer ∈ observed.buffers,
      Internal.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes)
    (compressed : (observed.buffers.map (Internal.wireCharge ·.plan)).sum ≤
      limits.compressedBytes)
    (frameWork : ∃ work,
      Internal.measureFrameWork limits body (observed.buffers.map (·.plan)) = .ok work) :
    ∃ out, readBatch limits schema record body = .ok out ∧ out.fields = observed.fields ∧
      out.metadata = observed.metadata ∧
      out.buffers.map (·.plan) = observed.buffers.map (·.plan) ∧
      out.buffers.map (·.bytes.toList) = observed.buffers.map (·.bytes.toList) ∧
      out.columns = observed.columns :=
  Proofs.Formats.Arrow.BodyCompression.BatchComplete.readBatch_complete wire compactSchema
    compactRecord compactBody names perBuffer compressed frameWork

/-- For a record of the relation, the computed schema-name admission is the
declarative bound on the total UTF-8 size of the field names. -/
theorem BatchWire.names_iff {limits : Limits} {schema record body : KBytes}
    {observed : Observed} (wire : BatchWire limits schema record body observed) :
    (∃ charged, schemaNameBytes limits.observation.ipc schema = .ok charged ∧
        charged ≤ limits.schemaNameBytes) ↔
      (observed.fields.map (·.name.utf8ByteSize)).sum ≤ limits.schemaNameBytes :=
  Proofs.Formats.Arrow.BodyCompression.BatchComplete.names_iff wire

/-- `readBatch_complete` with the declarative schema-name bound. -/
theorem readBatch_complete_of_names {limits : Limits} {schema record body : KBytes}
    {observed : Observed} (wire : BatchWire limits schema record body observed)
    (compactSchema : Internal.compactSource 32 schema = true)
    (compactRecord : Internal.compactSource 32 record = true)
    (compactBody : Internal.compactSource 32 body = true)
    (names : (observed.fields.map (·.name.utf8ByteSize)).sum ≤ limits.schemaNameBytes)
    (perBuffer : ∀ buffer ∈ observed.buffers,
      Internal.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes)
    (compressed : (observed.buffers.map (Internal.wireCharge ·.plan)).sum ≤
      limits.compressedBytes)
    (frameWork : ∃ work,
      Internal.measureFrameWork limits body (observed.buffers.map (·.plan)) = .ok work) :
    ∃ out, readBatch limits schema record body = .ok out ∧ out.fields = observed.fields ∧
      out.metadata = observed.metadata ∧
      out.buffers.map (·.plan) = observed.buffers.map (·.plan) ∧
      out.buffers.map (·.bytes.toList) = observed.buffers.map (·.bytes.toList) ∧
      out.columns = observed.columns :=
  readBatch_complete wire compactSchema compactRecord compactBody (wire.names_iff.2 names)
    perBuffer compressed frameWork

/-- A record of the relation carries its descriptor-list relation. -/
theorem BatchWire.buffersWire {limits : Limits} {schema record body : KBytes}
    {observed : Observed} (wire : BatchWire limits schema record body observed) :
    BuffersWire limits body observed.metadata.batch.buffers observed.buffers :=
  ⟨wire.bodySource, wire.layout.2.2.2, wire.descriptorsExact, wire.exact, wire.expandedBound⟩

/-- `readBuffers_complete` with the declarative frame-work admission: every
frame-work charge of the plans fits. -/
theorem readBuffers_complete_of_charge {limits : Limits} {declared : Nat} {body : KBytes}
    {wires : List Buffer} {buffers : List ExpandedBuffer}
    (wire : BuffersWire limits body wires buffers)
    (bodyBound : body.len ≤ limits.observation.ipc.bodyBytes)
    (countBound : wires.length ≤ descriptorCap limits)
    (extent : declared = body.len) (aligned : body.len % 8 = 0)
    (compact : Internal.compactSource 32 body = true)
    (perBuffer : ∀ buffer ∈ buffers,
      Internal.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes)
    (compressed : (buffers.map (Internal.wireCharge ·.plan)).sum ≤ limits.compressedBytes)
    (charge : ∀ work, PlansCharge limits body (buffers.map (·.plan)) {} work →
      work.Fits limits) :
    ∃ out, readBuffers limits declared body wires = .ok out ∧
      out.map (·.plan) = buffers.map (·.plan) ∧
      out.map (·.bytes.toList) = buffers.map (·.bytes.toList) ∧
      ∀ buffer ∈ out, buffer.bytes.wf = true :=
  readBuffers_complete wire bodyBound countBound extent aligned compact perBuffer compressed
    ((Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork.frameWork_iff wire).2 charge)

/-- `readBatch_complete_of_names` with the declarative frame-work admission. -/
theorem readBatch_complete_of_charge {limits : Limits} {schema record body : KBytes}
    {observed : Observed} (wire : BatchWire limits schema record body observed)
    (compactSchema : Internal.compactSource 32 schema = true)
    (compactRecord : Internal.compactSource 32 record = true)
    (compactBody : Internal.compactSource 32 body = true)
    (names : (observed.fields.map (·.name.utf8ByteSize)).sum ≤ limits.schemaNameBytes)
    (perBuffer : ∀ buffer ∈ observed.buffers,
      Internal.wireCharge buffer.plan + buffer.bytes.len ≤ limits.bufferBytes)
    (compressed : (observed.buffers.map (Internal.wireCharge ·.plan)).sum ≤
      limits.compressedBytes)
    (charge : ∀ work, PlansCharge limits body (observed.buffers.map (·.plan)) {} work →
      work.Fits limits) :
    ∃ out, readBatch limits schema record body = .ok out ∧ out.fields = observed.fields ∧
      out.metadata = observed.metadata ∧
      out.buffers.map (·.plan) = observed.buffers.map (·.plan) ∧
      out.buffers.map (·.bytes.toList) = observed.buffers.map (·.bytes.toList) ∧
      out.columns = observed.columns :=
  readBatch_complete_of_names wire compactSchema compactRecord compactBody names perBuffer
    compressed ((Proofs.Formats.Arrow.BodyCompression.MeasureFrameWork.frameWork_iff
      wire.buffersWire).2 charge)

/-- The plans of a descriptor list of the relation are the ones the planner
computes from its descriptors. -/
theorem BuffersWire.plans_of_planBuffers {limits : Limits} {body : KBytes} {wires : List Buffer}
    {buffers : List ExpandedBuffer} (wire : BuffersWire limits body wires buffers)
    {plans : List BufferPlan} (planned : Internal.planBuffers body 0 wires = .ok plans) :
    buffers.map (·.plan) = plans :=
  Proofs.Formats.Arrow.BodyCompression.BufferComplete.plans_of_planBuffers wire planned

end Silmaril.Formats.Arrow.BodyCompression
