module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer.RoundTrip
import Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer.ThreeRow

public section

namespace Silmaril.Formats.Arrow.TimestampStream.Writer

/-- The direct Schema serializer succeeds exactly on the supported timezone
profile and configured metadata/field budgets, returning the standard envelope
followed by the custom one-field TIMESTAMP schema metadata. -/
theorem serializeSchema_of_supported {limits : Limits} {binding : TimestampBatch.Binding}
    (htz : binding.metadata.timezone = none ∨ binding.metadata.timezone = some "UTC")
    (hfields : 0 < limits.fields)
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes) :
    Internal.serializeSchema limits binding =
      .ok (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) :=
  Proofs.Formats.Arrow.TimestampStream.Writer.serializeSchema_of_supported htz hfields hsize hbudget

/-- The preflight size equals the actual padded Schema metadata extent. -/
theorem schemaMetadata_size (binding : TimestampBatch.Binding) :
    (Internal.schemaMetadata binding).len = Internal.schemaSize binding :=
  Proofs.Formats.Arrow.TimestampStream.Writer.schemaMetadata_size binding

/-- The Schema frame reads back to the exact descriptor and consumes the full frame. -/
theorem readSchema_of_reader {limits : Limits} {binding : TimestampBatch.Binding}
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes)
    (hread : SchemaReader.readMessage limits
      ((StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).slice 8
        (Internal.schemaSize binding)) =
        .ok ⟨.little,
          [⟨binding.name, binding.nullable,
            .timestamp
              (match binding.metadata.unit with
              | .second => .second
              | .millisecond => .millisecond
              | .microsecond => .microsecond
              | .nanosecond => .nanosecond)
              binding.metadata.timezone⟩]⟩) :
    TimestampStream.readSchema limits
      (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) =
      .ok ⟨binding,
        (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).len⟩ :=
  Proofs.Formats.Arrow.TimestampStream.Writer.readSchema_of_reader hsize hbudget hread

/-- Supported direct Schema serialization plus an independently checked
canonical Schema-reader result suffices for the existing `emitSchema` gate.
This theorem does not assume `emitSchema` success and leaves the concrete
schema-reader admission as a separate reusable obligation. -/
theorem emitSchema_of_supported_of_reader {limits : Limits} {binding : TimestampBatch.Binding}
    (htz : binding.metadata.timezone = none ∨ binding.metadata.timezone = some "UTC")
    (hfields : 0 < limits.fields)
    (hsize : Internal.schemaSize binding < 2^31)
    (hbudget : Internal.schemaSize binding ≤ limits.metadataBytes)
    (hread : SchemaReader.readMessage limits
      ((StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding).slice 8
        (Internal.schemaSize binding)) =
        .ok ⟨.little,
          [⟨binding.name, binding.nullable,
            .timestamp
              (match binding.metadata.unit with
              | .second => .second
              | .millisecond => .millisecond
              | .microsecond => .microsecond
              | .nanosecond => .nanosecond)
              binding.metadata.timezone⟩]⟩) :
    emitSchema limits binding =
      .ok (StreamWriter.envelopeBytes (Internal.schemaSize binding) ++ Internal.schemaMetadata binding) :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emitSchema_of_supported_of_reader
    htz hfields hsize hbudget hread

/-- The Schema frame reads back to the exact descriptor and consumes the full frame. -/
theorem emitSchema_readback {limits : Limits} {binding : TimestampBatch.Binding} {frame : KBytes}
    (written : emitSchema limits binding = .ok frame) :
    TimestampStream.readSchema limits frame = .ok (binding, frame.len) :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emitSchema_readback written

/-- The stream is the certified native Schema and the records in input order,
terminated by the existing exact EOS marker. -/
theorem emit_wire {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    ∃ schema records, emitSchema limits.ipc binding = .ok schema ∧
      (batches.zipIdx.mapM fun (slots, index) => Internal.emitRecord limits.ipc binding slots index) = .ok records ∧
      wire = schema ++ records.foldr (· ++ ·) StreamWriter.eos :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_wire written

/-- The checked reader recovers the exact descriptor and ordered nullable
signed ticks with the input batch boundaries. -/
theorem emit_readback {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    ∃ result, TimestampStream.read limits.ipc wire = .ok result ∧ result.binding = binding ∧
      result.batches.map TimestampBatch.Writer.tickCounts = batches.map TimestampBatch.Writer.tickCounts :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_readback written

/-- Exact serialization and readback of the same binding and ordered batches
suffice for the checked stream writer to return the serialized bytes. -/
theorem emit_of_serialize_of_readback {limits : ObservationLimits}
    {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (serialized : Internal.serialize limits binding batches = .ok wire)
    (readback : TimestampStream.read limits.ipc wire = .ok ⟨binding, batches⟩) :
    emit limits binding batches = .ok wire :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_of_serialize_of_readback serialized readback

/-- For any row count, applying the writer's bitmap to the zero-filled ticks
restores the nullable column. A well-formed slice with the same bytes suffices. -/
theorem place_of_bitmap_bytes {binding : TimestampBatch.Binding}
    (column : TimestampBatch.Column binding) (bitmap : KBytes)
    (wf : bitmap.wf = true) (same : bitmap.toList = (Arrow.Writer.emitBitmap column).toList) :
    (column.map (·.getD ⟨0⟩)).zipIdx.mapM (TimestampBatch.place bitmap) = .ok column :=
  Proofs.Formats.Arrow.TimestampStream.Writer.place_of_bitmap_bytes column bitmap wf same

/-- Under the default row bound, the nullable writer emits the actual
bitmap and zero-filled Int64 buffers, their padded layout, and metadata
with the input null count. The record reader consumes exactly the frame,
including when both buffers have length zero. -/
theorem record_layout (binding : TimestampBatch.Binding) (nullable : binding.nullable = true)
    (xs : List (Option Int64)) (rows : xs.length ≤ ({} : Limits).rows) :
    let n := xs.length
    let column := xs.map (Option.map binding.metadata.decode)
    let encoded := Parquet.Plain.encodeInt64 (xs.map (·.getD 0))
    let bitmap := Arrow.Writer.emitBitmap column
    let data := Arrow.Writer.emitWords 1 (encoded.data.toList.map UInt8.toNat)
    let parts := Arrow.Writer.packBuffers 0 [bitmap, data]
    let v := (n + 7) / 8
    let offset := v + Arrow.Writer.padding v
    let size := offset + 8 * n
    let record : RecordBatch := ⟨n, [⟨n, xs.countP Option.isNone⟩], [⟨0, v⟩, ⟨offset, 8 * n⟩]⟩
    let md := MetadataWriter.Wire.batchBytes record size
    let wire := StreamWriter.envelopeBytes md.len ++ (md ++ parts.2)
    TimestampBatch.Writer.encodeParts binding column = .ok [bitmap, data] ∧
      bitmap.len = v ∧ offset % 8 = 0 ∧ data.len = 8 * n ∧
      parts.1 = record.buffers ∧ parts.2.len = size ∧
      (parts.2.slice 0 v).toList = bitmap.toList ∧
      (parts.2.slice offset (8 * n)).toByteArray = encoded.data ∧
      MetadataWriter.emit {} ⟨.recordBatch record, size⟩ = .ok md ∧ md.len = 152 ∧
      TimestampBatch.Writer.emitRecord {} binding column = .ok wire ∧
      wire.len = 160 + size ∧ readEnvelope {} wire 0 = .ok (.metadata 152) ∧
      TimestampStream.readBatch {} wire binding 0 152 = .ok (column, wire.len) :=
  Proofs.Formats.Arrow.TimestampStream.Writer.record_layout binding nullable xs rows

/-- The default batch, per-record row and aggregate row bounds suffice with
an admitted well-formed nullable Schema. For one field the aggregate row
bound also implies the cell budget. A record is emitted for each input
column, including empty ones. The suffix ends with EOS at the exact end. -/
theorem emit_batches {binding : TimestampBatch.Binding} {schema : KBytes}
    (nullable : binding.nullable = true)
    (written : emitSchema {} binding = .ok schema) (wf : schema.wf = true)
    (inputs : List (List (Option Int64)))
    (count : inputs.length ≤ ({} : Limits).batches)
    (rows : ∀ xs ∈ inputs, xs.length ≤ ({} : Limits).rows)
    (total : (inputs.map List.length).sum ≤ ({} : ObservationLimits).totalRows) :
    let batches := inputs.map (fun xs => xs.map (Option.map binding.metadata.decode))
    let sizes := inputs.map (fun xs => 160 + 8 * ((xs.length + 63) / 64 + xs.length))
    ∃ records : List KBytes,
      let wire := schema ++ records.foldr (· ++ ·) StreamWriter.eos
      (batches.zipIdx.mapM fun (col, i) => Internal.emitRecord {} binding col i) = .ok records ∧
      records.map KBytes.len = sizes ∧ wire.len = schema.len + sizes.sum + 8 ∧
      Internal.serialize {} binding batches = .ok wire ∧
      TimestampStream.BatchesWire {} wire binding ({} : Limits).batches schema.len batches ∧
      TimestampStream.read {} wire = .ok ⟨binding, batches⟩ ∧
      emit {} binding batches = .ok wire :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_batches nullable written wf inputs count rows total

/-- One bounded nullable batch with an admitted, well-formed Schema. The
record has 160 framing and metadata bytes plus one word per row and one
padded bitmap word per group of up to 64 rows. The native reader consumes
the assembled stream through EOS, so the checked writer returns those bytes. -/
theorem emit_oneBatch {binding : TimestampBatch.Binding} {schema : KBytes}
    (nullable : binding.nullable = true)
    (written : emitSchema {} binding = .ok schema)
    (wf : schema.wf = true) (xs : List (Option Int64)) (rows : xs.length ≤ ({} : Limits).rows) :
    let column := xs.map (Option.map binding.metadata.decode)
    ∃ record : KBytes,
      let wire := schema ++ (record ++ StreamWriter.eos)
      record.len = 160 + 8 * ((xs.length + 63) / 64 + xs.length) ∧
      TimestampBatch.Writer.emitRecord {} binding column = .ok record ∧
      Internal.serialize {} binding [column] = .ok wire ∧
      TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ ∧
      emit {} binding [column] = .ok wire :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_oneBatch nullable written wf xs rows

/-- With default limits and a well-formed, admitted nullable Schema frame,
every three-slot pattern produces a 192-byte record. The serializer and
checked writer return the same framed stream, and the native reader recovers
the binding and nullable ticks through the exact end marker. -/
theorem emit_threeRow {binding : TimestampBatch.Binding} {schema : KBytes}
    (nullable : binding.nullable = true)
    (written : emitSchema {} binding = .ok schema)
    (wf : schema.wf = true) (xs : List (Option Int64)) (rows : xs.length = 3) :
    let column := xs.map (Option.map binding.metadata.decode)
    ∃ record : KBytes,
      let wire := schema ++ (record ++ StreamWriter.eos)
      record.len = 192 ∧ TimestampBatch.Writer.emitRecord {} binding column = .ok record ∧
      Internal.serialize {} binding [column] = .ok wire ∧
      TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ ∧
      emit {} binding [column] = .ok wire :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_threeRow nullable written wf xs rows

/-- With default limits and a well-formed, admitted nullable Schema frame, any
two signed Int64 payloads separated by a null produce a 192-byte record.
Both writers return the Schema, this record and EOS. The native reader
recovers the binding and the same single batch. -/
theorem emit_threeRow_middleNull {binding : TimestampBatch.Binding} {schema : KBytes}
    (nullable : binding.nullable = true)
    (written : emitSchema {} binding = .ok schema)
    (wf : schema.wf = true) (x y : Int64) :
    let column := [some (binding.metadata.decode x), none, some (binding.metadata.decode y)]
    ∃ record : KBytes,
      let wire := schema ++ (record ++ StreamWriter.eos)
      record.len = 192 ∧ TimestampBatch.Writer.emitRecord {} binding column = .ok record ∧
      Internal.serialize {} binding [column] = .ok wire ∧
      TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ ∧
      emit {} binding [column] = .ok wire :=
  emit_threeRow nullable written wf [some x, none, some y] rfl

/-- Successful emission is an exact readback of the same binding and ordered
nullable slots. In particular, the unit, timezone, signed ticks, nulls, and
batch boundaries are preserved by the existing writer/reader pair. -/
theorem emit_roundtrip {limits : ObservationLimits} {binding : TimestampBatch.Binding}
    {batches : List (TimestampBatch.Column binding)} {wire : KBytes}
    (written : emit limits binding batches = .ok wire) :
    TimestampStream.read limits.ipc wire = .ok ⟨binding, batches⟩ :=
  Proofs.Formats.Arrow.TimestampStream.Writer.emit_roundtrip written

end Silmaril.Formats.Arrow.TimestampStream.Writer
