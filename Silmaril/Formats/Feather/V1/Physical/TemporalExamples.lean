module

public import Silmaril.Formats.Feather.V1.Physical.Defs
public import Silmaril.Data.IncludeBytes
public meta import Silmaril.Data.IncludeBytes
import Silmaril.Formats.Feather.V1.Physical.Thms
import Silmaril.Formats.TimeSeriesTimestamp.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Writer.Thms
import Silmaril.Formats.Arrow.TimestampStream.Thms
import Silmaril.Formats.Arrow.TimestampStream.Writer.Thms
import Silmaril.Prelude.Bytes.Thms
public import Silmaril.Formats.TimeSeriesTimestamp.Defs

@[expose] public section

/-! The PyArrow 26.0.1 `write_feather(..., version=1)` fixture
`tests/formats/feather-v1/temporal.feather` (720 bytes) has three rows and
these columns:

* `at : timestamp[ns, tz=UTC]`, stored as `INT64` with `TimestampMetadata`
  (unit 3, timezone `"UTC"`): `-1`, null, `1700000000123456789`;
* `naive : timestamp[s]`, stored as `INT64` with `TimestampMetadata` (unit 0,
  no timezone): `0`, `86400`, null;
* `day : date32`, stored as `INT32` with `DateMetadata`: `-719162`, null,
  `19000`;
* `clock : time32[ms]`, stored as `INT32` with `TimeMetadata` (unit 1): `0`,
  `86399999`, null;
* `note : large_utf8`: `"x"`, null, `""`.

The metadata is at 168 with length 544. The cells are the stored integers.
Nothing here converts them to instants, dates or times of day. -/

namespace Silmaril.Formats.Feather.V1.Physical.TemporalExamples

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Feather.V1
set_option maxRecDepth 100000
set_option exponentiation.threshold 8000

def fixture : KBytes :=
  let raw : ByteArray :=
    include_bytes "../../../../../tests/formats/feather-v1/temporal.feather"
  .leaf raw.size (KBytes.leVal raw.data.toList)

abbrev Framed (input : KBytes) : Prop :=
  input.len = 720 ∧ input.wf = true ∧ (input.slice 168 544).wf = true ∧
    (input.slice 168 544).toList = (input.toList.drop 168).take 544 ∧
    input.read 712 4 = 544 ∧ input.read 0 4 = magic ∧ input.read 716 4 = magic

def frame (input : KBytes) (framed : Framed input) : LegacyFraming input :=
  have ⟨len, wf, metadataWf, exact, word, header, footer⟩ := framed
  { metadataStart := 168
    metadataLength := 544
    metadataBytes := input.slice 168 544
    minimumSize := by omega
    inputWf := wf
    metadataPositive := by decide
    metadataStartBound := by decide
    metadataBounds := by omega
    metadataDisjoint := by omega
    metadataWf := metadataWf
    metadataExact := exact
    metadataLengthWord := by rw [len]; exact word
    header := header
    footer := by rw [len]; exact footer }

def fixtureFraming : LegacyFraming fixture := frame fixture (by decide)

def expected : List PhysicalColumn := [
  ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
    [some (.int64 (-1)), none, some (.int64 1700000000123456789)]⟩,
  ⟨"naive", .int64, .temporal (.timestamp 0 "")
    [some (.int64 0), some (.int64 86400), none]⟩,
  ⟨"day", .int32, .temporal .date [some (.int32 (-719162)), none, some (.int32 19000)]⟩,
  ⟨"clock", .int32, .temporal (.time 1) [some (.int32 0), some (.int32 86399999), none]⟩,
  ⟨"note", .largeUtf8, .variable [some ⟨#[0x78]⟩, none, some ⟨#[]⟩]⟩]

/-- A typed instant observation of the first timestamp column, preserving the
stored Feather V1 metadata and the nullable row order. -/
def expectedAtObserved : TimeSeriesTimestamp.FeatherV1.TimestampColumnObservation :=
  ⟨"at", .timestamp 3 "UTC",
    [some (Silmaril.Numeric.Timestamp.Ticks.ofInt64 .utcInstant .nanosecond (-1)).denote,
      none,
      some
        (Silmaril.Numeric.Timestamp.Ticks.ofInt64 .utcInstant .nanosecond
          1700000000123456789).denote]⟩

/-- A checked Arrow timestamp observation with the same unit, timezone, nulls,
and signed ticks as the fixture's first Feather V1 timestamp column. -/
def expectedAtArrowBinding : Formats.Arrow.TimestampBatch.Binding :=
  ⟨"at", true, TimeSeriesTimestamp.Arrow.utc .nanosecond⟩

def expectedAtArrowSlots : Formats.Arrow.TimestampBatch.Column expectedAtArrowBinding :=
  [some (expectedAtArrowBinding.metadata.decode (-1)), none,
    some (expectedAtArrowBinding.metadata.decode 1700000000123456789)]

/-- The thin direct adapter produces exactly the existing nullable single-batch
Arrow TIMESTAMP writer input for the fixture's first timestamp column. -/
def expectedAtArrowObservation : Formats.Arrow.TimestampBatch.Observation :=
  ⟨expectedAtArrowBinding, expectedAtArrowSlots⟩

/-- The concrete UTC-nanosecond timestamp Schema metadata emitted for the
fixture's Arrow binding is exactly the shared FlatBuffer writer-fragment
construction for the one-field `at` schema. This is a fixture-specific raw
representation theorem, not a general writer normal-form law. -/
theorem expectedAtArrowBinding_schemaMetadata_exact :
    TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding =
      (Formats.Arrow.MetadataWriter.Wire.messagePrefix 1 56 0 ++
        Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf
          [Formats.Arrow.MetadataWriter.Wire.fieldFragment "at" true 10
              (Formats.Arrow.MetadataWriter.Wire.words
                [Formats.Arrow.MetadataWriter.Wire.halfwords 8 12,
                  Formats.Arrow.MetadataWriter.Wire.halfwords 4 8, 8, 3, 12]) ++
            Formats.Arrow.MetadataWriter.Wire.words [3, 0x00435455]]) := by
  have hat : "at".utf8ByteSize = 2 := rfl
  have hbytes : List.map UInt8.toNat "at".toByteArray.data.toList = [97, 116] := by
    decide +kernel
  have hlen : (KBytes.ofChunks 1 2 [97, 116]).len = 2 := rfl
  simp [expectedAtArrowBinding,
    TimestampStream.Writer.Internal.schemaMetadata, TimestampStream.Writer.Internal.timestampField,
    TimestampStream.Writer.Internal.timestampType, TimestampStream.Writer.Internal.utcString,
    TimestampStream.Writer.Internal.nameFragmentSize, TimestampStream.Writer.Internal.unitCode,
    Formats.TimeSeriesTimestamp.Arrow.utc,
    Formats.Arrow.MetadataWriter.Wire.messagePrefix,
    Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf,
    Formats.Arrow.MetadataWriter.Wire.fieldOffsets,
    Formats.Arrow.MetadataWriter.Wire.fieldFragment,
    Formats.Arrow.MetadataWriter.Wire.words,
    Formats.Arrow.MetadataWriter.Wire.longs,
    Formats.Arrow.MetadataWriter.Wire.halfwords,
    Formats.Arrow.MetadataWriter.Wire.pad,
    Writer.emitWords, Writer.padding, KBytes.zeros,
    hat, hbytes, hlen]

/-- The concrete UTC-nanosecond timestamp Schema metadata emitted for the
fixture's Arrow binding has exactly the canonical one-field UTC TIMESTAMP byte
content assembled directly from the shared FlatBuffer writer fragments. This is
an immediate byte-content corollary of the raw representation theorem above. -/
theorem expectedAtArrowBinding_schemaMetadata_toByteArray :
    (TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding).toByteArray =
      (Formats.Arrow.MetadataWriter.Wire.messagePrefix 1 56 0 ++
        Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf
          [Formats.Arrow.MetadataWriter.Wire.fieldFragment "at" true 10
              (Formats.Arrow.MetadataWriter.Wire.words
                [Formats.Arrow.MetadataWriter.Wire.halfwords 8 12,
                  Formats.Arrow.MetadataWriter.Wire.halfwords 4 8, 8, 3, 12]) ++
            Formats.Arrow.MetadataWriter.Wire.words [3, 0x00435455]]).toByteArray := by
  simp [expectedAtArrowBinding_schemaMetadata_exact]

/-- The metadata reader accepts the exact UTC-nanosecond `at` Schema bytes
emitted for the fixture's Arrow timestamp binding, not just their byte-array
view. -/
theorem expectedAtArrowBinding_schemaMetadata_readMessage :
    SchemaReader.readMessage {}
      (TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding) =
      .ok ⟨.little, [⟨"at", true, .timestamp .nanosecond (some "UTC")⟩]⟩ := by
  rw [expectedAtArrowBinding_schemaMetadata_exact]
  have hat : "at".utf8ByteSize = 2 := rfl
  have hbytes : List.map UInt8.toNat "at".toByteArray.data.toList = [97, 116] := by
    decide +kernel
  have hlen : (KBytes.ofChunks 1 2 [97, 116]).len = 2 := rfl
  have hfieldFragmentLen :
      (KBytes.ofChunks 4 28 [1048588, 524292, 786441, 12, 32, 2561, 12] ++
        (KBytes.ofChunks 4 20 [786440, 524292, 8, 3, 12] ++
          (KBytes.ofChunks 4 4 [2] ++
            (KBytes.ofChunks 1 2 [97, 116] ++ KBytes.leaf 1 0)))).len = 55 := rfl
  simpa [Formats.Arrow.MetadataWriter.Wire.messagePrefix,
    Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf,
    Formats.Arrow.MetadataWriter.Wire.fieldOffsets,
    Formats.Arrow.MetadataWriter.Wire.fieldFragment,
    Formats.Arrow.MetadataWriter.Wire.words,
    Formats.Arrow.MetadataWriter.Wire.longs,
    Formats.Arrow.MetadataWriter.Wire.halfwords,
    Formats.Arrow.MetadataWriter.Wire.pad,
    Writer.emitWords, Writer.padding, KBytes.zeros,
    hat, hbytes, hlen, hfieldFragmentLen] using
      (Formats.Arrow.SchemaReader.readMessage_flatWriterUtcNanosecondAt)

/-- Stripping the standard 8-byte IPC envelope from the actual framed UTC
nanosecond fixture schema leaves a metadata payload that the normalized Schema
reader accepts with the exact `at` descriptor. -/
theorem expectedAtArrowBinding_schemaFrame_readMessage :
    SchemaReader.readMessage {}
      ((StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
          TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding).slice 8
        (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding)) =
      .ok ⟨.little, [⟨"at", true, .timestamp .nanosecond (some "UTC")⟩]⟩ := by
  rw [StreamWriter.metadataPrefixWindow
    (positive := by decide)]
  rw [← TimestampStream.Writer.schemaMetadata_size expectedAtArrowBinding]
  rw [expectedAtArrowBinding_schemaMetadata_exact]
  have hat : "at".utf8ByteSize = 2 := rfl
  have hbytes : List.map UInt8.toNat "at".toByteArray.data.toList = [97, 116] := by
    decide +kernel
  have hlen : (KBytes.ofChunks 1 2 [97, 116]).len = 2 := rfl
  have hfieldFragmentLen :
      (KBytes.ofChunks 4 28 [1048588, 524292, 786441, 12, 32, 2561, 12] ++
        (KBytes.ofChunks 4 20 [786440, 524292, 8, 3, 12] ++
          (KBytes.ofChunks 4 4 [2] ++
            (KBytes.ofChunks 1 2 [97, 116] ++ KBytes.leaf 1 0)))).len = 55 := rfl
  simpa [Formats.Arrow.MetadataWriter.Wire.messagePrefix,
    Formats.Arrow.MetadataWriter.Wire.schemaPayloadOf,
    Formats.Arrow.MetadataWriter.Wire.fieldOffsets,
    Formats.Arrow.MetadataWriter.Wire.fieldFragment,
    Formats.Arrow.MetadataWriter.Wire.words,
    Formats.Arrow.MetadataWriter.Wire.longs,
    Formats.Arrow.MetadataWriter.Wire.halfwords,
    Formats.Arrow.MetadataWriter.Wire.pad,
    Writer.emitWords, Writer.padding, KBytes.zeros,
    hat, hbytes, hlen, hfieldFragmentLen] using
      (Formats.Arrow.SchemaReader.readMessage_flatWriterUtcNanosecondAt_fullSlice)

/-- The actual framed Schema bytes for the fixture's UTC nanosecond Arrow
binding are accepted by the stream Schema reader and consume the whole frame. -/
theorem expectedAtArrowBinding_schemaFrame_readSchema :
    TimestampStream.readSchema {}
      (StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding) =
      .ok ⟨expectedAtArrowBinding,
        (StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
          TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding).len⟩ := by
  refine TimestampStream.Writer.readSchema_of_reader ?_ ?_ expectedAtArrowBinding_schemaFrame_readMessage
  · decide
  · decide

/-- The existing `emitSchema` gate succeeds on the actual fixture binding and
returns exactly the standard envelope followed by the emitted UTC TIMESTAMP
schema metadata. -/
theorem expectedAtArrowBinding_emitSchema :
    TimestampStream.Writer.emitSchema {} expectedAtArrowBinding =
      .ok (StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
        TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding) := by
  refine TimestampStream.Writer.emitSchema_of_supported_of_reader ?_ ?_ ?_ ?_
    expectedAtArrowBinding_schemaFrame_readMessage
  · exact Or.inr rfl
  · decide
  · decide
  · decide

private def expectedAtArrowRecordBody : KBytes :=
  KBytes.ofChunks 1 1 [5] ++
    (KBytes.zeros 7 ++ KBytes.ofChunks 1 24
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23])

private def expectedAtArrowRecordMetadata : KBytes :=
  KBytes.ofChunks 1 152
    [24, 0, 0, 0, 12, 0, 24, 0, 4, 0, 6, 0, 8, 0, 16, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 4, 0, 3, 0,
      32, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0,
      10, 0, 24, 0, 8, 0, 16, 0, 20, 0, 0, 0, 0, 0, 0, 0,
      16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
      12, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
      3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
      24, 0, 0, 0, 0, 0, 0, 0]

private def expectedAtArrowRecordFrame : KBytes :=
  StreamWriter.envelopeBytes expectedAtArrowRecordMetadata.len ++
    (expectedAtArrowRecordMetadata ++ expectedAtArrowRecordBody)

private def expectedAtArrowRecordEncoded : Formats.Bytes :=
  Formats.Bytes.ofList
    [255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0,
      21, 205, 133, 61, 254, 156, 151, 23]

private theorem expectedAtArrowRecordEncoded_bytes :
    expectedAtArrowRecordEncoded.data.toList.map UInt8.toNat =
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23] := by
  decide +kernel

private theorem expectedAtArrowBinding_recordEncode_ok :
    expectedAtArrowBinding.metadata.encodeBufferLE
      (expectedAtArrowSlots.map (·.getD ⟨0⟩)) = .ok expectedAtArrowRecordEncoded := by
  have hzeroTicks :
      ({ticks := 0} : Silmaril.Numeric.Timestamp.Ticks .utcInstant .nanosecond) =
        Silmaril.Numeric.Timestamp.Ticks.ofInt64 .utcInstant .nanosecond 0 := by
    simp [Silmaril.Numeric.Timestamp.Ticks.ofInt64]
  have hvals :
      (do
        let __do_lift ← Except.ok (-1)
        let a ← ({ticks := 0} : Silmaril.Numeric.Timestamp.Ticks .utcInstant .nanosecond).toInt64 .nanosecond
        Except.ok [__do_lift, a, 1700000000123456789] :
          Except Silmaril.Numeric.Timestamp.ConversionError (List Int64)) =
      .ok [-1, 0, 1700000000123456789] := by
    rw [hzeroTicks, Silmaril.Numeric.Timestamp.Ticks.toInt64_ofInt64]
    rfl
  have henc :
      Formats.Parquet.Plain.encodeInt64 [-1, 0, 1700000000123456789] =
        expectedAtArrowRecordEncoded := by
    decide +kernel
  unfold Silmaril.Formats.ColumnarTimestamp.Arrow.Metadata.encodeBufferLE
    Silmaril.Formats.ColumnarTimestamp.Wire.encodeLE
  have hmap :
      (Except.map Formats.Parquet.Plain.encodeInt64
        ((do
          let __do_lift ← Except.ok (-1)
          let a ← ({ticks := 0} : Silmaril.Numeric.Timestamp.Ticks .utcInstant .nanosecond).toInt64 .nanosecond
          Except.ok [__do_lift, a, 1700000000123456789] :
            Except Silmaril.Numeric.Timestamp.ConversionError (List Int64))) :
          Except Silmaril.Numeric.Timestamp.ConversionError Formats.Bytes) =
        Except.map Formats.Parquet.Plain.encodeInt64 (.ok [-1, 0, 1700000000123456789]) := by
    exact congrArg (Except.map Formats.Parquet.Plain.encodeInt64) hvals
  exact hmap.trans (by simpa [henc])

private theorem expectedAtArrowBinding_recordMetadataEmit_literal :
    MetadataWriter.emit {} ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ =
      .ok (MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32) := by
  refine MetadataWriter.emit_of_serialize_of_readback ?_ ?_
  · unfold MetadataWriter.serialize
    have hdomain :
        MetadataWriter.checkDomain {} ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ =
          .ok () := by
      unfold MetadataWriter.checkDomain
      simp [Pure.pure, Except.pure]
    rw [hdomain]
    change (if 2147483648 ≤
        MetadataWriter.wireSize ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ then
      Except.error (.malformed Malformed.metadataLength)
    else if 1048576 <
        MetadataWriter.wireSize ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ then
      Except.error (.limit Resource.metadataBytes)
    else Except.ok
      (MetadataWriter.encode ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩)) = _
    rw [show MetadataWriter.wireSize
      ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ = 152 by rfl]
    simp [MetadataWriter.encode]
  · simpa [MetadataWriter.Wire.batchBytes,
      MetadataWriter.Wire.batchPayload,
      MetadataWriter.Wire.batchVectors,
      MetadataWriter.Wire.messagePrefix,
      MetadataWriter.Wire.words,
      MetadataWriter.Wire.longs,
      MetadataWriter.Wire.halfwords,
      Writer.emitWords] using
        (Formats.Arrow.readMessage_flatWriterThreeRowOneNullInt64Record_fullSlice)

private theorem expectedAtArrowBinding_recordMessage_exact :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let node : FieldNode := ⟨expectedAtArrowSlots.length, expectedAtArrowSlots.countP Option.isNone⟩
    let message : Message := ⟨.recordBatch ⟨expectedAtArrowSlots.length, [node], _buffers⟩, body.len⟩
    message = ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ := by
  decide +kernel

/-- The metadata writer gate succeeds on the exact first UTC nanosecond
RecordBatch message derived from the fixture's actual validity bitmap and
payload writer fragments, and returns the corresponding shared
`MetadataWriter.Wire.batchBytes` fragment. -/
theorem expectedAtArrowBinding_recordMetadata_emit :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let node : FieldNode := ⟨expectedAtArrowSlots.length, expectedAtArrowSlots.countP Option.isNone⟩
    let message : Message := ⟨.recordBatch ⟨expectedAtArrowSlots.length, [node], _buffers⟩, body.len⟩
    MetadataWriter.emit {} message =
      .ok (MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32) := by
  have hmessage :
      (let payload := Writer.emitWords 1
          [255, 255, 255, 255, 255, 255, 255, 255,
            0, 0, 0, 0, 0, 0, 0, 0,
            21, 205, 133, 61, 254, 156, 151, 23]
        let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
        let node : FieldNode := ⟨expectedAtArrowSlots.length, expectedAtArrowSlots.countP Option.isNone⟩
        let message : Message := ⟨.recordBatch ⟨expectedAtArrowSlots.length, [node], _buffers⟩, body.len⟩
        message) =
        ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, 32⟩ :=
    expectedAtArrowBinding_recordMessage_exact
  simpa [hmessage] using expectedAtArrowBinding_recordMetadataEmit_literal

/-- The actual TIMESTAMP RecordBatch writer path for the fixture succeeds on
its first Arrow observation batch and returns the standard Arrow IPC record
frame built from the admitted metadata fragment and the packed validity/payload
body assembled from the real writer components. -/
theorem expectedAtArrowBinding_emitRecord :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    TimestampBatch.Writer.emitRecord {} expectedAtArrowBinding expectedAtArrowSlots =
      .ok (StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)) := by
  have h := TimestampBatch.Writer.emitRecord_of_encodedValues
    (limits := {}) (binding := expectedAtArrowBinding) (slots := expectedAtArrowSlots)
    (encoded := expectedAtArrowRecordEncoded)
    (metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32)
    (by decide)
    (by decide)
    (Or.inl rfl)
    expectedAtArrowBinding_recordEncode_ok
    (by
      rw [expectedAtArrowRecordEncoded_bytes]
      rfl)
    (by decide)
    (by
      rw [expectedAtArrowRecordEncoded_bytes]
      exact expectedAtArrowBinding_recordMetadata_emit)
  rw [expectedAtArrowRecordEncoded_bytes] at h
  simpa using h

/-- Decoding the exact one-column three-row nullable Int64 record body used by
the fixture's first Arrow TIMESTAMP batch returns the original ordered nullable
UTC-nanosecond observation slots. -/
theorem expectedAtArrowBinding_recordBody_decode :
    let body :=
      KBytes.ofChunks 1 1 [5] ++
        (KBytes.zeros 7 ++ KBytes.ofChunks 1 24
          [255, 255, 255, 255, 255, 255, 255, 255,
            0, 0, 0, 0, 0, 0, 0, 0,
            21, 205, 133, 61, 254, 156, 151, 23])
    TimestampBatch.decodeBatch {} expectedAtArrowBinding
      ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, body.len⟩
      (body.slice 0 body.len) =
      .ok expectedAtArrowSlots := by
  set_option maxRecDepth 8192 in
  rfl

/-- The exact first RecordBatch frame bytes targeted by the UTC-nanosecond
fixture are accepted by `TimestampStream.readBatch {}` and consume the whole
frame, returning the precise nullable slots of the fixture's first Arrow
observation batch. This is the reader-side exact-byte prerequisite for the
remaining writer-emission bridge. -/
theorem expectedAtArrowBinding_firstRecordFrame_readBatch :
    let metadata :=
      KBytes.ofChunks 1 152
        [24, 0, 0, 0, 12, 0, 24, 0, 4, 0, 6, 0, 8, 0, 16, 0,
          0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 4, 0, 3, 0,
          32, 0, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0,
          10, 0, 24, 0, 8, 0, 16, 0, 20, 0, 0, 0, 0, 0, 0, 0,
          16, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
          12, 0, 0, 0, 32, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
          3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
          0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
          1, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
          24, 0, 0, 0, 0, 0, 0, 0]
    let body :=
      KBytes.ofChunks 1 1 [5] ++
        (KBytes.zeros 7 ++ KBytes.ofChunks 1 24
          [255, 255, 255, 255, 255, 255, 255, 255,
            0, 0, 0, 0, 0, 0, 0, 0,
            21, 205, 133, 61, 254, 156, 151, 23])
    let frame := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    TimestampStream.readBatch {} frame expectedAtArrowBinding 0 metadata.len =
      .ok ⟨expectedAtArrowSlots, frame.len⟩ := by
  apply (TimestampStream.readBatch_iff {} expectedAtArrowRecordFrame expectedAtArrowBinding 0
    expectedAtArrowRecordMetadata.len expectedAtArrowSlots expectedAtArrowRecordFrame.len).2
  refine ⟨⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowRecordBody.len,
    expectedAtArrowRecordBody.slice 0 expectedAtArrowRecordBody.len, ?_, ?_, ?_, ?_⟩
  · unfold expectedAtArrowRecordFrame
    rw [StreamWriter.metadataWindow (metadata := expectedAtArrowRecordMetadata)
      (body := expectedAtArrowRecordBody) (positive := by decide)]
    exact Formats.Arrow.readMessage_threeRowOneNullInt64Record_fullSlice
  · apply (Formats.Arrow.readBody_iff {} expectedAtArrowRecordFrame
      (8 + expectedAtArrowRecordMetadata.len) expectedAtArrowRecordBody.len
      (expectedAtArrowRecordBody.slice 0 expectedAtArrowRecordBody.len)).2
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · decide
    · decide
    · unfold expectedAtArrowRecordFrame
      change 8 + expectedAtArrowRecordMetadata.len + expectedAtArrowRecordBody.len ≤
        8 + (expectedAtArrowRecordMetadata.len + expectedAtArrowRecordBody.len)
      exact Nat.le_refl _
    · unfold expectedAtArrowRecordFrame
      rw [StreamWriter.bodyWindow (metadata := expectedAtArrowRecordMetadata)
        (body := expectedAtArrowRecordBody) (positive := by decide)]
  · simpa [expectedAtArrowRecordBody] using expectedAtArrowBinding_recordBody_decode
  · unfold expectedAtArrowRecordFrame
    rfl

private def expectedAtArrowEmitRecordPayload : KBytes :=
  Writer.emitWords 1
    [255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0,
      21, 205, 133, 61, 254, 156, 151, 23]

private def expectedAtArrowEmitRecordBody : KBytes :=
  (Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, expectedAtArrowEmitRecordPayload]).2

private def expectedAtArrowEmitRecordMetadata : KBytes :=
  MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32

private def expectedAtArrowEmitRecordFrame : KBytes :=
  StreamWriter.envelopeBytes expectedAtArrowEmitRecordMetadata.len ++
    (expectedAtArrowEmitRecordMetadata ++ expectedAtArrowEmitRecordBody)

private theorem expectedAtArrowEmitRecordFrame_len :
    expectedAtArrowEmitRecordFrame.len =
      8 + expectedAtArrowEmitRecordMetadata.len + expectedAtArrowEmitRecordBody.len := by
  decide +kernel

private theorem expectedAtArrowBinding_recordBody_actual_equiv :
    expectedAtArrowRecordBody.slice 0 expectedAtArrowRecordBody.len ≈
      expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len := by
  apply (KBytes.toByteArray_eq_iff).mp
  decide +kernel

/-- Decoding the packed body assembled by the actual first-record writer path
returns the same nullable UTC-nanosecond fixture slots as the earlier literal
body witness, without proving raw `KBytes` equality of the two trees. -/
theorem expectedAtArrowBinding_emitRecordBody_decode :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    TimestampBatch.decodeBatch {} expectedAtArrowBinding
      ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, body.len⟩
      (body.slice 0 body.len) =
      .ok expectedAtArrowSlots := by
  change TimestampBatch.decodeBatch {} expectedAtArrowBinding
    ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowEmitRecordBody.len⟩
    (expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len) =
    .ok expectedAtArrowSlots
  have hlen : expectedAtArrowEmitRecordBody.len = expectedAtArrowRecordBody.len := by
    decide +kernel
  have hliteral :
      TimestampBatch.decodeBatch {} expectedAtArrowBinding
        ⟨.recordBatch ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowEmitRecordBody.len⟩
        (expectedAtArrowRecordBody.slice 0 expectedAtArrowEmitRecordBody.len) =
        .ok expectedAtArrowSlots := by
    simpa [expectedAtArrowRecordBody, hlen] using expectedAtArrowBinding_recordBody_decode
  have hsame :
      expectedAtArrowRecordBody.slice 0 expectedAtArrowEmitRecordBody.len ≈
        expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len := by
    simpa [hlen] using expectedAtArrowBinding_recordBody_actual_equiv
  exact TimestampBatch.decodeBatch_congr (wfLeft := by rw [hlen]; decide)
    (wfRight := by
      have hbodyWf : expectedAtArrowEmitRecordBody.wf = true := by decide +kernel
      have hbound : 0 + expectedAtArrowEmitRecordBody.len ≤ expectedAtArrowEmitRecordBody.len := by simp
      exact KBytes.wf_slice expectedAtArrowEmitRecordBody 0 expectedAtArrowEmitRecordBody.len hbodyWf hbound)
    hsame hliteral

/-- The exact first RecordBatch frame assembled by the actual UTC-nanosecond
writer path is accepted by `TimestampStream.readBatch {}` and consumes the
whole frame, returning the precise nullable slots of the fixture's first Arrow
observation batch. This closes the actual-frame reader bridge while still
leaving whole-stream EOS/suffix composition to a later slice. -/
theorem expectedAtArrowBinding_emitRecord_readBatch :
    let payload := Writer.emitWords 1
      [255, 255, 255, 255, 255, 255, 255, 255,
        0, 0, 0, 0, 0, 0, 0, 0,
        21, 205, 133, 61, 254, 156, 151, 23]
    let (_buffers, body) := Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]
    let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
    let frame := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
    TimestampStream.readBatch {} frame expectedAtArrowBinding 0 metadata.len =
      .ok ⟨expectedAtArrowSlots, frame.len⟩ := by
  change TimestampStream.readBatch {} expectedAtArrowEmitRecordFrame expectedAtArrowBinding 0
    expectedAtArrowEmitRecordMetadata.len =
    .ok ⟨expectedAtArrowSlots, expectedAtArrowEmitRecordFrame.len⟩
  have hbodyLen : expectedAtArrowEmitRecordBody.len = 32 := by
    decide +kernel
  have hbodyAligned : expectedAtArrowEmitRecordBody.len % 8 = 0 := by
    simp [hbodyLen]
  have hbodyBudget : expectedAtArrowEmitRecordBody.len ≤ ({} : Limits).bodyBytes := by
    simp [hbodyLen]
  apply (TimestampStream.readBatch_iff {} expectedAtArrowEmitRecordFrame expectedAtArrowBinding 0
    expectedAtArrowEmitRecordMetadata.len expectedAtArrowSlots expectedAtArrowEmitRecordFrame.len).2
  refine ⟨⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩, expectedAtArrowEmitRecordBody.len,
    expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len, ?_, ?_, ?_, ?_⟩
  · unfold expectedAtArrowEmitRecordFrame expectedAtArrowEmitRecordMetadata
    rw [StreamWriter.metadataWindow (metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32)
      (body := expectedAtArrowEmitRecordBody) (positive := by decide)]
    rw [hbodyLen]
    exact Formats.Arrow.readMessage_flatWriterThreeRowOneNullInt64Record_fullSlice
  · apply (Formats.Arrow.readBody_iff {} expectedAtArrowEmitRecordFrame
      (8 + expectedAtArrowEmitRecordMetadata.len) expectedAtArrowEmitRecordBody.len
      (expectedAtArrowEmitRecordBody.slice 0 expectedAtArrowEmitRecordBody.len)).2
    refine ⟨by decide, hbodyAligned, hbodyBudget, ?_, ?_⟩
    · rw [expectedAtArrowEmitRecordFrame_len]
    · unfold expectedAtArrowEmitRecordFrame
      rw [StreamWriter.bodyWindow (metadata := expectedAtArrowEmitRecordMetadata)
        (body := expectedAtArrowEmitRecordBody) (positive := by decide)]
  · exact expectedAtArrowBinding_emitRecordBody_decode
  · rw [expectedAtArrowEmitRecordFrame_len]

/-- The Schema frame for the nullable UTC nanosecond column `at`. -/
noncomputable def expectedAtArrowEmitSchemaFrame : KBytes :=
  StreamWriter.envelopeBytes (TimestampStream.Writer.Internal.schemaSize expectedAtArrowBinding) ++
    TimestampStream.Writer.Internal.schemaMetadata expectedAtArrowBinding

/-- The exact byte tree for one batch, including the packed validity and value
buffers of `expectedAtArrowBinding_emitRecord` and the IPC end marker. -/
noncomputable def expectedAtArrowEmitStream : KBytes :=
  let payload := Writer.emitWords 1
    [255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0,
      21, 205, 133, 61, 254, 156, 151, 23]
  let body := (Writer.packBuffers 0 [Writer.emitBitmap expectedAtArrowSlots, payload]).2
  let metadata := MetadataWriter.Wire.batchBytes ⟨3, [⟨3, 1⟩], [⟨0, 1⟩, ⟨8, 24⟩]⟩ 32
  let record := StreamWriter.envelopeBytes metadata.len ++ (metadata ++ body)
  expectedAtArrowEmitSchemaFrame ++ (record ++ StreamWriter.eos)

/-- The serializer assembles the two certified frames and EOS in order. -/
theorem expectedAtArrowBinding_serialize :
    TimestampStream.Writer.Internal.serialize {} expectedAtArrowBinding [expectedAtArrowSlots] =
      .ok expectedAtArrowEmitStream := by
  have rows : expectedAtArrowSlots.length = 3 := rfl
  have schema : TimestampStream.Writer.emitSchema {} expectedAtArrowBinding =
      .ok expectedAtArrowEmitSchemaFrame := expectedAtArrowBinding_emitSchema
  have record : TimestampBatch.Writer.emitRecord {} expectedAtArrowBinding expectedAtArrowSlots =
      .ok expectedAtArrowEmitRecordFrame := expectedAtArrowBinding_emitRecord
  change _ = Except.ok (expectedAtArrowEmitSchemaFrame ++ (expectedAtArrowEmitRecordFrame ++ StreamWriter.eos))
  simp [TimestampStream.Writer.Internal.serialize, Body.checkBudget, rows, schema,
    TimestampStream.Writer.Internal.emitRecord, record, Bind.bind, Except.bind, Except.mapError,
    Pure.pure, Except.pure]

private theorem expectedAtArrowEmitSchemaFrame_wf :
    expectedAtArrowEmitSchemaFrame.wf = true := by decide +kernel

private theorem expectedAtArrowEmitRecordFrame_wf :
    expectedAtArrowEmitRecordFrame.wf = true := by decide +kernel

/-- Appending the record and EOS preserves the Schema read and its cursor. -/
theorem expectedAtArrowBinding_emitStream_readSchema :
    TimestampStream.readSchema {} expectedAtArrowEmitStream =
      .ok (expectedAtArrowBinding, expectedAtArrowEmitSchemaFrame.len) := by
  let w : StreamWriter.Window expectedAtArrowEmitSchemaFrame expectedAtArrowEmitStream 0 :=
    .left .self (expectedAtArrowEmitRecordFrame ++ StreamWriter.eos)
  obtain ⟨size, schema, envelope, message, binding, next⟩ :=
    (TimestampStream.readSchema_iff {} expectedAtArrowEmitSchemaFrame expectedAtArrowBinding
      expectedAtArrowEmitSchemaFrame.len).1 expectedAtArrowBinding_schemaFrame_readSchema
  apply (TimestampStream.readSchema_iff ..).2
  refine ⟨size, schema, w.readEnvelope_at (by decide) expectedAtArrowEmitSchemaFrame_wf envelope,
    ?_, binding, next⟩
  rw [w.slice 8 size (by omega)]
  exact message

private theorem expectedAtArrowEmitRecordFrame_readEnvelope :
    readEnvelope {} expectedAtArrowEmitRecordFrame 0 =
      .ok (.metadata expectedAtArrowEmitRecordMetadata.len) := by
  unfold expectedAtArrowEmitRecordFrame
  refine StreamWriter.readEnvelope_of_metadata (by decide) (by decide) (by decide) (by decide) ?_
  exact Nat.le_add_right _ _

/-- The standalone record's metadata and decoded body occur at the Schema
cursor in the assembled stream. The next cursor points to EOS at the exact end. -/
theorem expectedAtArrowBinding_emitStream_batchesWire :
    TimestampStream.BatchesWire {} expectedAtArrowEmitStream expectedAtArrowBinding
      ({} : Limits).batches expectedAtArrowEmitSchemaFrame.len [expectedAtArrowSlots] := by
  let recordWindow :
      StreamWriter.Window expectedAtArrowEmitRecordFrame expectedAtArrowEmitStream
        expectedAtArrowEmitSchemaFrame.len :=
    .right expectedAtArrowEmitSchemaFrame (.left .self StreamWriter.eos)
  have aligned : expectedAtArrowEmitSchemaFrame.len % 8 = 0 := by decide +kernel
  have hrecordEnvelope := recordWindow.readEnvelope_at aligned
    expectedAtArrowEmitRecordFrame_wf expectedAtArrowEmitRecordFrame_readEnvelope
  obtain ⟨batch, length, body, hmessage, hbody, hdecode, hnext⟩ :=
    (TimestampStream.readBatch_iff {} expectedAtArrowEmitRecordFrame expectedAtArrowBinding 0
      expectedAtArrowEmitRecordMetadata.len expectedAtArrowSlots expectedAtArrowEmitRecordFrame.len).1
      expectedAtArrowBinding_emitRecord_readBatch
  have hwholeBatch :
      TimestampStream.readBatch {} expectedAtArrowEmitStream expectedAtArrowBinding
        expectedAtArrowEmitSchemaFrame.len expectedAtArrowEmitRecordMetadata.len =
        .ok (expectedAtArrowSlots,
          expectedAtArrowEmitSchemaFrame.len + expectedAtArrowEmitRecordFrame.len) := by
    apply (TimestampStream.readBatch_iff ..).2
    refine ⟨batch, length, body, ?_, ?_, hdecode, by omega⟩
    · rw [recordWindow.slice 8 expectedAtArrowEmitRecordMetadata.len (by omega)]
      exact hmessage
    · simpa only [Nat.zero_add, Nat.add_assoc] using recordWindow.readBody_at aligned hbody
  let eosWindow :
      StreamWriter.Window StreamWriter.eos expectedAtArrowEmitStream
        (expectedAtArrowEmitSchemaFrame.len + expectedAtArrowEmitRecordFrame.len) :=
    .right expectedAtArrowEmitSchemaFrame (.right expectedAtArrowEmitRecordFrame .self)
  have heos := eosWindow.readEnvelope_at (by decide +kernel)
    (by decide +kernel) (StreamWriter.read_eos {})
  refine TimestampStream.BatchesWire.next hrecordEnvelope hwholeBatch ?_
  refine TimestampStream.BatchesWire.eos heos ?_
  change _ = expectedAtArrowEmitSchemaFrame.len + (expectedAtArrowEmitRecordFrame.len + 8)
  exact Nat.add_assoc ..

/-- The batch reader recovers the nullable slots and stops at EOS. -/
theorem expectedAtArrowBinding_emitStream_readBatches :
    TimestampStream.readBatches {} expectedAtArrowEmitStream expectedAtArrowBinding
      ({} : Limits).batches 0 expectedAtArrowEmitSchemaFrame.len = .ok [expectedAtArrowSlots] :=
  (TimestampStream.readBatches_iff ..).2 expectedAtArrowBinding_emitStream_batchesWire

/-- The native stream reader recovers the original binding and single batch. -/
theorem expectedAtArrowBinding_emitStream_read :
    TimestampStream.read {} expectedAtArrowEmitStream =
      .ok ⟨expectedAtArrowBinding, [expectedAtArrowSlots]⟩ := by
  apply (TimestampStream.read_iff ..).2
  exact ⟨KBytes.wf_append expectedAtArrowEmitSchemaFrame_wf
    (KBytes.wf_append expectedAtArrowEmitRecordFrame_wf (by decide +kernel)),
    expectedAtArrowEmitSchemaFrame.len, expectedAtArrowBinding_emitStream_readSchema,
    expectedAtArrowBinding_emitStream_batchesWire⟩

/-- The checked writer succeeds on the fixture and returns exactly the bytes
accepted by the native reader. -/
theorem expectedAtArrowBinding_emit :
    TimestampStream.Writer.emit {} expectedAtArrowBinding [expectedAtArrowSlots] =
      .ok expectedAtArrowEmitStream :=
  TimestampStream.Writer.emit_of_serialize_of_readback
    expectedAtArrowBinding_serialize expectedAtArrowBinding_emitStream_read

def readAsExpected : Except ProfileError (List PhysicalColumn) → Bool
  | .ok observation => decide (observation = expected)
  | .error _ => false

theorem fixture_read : readAsExpected (readFile fixtureFraming) = true := by
  decide +kernel

private theorem fixture_read_eq : readFile fixtureFraming = .ok expected := by
  have h := fixture_read
  cases read : readFile fixtureFraming with
  | ok observation =>
      simp only [readAsExpected, read, decide_eq_true_eq] at h
      cases h
      exact read
  | error error =>
      simp [readAsExpected, read] at h

/-- The mixed physical reader exposes the first temporal timestamp column as a
typed nullable instant observation without changing the shared lattice carrier. -/
theorem fixture_at_observed :
    (match readFile fixtureFraming with
    | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
    | .error _ => .error (.missingColumn 0)) = .ok expectedAtObserved := by
  rw [fixture_read_eq]
  rfl

/-- Running the direct adapter on the fixture's selected timestamp observation
recovers the exact nullable Arrow writer input used by the stream emitter. -/
theorem fixture_at_toArrowObservation :
    (match readFile fixtureFraming with
    | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation
        .utcOnly 0 columns
    | .error _ => .error (.observe (.missingColumn 0))) = .ok expectedAtArrowObservation := by
  rw [fixture_read_eq]
  rfl

/-- The fixture's exact physical columns, in metadata order: the temporal
metadata (unit and timezone as stored) and the raw stored integers. -/
theorem fixture_wire : ∃ table cells, Wire fixtureFraming table cells expected := by
  have h := fixture_read
  unfold readAsExpected at h
  split at h
  · rename_i observation read
    simp only [decide_eq_true_eq] at h
    rw [← h]
    exact readFile_sound read
  · exact absurd h Bool.false_ne_true

/-- For the native UTC nanosecond `at` stream, the default aggregate row
bound implies the per-batch row and single-field cell bounds. Each batch
contributes a separate record, even when it has no rows. -/
theorem expectedAtArrowBinding_emit_batches (inputs : List (List (Option Int64)))
    (count : inputs.length ≤ ({} : Limits).batches)
    (total : (inputs.map List.length).sum ≤ ({} : ObservationLimits).totalRows) :
    let batches := inputs.map (fun xs => xs.map (Option.map expectedAtArrowBinding.metadata.decode))
    let sizes := inputs.map (fun xs => 160 + 8 * ((xs.length + 63) / 64 + xs.length))
    ∃ records : List KBytes,
      let ipc := expectedAtArrowEmitSchemaFrame ++ records.foldr (· ++ ·) StreamWriter.eos
      records.map KBytes.len = sizes ∧ ipc.len = 152 + sizes.sum ∧
      TimestampStream.Writer.Internal.serialize {} expectedAtArrowBinding batches = .ok ipc ∧
      TimestampStream.readBatches {} ipc expectedAtArrowBinding ({} : Limits).batches 0 144 =
        .ok batches ∧
      TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, batches⟩ ∧
      TimestampStream.Writer.emit {} expectedAtArrowBinding batches = .ok ipc := by
  have rows : ∀ xs ∈ inputs, xs.length ≤ ({} : Limits).rows := by
    intro xs member
    obtain ⟨left, right, eq⟩ := List.append_of_mem member
    rw [eq, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at total
    change xs.length ≤ ({} : ObservationLimits).totalRows
    omega
  obtain ⟨records, _, sizes, len, serialized, frames, read, emitted⟩ :=
    TimestampStream.Writer.emit_batches (binding := expectedAtArrowBinding)
      (schema := expectedAtArrowEmitSchemaFrame) rfl expectedAtArrowBinding_emitSchema
      expectedAtArrowEmitSchemaFrame_wf inputs count rows total
  have schema : expectedAtArrowEmitSchemaFrame.len = 144 := by decide +kernel
  rw [schema] at len frames
  exact ⟨records, sizes, by omega, serialized, (TimestampStream.readBatches_iff ..).2 frames,
    read, emitted⟩

-- No batches produce just the Schema and EOS. One empty record is covered below.
example :
    let ipc := expectedAtArrowEmitSchemaFrame ++ StreamWriter.eos
    ipc.len = 152 ∧ TimestampStream.Writer.emit {} expectedAtArrowBinding [] = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, []⟩ := by
  obtain ⟨records, sizes, len, _, _, read, emitted⟩ :=
    expectedAtArrowBinding_emit_batches [] (by decide) (by decide)
  have empty : records = [] := by simpa using sizes
  subst records
  exact ⟨len, emitted, read⟩

-- Unequal nonempty batches remain separated by an empty record.
example :
    let b := expectedAtArrowBinding
    let batches := [[some (b.metadata.decode (-1)), none], [], [some (b.metadata.decode 0)]]
    ∃ ipc : KBytes, ipc.len = 672 ∧
      TimestampStream.Writer.emit {} b batches = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨b, batches⟩ := by
  obtain ⟨records, _, len, _, _, read, emitted⟩ :=
    expectedAtArrowBinding_emit_batches [[some (-1), none], [], [some 0]] (by decide) (by decide)
  exact ⟨_, len, emitted, read⟩

/-- At the default row bound the UTC nanosecond writer emits one batch,
including when the column is empty. The fixed 312 bytes cover the Schema,
record envelope and metadata, and EOS. -/
theorem expectedAtArrowBinding_emit_oneBatch (xs : List (Option Int64))
    (rows : xs.length ≤ ({} : Limits).rows) :
    let slots := xs.map (Option.map expectedAtArrowBinding.metadata.decode)
    ∃ ipc : KBytes, ipc.len = 312 + 8 * ((xs.length + 63) / 64 + xs.length) ∧
      TimestampStream.Writer.Internal.serialize {} expectedAtArrowBinding [slots] = .ok ipc ∧
      TimestampStream.Writer.emit {} expectedAtArrowBinding [slots] = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, [slots]⟩ := by
  obtain ⟨record, extent, _, serialized, readback, emitted⟩ :=
    TimestampStream.Writer.emit_oneBatch (binding := expectedAtArrowBinding)
      (schema := expectedAtArrowEmitSchemaFrame) rfl expectedAtArrowBinding_emitSchema
      expectedAtArrowEmitSchemaFrame_wf xs rows
  refine ⟨_, ?_, serialized, emitted, readback⟩
  have schema : expectedAtArrowEmitSchemaFrame.len = 144 := by decide +kernel
  change expectedAtArrowEmitSchemaFrame.len + (record.len + 8) = _
  omega

-- A zero-length column still produces and reads back one record.
example : ∃ ipc : KBytes, ipc.len = 312 ∧
    TimestampStream.Writer.emit {} expectedAtArrowBinding [[]] = .ok ipc ∧
    TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, [[]]⟩ := by
  obtain ⟨ipc, size, _, written, read⟩ := expectedAtArrowBinding_emit_oneBatch [] (by decide)
  exact ⟨ipc, size, written, read⟩

-- The ninth slot is present after an absent eighth slot, across the byte boundary.
example :
    let xs : List (Option Int64) :=
      [some (-1), none, none, none, none, none, none, none, some Int64.maxValue]
    let column := xs.map (Option.map expectedAtArrowBinding.metadata.decode)
    let bitmap := Writer.emitBitmap column
    bitmap.len = 2 ∧ Body.validAt bitmap 7 = some false ∧ Body.validAt bitmap 8 = some true ∧
      ∃ ipc : KBytes, ipc.len = 392 ∧
        TimestampStream.Writer.emit {} expectedAtArrowBinding [column] = .ok ipc ∧
        TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, [column]⟩ := by
  intro xs column bitmap
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  obtain ⟨ipc, size, _, written, read⟩ := expectedAtArrowBinding_emit_oneBatch xs (by decide)
  rw [show xs.length = 9 by rfl] at size
  exact ⟨ipc, size, written, read⟩

/-- With the UTC nanosecond Schema for `at`, all three-slot patterns produce
a 344-byte stream. The bitmap takes one byte even for an all-present batch. -/
theorem expectedAtArrowBinding_emit_threeRow (xs : List (Option Int64)) (rows : xs.length = 3) :
    let slots := xs.map (Option.map expectedAtArrowBinding.metadata.decode)
    ∃ ipc : KBytes, ipc.len = 344 ∧
      TimestampStream.Writer.Internal.serialize {} expectedAtArrowBinding [slots] = .ok ipc ∧
      TimestampStream.Writer.emit {} expectedAtArrowBinding [slots] = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, [slots]⟩ := by
  obtain ⟨ipc, len, facts⟩ := expectedAtArrowBinding_emit_oneBatch xs (by rw [rows]; decide)
  rw [rows] at len
  exact ⟨ipc, len, facts⟩

-- Absent slots and present zeros have identical value words. The writer and
-- reader must distinguish the two streams by validity.
example :
    let b := expectedAtArrowBinding
    let zeros := [some (b.metadata.decode 0), some (b.metadata.decode 0), some (b.metadata.decode 0)]
    ∃ absent present : KBytes, absent.len = 344 ∧ present.len = 344 ∧ absent ≠ present ∧
      TimestampStream.Writer.emit {} b [[none, none, none]] = .ok absent ∧
      TimestampStream.read {} absent = .ok ⟨b, [[none, none, none]]⟩ ∧
      TimestampStream.Writer.emit {} b [zeros] = .ok present ∧
      TimestampStream.read {} present = .ok ⟨b, [zeros]⟩ := by
  obtain ⟨a, lenA, _, writtenA, readA⟩ :=
    expectedAtArrowBinding_emit_threeRow [none, none, none] rfl
  obtain ⟨p, lenP, _, writtenP, readP⟩ :=
    expectedAtArrowBinding_emit_threeRow [some 0, some 0, some 0] rfl
  refine ⟨a, p, lenA, lenP, ?_, writtenA, readA, writtenP, readP⟩
  intro same
  rw [same, readP] at readA
  have counts := congrArg (fun s : TimestampStream.Stream =>
    s.batches.map (List.countP Option.isNone)) (Except.ok.inj readA)
  exact (by decide +kernel : [0] ≠ [3]) counts

private theorem adapt_at {columns : List PhysicalColumn} {index : Nat} {xs : List (Option Int64)}
    (selected : columns[index]? = some ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
      (xs.map (Option.map Fixed.Scalar.int64))⟩) :
    TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation .utcOnly index columns =
      .ok ⟨expectedAtArrowBinding, xs.map (Option.map expectedAtArrowBinding.metadata.decode)⟩ := by
  let instant (n : Int64) := (Numeric.Timestamp.Ticks.ofInt64 .utcInstant .nanosecond n).denote
  have roundtrip (n : Int64) :
      TimeSeriesTimestamp.Arrow.encodeInt64 .utcOnly expectedAtArrowBinding.metadata (instant n) =
        .ok n :=
    TimeSeriesTimestamp.Arrow.encodeInt64_eq_ok_iff.mpr ⟨⟨"UTC", rfl⟩, rfl⟩
  have observe (raw : List (Option Int64)) (i : Nat) :
      TimeSeriesTimestamp.FeatherV1.observeTimestampCells .nanosecond i
        (raw.map (Option.map Fixed.Scalar.int64)) = .ok (raw.map (Option.map instant)) := by
    induction raw generalizing i with
    | nil => rfl
    | cons head tail ih =>
      cases head <;> simp [TimeSeriesTimestamp.FeatherV1.observeTimestampCells, ih, instant]
  have encode (raw : List (Option Int64)) (i : Nat) :
      TimeSeriesTimestamp.FeatherV1.toArrowSlots .utcOnly expectedAtArrowBinding i
        (raw.map (Option.map instant)) =
        .ok (raw.map (Option.map expectedAtArrowBinding.metadata.decode)) := by
    induction raw generalizing i with
    | nil => rfl
    | cons head tail ih =>
      cases head <;> simp [TimeSeriesTimestamp.FeatherV1.toArrowSlots, ih, roundtrip,
        Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have observed : TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly index columns =
      .ok ⟨"at", .timestamp 3 "UTC", xs.map (Option.map instant)⟩ := by
    unfold TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt
    rw [selected]
    change ((do
      let cells ← TimeSeriesTimestamp.FeatherV1.observeTimestampCells .nanosecond 0
        (xs.map (Option.map Fixed.Scalar.int64))
      return (⟨"at", .timestamp 3 "UTC", cells⟩ : TimeSeriesTimestamp.FeatherV1.TimestampColumnObservation)
      ).mapError _) = _
    rw [observe]
    rfl
  unfold TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation
  rw [observed]
  change (do
    let slots ← TimeSeriesTimestamp.FeatherV1.toArrowSlots .utcOnly expectedAtArrowBinding 0
      (xs.map (Option.map instant))
    return (⟨expectedAtArrowBinding, slots⟩ : TimestampBatch.Observation)) = _
  rw [encode]
  rfl

/-- Under default limits and UTC-only policy, an indexed mixed Feather V1
witness for the bounded `at` column suffices for exact IPC wrapper success.
Every null position and signed Int64 value is preserved. -/
theorem wire_at_oneBatch_toArrowIpc {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {cells : List Cells} {columns : List PhysicalColumn}
    {index : Nat} {xs : List (Option Int64)}
    (wire : Wire framing table cells columns) (rows : xs.length ≤ ({} : Limits).rows)
    (selected : columns[index]? = some ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
      (xs.map (Option.map Fixed.Scalar.int64))⟩) :
    let slots := xs.map (Option.map expectedAtArrowBinding.metadata.decode)
    ∃ ipc : KBytes, ipc.len = 312 + 8 * ((xs.length + 63) / 64 + xs.length) ∧
      TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc {} .utcOnly index framing = .ok ipc ∧
      TimestampStream.Writer.emit {} expectedAtArrowBinding [slots] = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, [slots]⟩ := by
  obtain ⟨ipc, len, _, emitted, readback⟩ := expectedAtArrowBinding_emit_oneBatch xs rows
  refine ⟨ipc, len, ?_, emitted, readback⟩
  simp [TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc,
    readFile_complete wire, adapt_at selected, emitted, Except.mapError, Bind.bind, Except.bind]

/-- Under default limits and UTC-only policy, an indexed mixed Feather V1
witness for the three-row `at` column suffices for exact IPC wrapper success.
Every null position and signed Int64 value is preserved. -/
theorem wire_at_threeRow_toArrowIpc {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {cells : List Cells} {columns : List PhysicalColumn}
    {index : Nat} {xs : List (Option Int64)}
    (wire : Wire framing table cells columns) (rows : xs.length = 3)
    (selected : columns[index]? = some ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
      (xs.map (Option.map Fixed.Scalar.int64))⟩) :
    let slots := xs.map (Option.map expectedAtArrowBinding.metadata.decode)
    ∃ ipc : KBytes, ipc.len = 344 ∧
      TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc {} .utcOnly index framing = .ok ipc ∧
      TimestampStream.Writer.emit {} expectedAtArrowBinding [slots] = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, [slots]⟩ := by
  obtain ⟨ipc, len, facts⟩ :=
    wire_at_oneBatch_toArrowIpc (xs := xs) wire (by rw [rows]; decide) selected
  rw [rows] at len
  exact ⟨ipc, len, facts⟩

/-- An independent mixed Feather V1 file witness suffices at any column index
with this physical shape. The two stored Int64 values may be arbitrary.
Under the UTC-only policy and default limits, the wrapper emits the same
344-byte stream as the checked writer and the native reader recovers both
ticks and the middle null. -/
theorem wire_at_middleNull_toArrowIpc {input : KBytes} {framing : LegacyFraming input}
    {table : Table} {cells : List Cells} {columns : List PhysicalColumn}
    {index : Nat} {x y : Int64}
    (wire : Wire framing table cells columns)
    (selected : columns[index]? = some ⟨"at", .int64, .temporal (.timestamp 3 "UTC")
      [some (.int64 x), none, some (.int64 y)]⟩) :
    let slots := [some (expectedAtArrowBinding.metadata.decode x), none,
      some (expectedAtArrowBinding.metadata.decode y)]
    ∃ ipc : KBytes, ipc.len = 344 ∧
      TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc {} .utcOnly index framing = .ok ipc ∧
      TimestampStream.Writer.emit {} expectedAtArrowBinding [slots] = .ok ipc ∧
      TimestampStream.read {} ipc = .ok ⟨expectedAtArrowBinding, [slots]⟩ :=
  wire_at_threeRow_toArrowIpc (xs := [some x, none, some y]) wire rfl selected

/-- The mixed temporal fixture generates the exact previously certified byte tree. -/
theorem fixture_at_toArrowIpc :
    TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc {} .utcOnly 0 fixtureFraming =
      .ok expectedAtArrowEmitStream ∧ expectedAtArrowEmitStream.len = 344 := by
  obtain ⟨table, cells, wire⟩ := fixture_wire
  obtain ⟨ipc, len, wrapped, emitted, _⟩ :=
    wire_at_middleNull_toArrowIpc (index := 0) (x := -1) (y := 1700000000123456789) wire rfl
  have eq : ipc = expectedAtArrowEmitStream :=
    Except.ok.inj (emitted.symm.trans expectedAtArrowBinding_emit)
  exact eq ▸ ⟨wrapped, len⟩

/-- Every successful wrapper emission on this fixture reads back as the original
binding and batch. `fixture_at_toArrowIpc` supplies an exact successful emission. -/
theorem fixture_at_toArrowIpc_readback {arrowWire : KBytes}
    (h : TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc {}
      .utcOnly 0 fixtureFraming = .ok arrowWire) :
    Formats.Arrow.TimestampStream.read {} arrowWire =
      .ok ⟨expectedAtArrowBinding, [expectedAtArrowSlots]⟩ := by
  obtain ⟨table, cells, wire⟩ := fixture_wire
  obtain ⟨arrowObservation, tz, hreadback, hadapt, observed, hobs, hname, hnullable,
    hmd, htz, hcells⟩ :=
    TimeSeriesTimestamp.FeatherV1.emitTimestampColumnAtToArrowIpc_readback wire h
  have hfixtureAdapt :
      TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAtToArrowObservation
        .utcOnly 0 expected = .ok expectedAtArrowObservation := by
    simpa [fixture_read_eq] using fixture_at_toArrowObservation
  rw [hfixtureAdapt] at hadapt
  injection hadapt with harrow
  cases harrow
  simpa [expectedAtArrowObservation] using hreadback

/-- Instantiating the cross-format agreement theorem on the fixture yields the
same policy split as the public statement: either the checked Arrow metadata is
accepted and Feather returns the Arrow-observed instants, or the same metadata
rejection is surfaced on the Feather side. -/
theorem fixture_arrow_slots_agreement :
    match TimeSeriesTimestamp.Arrow.checkInstantMetadata .utcOnly expectedAtArrowBinding.metadata with
    | .ok _ =>
        (match readFile fixtureFraming with
        | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
        | .error _ => .error (.missingColumn 0)) =
          .ok ⟨"at", .timestamp 3 "UTC",
            expectedAtArrowSlots.map
              (Option.map fun ticks => (⟨ticks.denote.ticks⟩ : TimeSeriesTimestamp.Instant))⟩
    | .error err =>
        (match readFile fixtureFraming with
        | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
        | .error _ => .error (.missingColumn 0)) =
          .error (.column 0 (.metadata err)) := by
  rcases fixture_wire with ⟨table, cells, wire⟩
  exact
    (TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt_readFile_agrees_with_arrowSlots
      (framing := fixtureFraming) (policy := .utcOnly) (index := 0)
      (table := table) (cells := cells) (observation := expected)
      (name := "at") (temporal := .timestamp 3 "UTC")
      (rawCells := [some (.int64 (-1)), none, some (.int64 1700000000123456789)])
      (binding := expectedAtArrowBinding) (slots := expectedAtArrowSlots)
      wire rfl rfl
      (by
        constructor
        · rfl
        · constructor
          · trivial
          · constructor
            · rfl
            · constructor))

/-- Semantic agreement only: the fixture's first Feather V1 timestamp column and
one checked Arrow timestamp observation with the same lifted metadata and ordered
nullable signed ticks produce the same ordered nullable `Instant`s. This is not a
verified Feather ↔ Arrow byte transcoder. -/
theorem fixture_at_observed_agrees_with_arrow_slots :
    (match readFile fixtureFraming with
    | .ok columns => TimeSeriesTimestamp.FeatherV1.observeTimestampColumnAt .utcOnly 0 columns
    | .error _ => .error (.missingColumn 0)) = .ok expectedAtObserved := by
  exact fixture_at_observed

/-- The CATEGORY profile reads the same temporal metadata, and then rejects
the first column: it admits no temporal column. -/
theorem category_rejects_temporal :
    (match Category.readFile fixtureFraming with
      | .error (.temporal 0) => true
      | _ => false) = true := by
  decide +kernel

end Silmaril.Formats.Feather.V1.Physical.TemporalExamples
