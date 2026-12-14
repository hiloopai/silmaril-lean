module

public import Silmaril.Formats.Arrow.TimestampStream.Writer.Defs
import Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer.RoundTrip
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Thms
import Silmaril.Formats.Arrow.MetadataWriter.Record.Thms
import Silmaril.Formats.Arrow.StreamWriter.Thms
import Silmaril.Formats.Arrow.StreamWriter.Window.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Thms
import Silmaril.Formats.Arrow.TimestampBatch.Writer.Thms
import Silmaril.Formats.Arrow.TimestampStream.Thms
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Formats.Arrow.Writer.Packed.Thms
import Silmaril.Formats.Parquet.Plain.Thms
import Silmaril.Numeric.Timestamp.Thms
import Silmaril.Prelude.Bytes.Equiv.Thms

/-! Recover a nullable timestamp column from the actual packed buffers, then
transport the record read to the Schema cursor of a one-batch stream. -/

public section

namespace Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer

open Silmaril.Formats Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.TimestampStream.Writer
open Silmaril.Numeric.Timestamp (Ticks)

private theorem place_from {b : TimestampBatch.Binding} (bitmap : KBytes)
    (column : TimestampBatch.Column b) (start : Nat)
    (bits : ∀ i (hi : i < column.length),
      Body.validAt bitmap (start + i) = some column[i].isSome) :
    ((column.map (·.getD ⟨0⟩)).zipIdx start).mapM (TimestampBatch.place bitmap) =
      .ok column := by
  induction column generalizing start with
  | nil => rfl
  | cons head tail ih =>
    have first : Body.validAt bitmap start = some head.isSome := bits 0 (by simp)
    have placed : TimestampBatch.place (binding := b) bitmap (head.getD ⟨0⟩, start) =
        .ok head := by
      unfold TimestampBatch.place
      rw [first]
      cases head <;> rfl
    have rest := ih (start + 1) (by
      intro i hi
      rw [Nat.add_assoc, Nat.add_comm 1 i]
      exact bits (i + 1) (by simp [hi]))
    rw [List.map_cons, List.zipIdx_cons, List.mapM_cons, placed, rest]
    rfl

theorem place_of_bitmap_bytes {binding : TimestampBatch.Binding}
    (column : TimestampBatch.Column binding) (bitmap : KBytes)
    (wf : bitmap.wf = true) (same : bitmap.toList = (Arrow.Writer.emitBitmap column).toList) :
    (column.map (·.getD ⟨0⟩)).zipIdx.mapM (TimestampBatch.place bitmap) = .ok column := by
  have valid : (Arrow.Writer.emitBitmap column).wf = true := Arrow.Writer.emitWords_wf _ _
  apply place_from
  intro i hi
  rw [Nat.zero_add, ← Arrow.Writer.emitBitmap_valid _ i hi]
  unfold Body.validAt
  rw [KBytes.len_eq_of_equiv wf valid same, KBytes.get?_congr wf valid same]

private def slots (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    TimestampBatch.Column b := xs.map (Option.map b.metadata.decode)

private def words (xs : List (Option Int64)) := xs.map (·.getD 0)
private def values (xs : List (Option Int64)) := Parquet.Plain.encodeInt64 (words xs)
private def payload (xs : List (Option Int64)) :=
  Arrow.Writer.emitWords 1 ((values xs).data.toList.map UInt8.toNat)

private theorem filled (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    (slots b xs).map (·.getD ⟨0⟩) = (words xs).map b.metadata.decode := by
  simp only [slots, words, List.map_map]
  apply List.map_congr_left
  intro x _
  cases x <;> rfl

private theorem encode (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    b.metadata.encodeBufferLE ((slots b xs).map (·.getD ⟨0⟩)) = .ok (values xs) := by
  have encodeWords (ws : List Int64) :
      (ws.map b.metadata.decode).mapM (fun t => t.toInt64 b.metadata.unit) = .ok ws := by
    induction ws with
    | nil => rfl
    | cons v vs ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      simp [ColumnarTimestamp.Arrow.Metadata.decode, Ticks.toInt64_ofInt64, Bind.bind, Except.bind,
        Pure.pure, Except.pure]
  rw [filled]
  unfold ColumnarTimestamp.Arrow.Metadata.encodeBufferLE ColumnarTimestamp.Wire.encodeLE
  rw [encodeWords]
  rfl

-- The writer traverses the ByteArray, while the decoder observes its data array.
private theorem bytes_list (a : ByteArray) : a.toList = a.data.toList := by
  have loop (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop a i r = r.reverse ++ a.data.toList.drop i := by
    fun_induction ByteArray.toList.loop a i r with
    | case1 i r h ih =>
      have hi : i < a.data.toList.length := by simpa using h
      rw [ih, List.drop_eq_getElem_cons hi]
      simp [ByteArray.get!, getElem!_pos, h]
    | case2 i r h =>
      have hi : a.data.toList.length ≤ i := by simpa using Nat.le_of_not_lt h
      simp [List.drop_eq_nil_of_le hi]
  simpa [ByteArray.toList] using loop 0 []

private theorem payload_len (xs : List (Option Int64)) : (payload xs).len = 8 * xs.length := by
  rw [payload, Arrow.Writer.emitWords_length, Nat.one_mul, List.length_map, bytes_list]
  change (values xs).toList.length = _
  rw [Bytes.length_toList, values, Parquet.Plain.encodeInt64, Parquet.Plain.encodeWords,
    Bytes.length_ofList]
  simp [Parquet.Plain.writeUInt64Word, KBytes.unpack, words, Function.comp_def]
  induction xs <;> simp_all [Nat.mul_succ, Nat.add_comm]

private def pieces (b : TimestampBatch.Binding) (xs : List (Option Int64)) :=
  [Arrow.Writer.emitBitmap (slots b xs), payload xs]

private def packed (b : TimestampBatch.Binding) (xs : List (Option Int64)) :=
  Arrow.Writer.packBuffers 0 (pieces b xs)

private theorem pieces_wf (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    ∀ piece ∈ pieces b xs, piece.wf = true := by
  simp [pieces, Arrow.Writer.emitBitmap, payload, Arrow.Writer.emitWords_wf]

private def validityBytes (n : Nat) := (n + 7) / 8
private def dataOffset (n : Nat) := validityBytes n + Arrow.Writer.padding (validityBytes n)
private def bodySize (n : Nat) := dataOffset n + 8 * n

private theorem bodySize_eq (n : Nat) : bodySize n = 8 * ((n + 63) / 64 + n) := by
  unfold bodySize dataOffset validityBytes Arrow.Writer.padding
  omega

private theorem size_bound {n : Nat} (rows : n ≤ ({} : Limits).rows) :
    bodySize n ≤ ({} : Limits).bodyBytes := by
  rw [bodySize_eq]
  change n ≤ 1048576 at rows
  change _ ≤ 67108864
  omega

private def batch (xs : List (Option Int64)) : RecordBatch :=
  let n := xs.length
  ⟨n, [⟨n, xs.countP Option.isNone⟩], [⟨0, validityBytes n⟩, ⟨dataOffset n, 8 * n⟩]⟩

private def message (xs : List (Option Int64)) : Message :=
  ⟨.recordBatch (batch xs), bodySize xs.length⟩

private def metadata (xs : List (Option Int64)) :=
  MetadataWriter.Wire.batchBytes (batch xs) (bodySize xs.length)

private theorem null_count (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    (slots b xs).countP Option.isNone = xs.countP Option.isNone := by
  simp [slots, Function.comp_def]

private theorem metadata_emit (xs : List (Option Int64)) (rows : xs.length ≤ ({} : Limits).rows) :
    MetadataWriter.emit {} (message xs) = .ok (metadata xs) := by
  have count := List.countP_le_length (l := xs) (p := Option.isNone)
  have size := size_bound rows
  change xs.length ≤ 1048576 at rows
  change bodySize xs.length ≤ 67108864 at size
  have offset : validityBytes xs.length ≤ dataOffset xs.length := Nat.le_add_right ..
  have total : bodySize xs.length = dataOffset xs.length + 8 * xs.length := rfl
  have domain : MetadataWriter.checkDomain {} (message xs) = .ok () := by
    simp (disch := omega) [MetadataWriter.checkDomain, message, batch, ite_eq_right,
      Pure.pure, Except.pure]
  have serialized : MetadataWriter.serialize {} (message xs) = .ok (metadata xs) := by
    unfold MetadataWriter.serialize
    rw [domain]
    rfl
  exact MetadataWriter.emit_of_serialize_of_readback serialized
    (MetadataWriter.readMessage_record_of_serialize serialized)

private theorem body_len (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    (packed b xs).2.len = bodySize xs.length := by
  rw [packed, Arrow.Writer.packBuffers_length]
  simp [pieces, Arrow.Writer.emitBitmap_length, slots, payload_len, bodySize, dataOffset,
    validityBytes, Arrow.Writer.padding]

private theorem buffers (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    (packed b xs).1 = (batch xs).buffers := by
  simp [packed, pieces, Arrow.Writer.packBuffers, Arrow.Writer.emitBitmap_length, slots,
    payload_len, batch, validityBytes, dataOffset]

private theorem body_slices (b : TimestampBatch.Binding) (xs : List (Option Int64)) :
    let body := (packed b xs).2
    body.slice 0 (validityBytes xs.length) ≈ Arrow.Writer.emitBitmap (slots b xs) ∧
      (body.slice (dataOffset xs.length) (8 * xs.length)).toByteArray = (values xs).data := by
  let body := (packed b xs).2
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b xs)
  have len : body.len = dataOffset xs.length + 8 * xs.length := body_len b xs
  have offset : validityBytes xs.length ≤ dataOffset xs.length := Nat.le_add_right ..
  have h : Arrow.Writer.PackedWire body.toList 0 (pieces b xs) (packed b xs).1 :=
    Arrow.Writer.packBuffers_exact _ (pieces_wf b xs)
  rw [buffers b xs] at h
  simp only [Arrow.Writer.PackedWire, pieces, batch, Arrow.Writer.emitBitmap_length,
    payload_len, slots, List.length_map, Nat.zero_add] at h
  obtain ⟨_, bitmap, _, data, _⟩ := h
  constructor
  · change (body.slice 0 (validityBytes xs.length)).toList = _
    rw [KBytes.toList_slice _ _ _ wf (by omega)]
    exact bitmap
  · apply ByteArray.ext
    apply Array.toList_inj.mp
    change (body.slice (dataOffset xs.length) (8 * xs.length)).toList = _
    rw [KBytes.toList_slice _ _ _ wf (by omega)]
    change (body.toList.drop (dataOffset xs.length)).take (8 * xs.length) = (payload xs).toList at data
    rw [data, payload, Arrow.Writer.emitBytes_bytes, bytes_list]

private theorem decode_body (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length ≤ ({} : Limits).rows) (nullable : b.nullable = true) :
    TimestampBatch.decodeBatch {} b (message xs) (packed b xs).2 = .ok (slots b xs) := by
  let body := (packed b xs).2
  let bitmap := body.slice 0 (validityBytes xs.length)
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b xs)
  have len : body.len = bodySize xs.length := body_len b xs
  have fit : BuffersFit (bodySize xs.length) 0 (batch xs).buffers := by
    rw [← buffers b xs, ← body_len b xs]
    exact Arrow.Writer.packBuffers_fits _
  have wfBitmap : bitmap.wf = true := KBytes.wf_slice body 0 _ wf (by
    rw [len]
    exact fit.1.2.2)
  obtain ⟨bits, data⟩ := body_slices b xs
  have size : bitmap.len = validityBytes xs.length := by
    have valid : (Arrow.Writer.emitBitmap (slots b xs)).wf = true := Arrow.Writer.emitWords_wf _ _
    rw [KBytes.len_eq_of_equiv wfBitmap valid bits]
    simp [Arrow.Writer.emitBitmap_length, slots, validityBytes]
  have extent : Body.BitmapExtent bitmap xs.length := by
    right
    rw [size, validityBytes]
    omega
  have view : TimestampBatch.batchView {} b (message xs) body =
      .ok ⟨⟨xs.length, xs.countP Option.isNone⟩, bitmap, values xs⟩ := by
    have aligned : bodySize xs.length % 8 = 0 := by rw [bodySize_eq]; omega
    have budget := size_bound rows
    change (body.slice (dataOffset xs.length) (8 * xs.length)).toByteArray = _ at data
    unfold batch at fit
    simp [TimestampBatch.batchView, message, batch, wf, len, nullable, List.countP_le_length,
      Body.sliceBuffer, bitmap, data, fit, extent, aligned, Nat.not_lt.mpr rows, Nat.not_lt.mpr budget]
  have decoded : b.metadata.decodeBufferLE xs.length (values xs) =
      .ok ((slots b xs).map (·.getD ⟨0⟩)) := by
    have h := Parquet.Plain.decodeInt64_encodeInt64 (words xs)
    have count : (words xs).length = xs.length := List.length_map ..
    rw [count] at h
    unfold ColumnarTimestamp.Arrow.Metadata.decodeBufferLE ColumnarTimestamp.Wire.decodeLE
    rw [values, h, filled]
    rfl
  have placed := place_of_bitmap_bytes (slots b xs) bitmap wfBitmap bits
  change TimestampBatch.decodeBatch {} b (message xs) body = _
  unfold TimestampBatch.decodeBatch
  rw [view]
  simp [decoded, placed, null_count, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private def frame (b : TimestampBatch.Binding) (xs : List (Option Int64)) :=
  let md := metadata xs
  StreamWriter.envelopeBytes md.len ++ (md ++ (packed b xs).2)

private theorem record_emit (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length ≤ ({} : Limits).rows) (nullable : b.nullable = true) :
    TimestampBatch.Writer.emitRecord {} b (slots b xs) = .ok (frame b xs) := by
  have count : (slots b xs).length = xs.length := List.length_map ..
  apply TimestampBatch.Writer.emitRecord_of_encodedValues
    (encoded := values xs) (metadata := metadata xs)
    (by decide) (by rw [count]; exact rows) (.inl nullable) (encode b xs)
    (by rw [count]; exact payload_len xs)
    (by rw [count]; exact size_bound rows)
  change MetadataWriter.emit {} ⟨.recordBatch ⟨_, [⟨_, _⟩], (packed b xs).1⟩,
    (packed b xs).2.len⟩ = .ok (metadata xs)
  rw [buffers, body_len, count, null_count]
  exact metadata_emit xs rows

private theorem record_at (b : TimestampBatch.Binding) (xs : List (Option Int64))
    (rows : xs.length ≤ ({} : Limits).rows) (nullable : b.nullable = true)
    {wire : KBytes} {start : Nat}
    (w : StreamWriter.Window (frame b xs) wire start) (aligned : start % 8 = 0) :
    (frame b xs).wf = true ∧ (frame b xs).len = 160 + bodySize xs.length ∧
      readEnvelope {} wire start = .ok (.metadata 152) ∧
      TimestampStream.readBatch {} wire b start 152 =
        .ok (slots b xs, start + (160 + bodySize xs.length)) := by
  let body := (packed b xs).2
  have wf : body.wf = true := Arrow.Writer.packBuffers_wf 0 _ (pieces_wf b xs)
  have len : body.len = bodySize xs.length := body_len b xs
  have checked : StreamWriter.checkBody {} (message xs) body = .ok () := by
    have padded : bodySize xs.length % 8 = 0 := by rw [bodySize_eq]; omega
    simp [StreamWriter.checkBody, message, len, wf, padded, Nat.not_lt.mpr (size_bound rows)]
  have framed : StreamWriter.emitFrame {} (message xs) body = .ok (frame b xs) :=
    StreamWriter.emitFrame_of_metadata checked (metadata_emit xs rows)
  obtain ⟨fwf, flen, env, msg, raw, read, same⟩ := StreamWriter.emitFrame_exact framed
  change (frame b xs).len = 160 + bodySize xs.length at flen
  change readBody {} (frame b xs) 160 (bodySize xs.length) = .ok raw at read
  have rawWf : raw.wf = true := by
    obtain ⟨_, _, _, bound, eq⟩ := (readBody_iff ..).1 read
    rw [eq]
    exact KBytes.wf_slice _ _ _ fwf bound
  refine ⟨fwf, flen, w.readEnvelope_at aligned fwf env, (TimestampStream.readBatch_iff ..).2 ?_⟩
  refine ⟨batch xs, bodySize xs.length, raw, ?_, ?_, ?_, by omega⟩
  · rw [w.slice 8 152 (by omega)]
    exact msg
  · rw [Nat.add_assoc]
    exact w.readBody_at aligned read
  · exact TimestampBatch.decodeBatch_congr wf rawWf same.symm (decode_body b xs rows nullable)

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
      TimestampStream.readBatch {} wire binding 0 152 = .ok (column, wire.len) := by
  have parts : TimestampBatch.Writer.encodeParts binding (slots binding xs) =
      .ok (pieces binding xs) := by
    unfold TimestampBatch.Writer.encodeParts
    rw [encode]
    rfl
  obtain ⟨validity, data⟩ := body_slices binding xs
  obtain ⟨_, len, envelope, decoded⟩ := record_at binding xs rows nullable .self rfl
  rw [Nat.zero_add, ← len] at decoded
  have bitmapLen : (Arrow.Writer.emitBitmap (slots binding xs)).len = validityBytes xs.length := by
    simp [Arrow.Writer.emitBitmap_length, slots, validityBytes]
  have md := metadata_emit xs rows
  have mdLen : (metadata xs).len = 152 := (MetadataWriter.emit_exact md).2.2.1
  exact ⟨parts, bitmapLen, Arrow.Writer.padding_aligned _, payload_len xs, buffers binding xs,
    body_len binding xs, validity, data, md, mdLen, record_emit binding xs rows nullable, len,
    envelope, decoded⟩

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
      emit {} binding [column] = .ok wire := by
  let column := slots binding xs
  let record := frame binding xs
  let wire := schema ++ (record ++ StreamWriter.eos)
  have emitted : TimestampBatch.Writer.emitRecord {} binding column = .ok record :=
    record_emit binding xs rows nullable
  have serialized : Internal.serialize {} binding [column] = .ok wire := by
    have budget : Body.checkBudget {} 1 column.length = .ok () := by
      have count : column.length = xs.length := List.length_map ..
      change xs.length ≤ 1048576 at rows
      simp (disch := omega) [Body.checkBudget, count, ite_eq_right]
    simp [Internal.serialize, budget, written, Internal.emitRecord, emitted,
      Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure, wire]
  obtain ⟨size, fields, envelope, msg, bound, next⟩ :=
    (TimestampStream.readSchema_iff ..).1 (emitSchema_readback written)
  have aligned : schema.len % 8 = 0 := by
    obtain ⟨_, _, _, _, _, _, padded, _⟩ := (readEnvelope_iff _ _ _ _ wf).1 envelope
    omega
  have head : TimestampStream.readSchema {} wire = .ok (binding, schema.len) := by
    let w : StreamWriter.Window schema wire 0 := .left .self (record ++ StreamWriter.eos)
    apply (TimestampStream.readSchema_iff ..).2
    refine ⟨size, fields, w.readEnvelope_at (by decide) wf envelope, ?_, bound, next⟩
    rw [w.slice 8 size (by omega)]
    exact msg
  let w : StreamWriter.Window record wire schema.len := .right schema (.left .self StreamWriter.eos)
  obtain ⟨recordWf, extent, envelope, decoded⟩ := record_at binding xs rows nullable w aligned
  change record.len = 160 + bodySize xs.length at extent
  rw [← extent] at decoded
  rw [bodySize_eq] at extent
  have eosWf : StreamWriter.eos.wf = true := by decide
  have suffix : TimestampStream.BatchesWire {} wire binding ({} : Limits).batches
      schema.len [column] := by
    let endWindow : StreamWriter.Window StreamWriter.eos wire (schema.len + record.len) :=
      .right schema (.right record .self)
    have eos := endWindow.readEnvelope_at (by omega) eosWf (StreamWriter.read_eos {})
    refine .next envelope decoded (.eos eos ?_)
    exact Nat.add_assoc schema.len record.len 8
  have readback : TimestampStream.read {} wire = .ok ⟨binding, [column]⟩ :=
    (TimestampStream.read_iff ..).2
      ⟨KBytes.wf_append wf (KBytes.wf_append recordWf eosWf), schema.len, head, suffix⟩
  exact ⟨record, extent, emitted, serialized, readback,
    emit_of_serialize_of_readback serialized readback⟩

end Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer
