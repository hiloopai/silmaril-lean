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

/-! Recover each nullable timestamp column from its packed buffers, then
read the ordered record suffix of the stream through the final EOS. -/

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

private def recordSize (xs : List (Option Int64)) :=
  160 + 8 * ((xs.length + 63) / 64 + xs.length)

private def suffix (b : TimestampBatch.Binding) (inputs : List (List (Option Int64))) :=
  (inputs.map (frame b)).foldr (· ++ ·) StreamWriter.eos

private theorem emit_records (b : TimestampBatch.Binding) (nullable : b.nullable = true)
    (inputs : List (List (Option Int64))) (rows : ∀ xs ∈ inputs, xs.length ≤ ({} : Limits).rows)
    (index : Nat) :
    (((inputs.map (slots b)).zipIdx index).mapM fun (col, i) => Internal.emitRecord {} b col i) =
      .ok (inputs.map (frame b)) := by
  induction inputs generalizing index with
  | nil => rfl
  | cons xs rest ih =>
    have emitted := record_emit b xs (rows xs (by simp)) nullable
    have tail := ih (fun ys hy => rows ys (by simp [hy])) (index + 1)
    rw [List.map_cons, List.zipIdx_cons, List.mapM_cons, tail]
    simp [Internal.emitRecord, emitted, Except.mapError, Bind.bind, Except.bind,
      Pure.pure, Except.pure]

-- Keep both windows in the original carrier, including when the current
-- suffix is several levels down the right side of the byte tree.
private theorem split_window {front rest whole : KBytes} {start : Nat}
    (w : StreamWriter.Window (front ++ rest) whole start) :
    StreamWriter.Window front whole start ∧
      StreamWriter.Window rest whole (start + front.len) := by
  induction w with
  | self =>
    exact ⟨.left .self rest, by simpa using StreamWriter.Window.right front (.self (part := rest))⟩
  | left _ back ih => exact ⟨.left ih.1 back, .left ih.2 back⟩
  | right prefixFrame _ ih =>
    refine ⟨.right prefixFrame ih.1, ?_⟩
    simpa only [Nat.add_assoc] using StreamWriter.Window.right prefixFrame ih.2

-- The end equation is essential. A window alone could admit trailing bytes
-- after EOS. Each step reuses the framed decode from record_layout.
private theorem read_suffix (b : TimestampBatch.Binding) (nullable : b.nullable = true)
    (inputs : List (List (Option Int64))) (rows : ∀ xs ∈ inputs, xs.length ≤ ({} : Limits).rows)
    {wire : KBytes} {start fuel : Nat} (enough : inputs.length ≤ fuel)
    (w : StreamWriter.Window (suffix b inputs) wire start)
    (aligned : start % 8 = 0) (last : start + (suffix b inputs).len = wire.len) :
    (suffix b inputs).wf = true ∧
      (inputs.map (frame b)).map KBytes.len = inputs.map recordSize ∧
      (suffix b inputs).len = (inputs.map recordSize).sum + 8 ∧
      TimestampStream.BatchesWire {} wire b fuel start (inputs.map (slots b)) := by
  induction inputs generalizing start fuel with
  | nil =>
    have wf : StreamWriter.eos.wf = true := by decide
    exact ⟨wf, rfl, rfl, .eos (w.readEnvelope_at aligned wf (StreamWriter.read_eos {})) last⟩
  | cons xs rest ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      change StreamWriter.Window (frame b xs ++ suffix b rest) wire start at w
      obtain ⟨head, tail⟩ := split_window w
      obtain ⟨wf, len, envelope, decoded⟩ := record_at b xs (rows xs (by simp)) nullable head aligned
      rw [← len] at decoded
      rw [bodySize_eq] at len
      change start + ((frame b xs).len + (suffix b rest).len) = wire.len at last
      obtain ⟨tailWf, sizes, size, read⟩ :=
        ih (fun ys hy => rows ys (by simp [hy])) (fuel := fuel) (by simpa using enough)
          tail (by omega) (by omega)
      change (frame b xs).len = recordSize xs at len
      refine ⟨KBytes.wf_append wf tailWf, ?_, ?_, .next envelope decoded read⟩
      · simp only [List.map_cons, len, sizes]
      · change (frame b xs).len + (suffix b rest).len = _
        simp only [len, size, List.map_cons, List.sum_cons, Nat.add_assoc]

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
      emit {} binding batches = .ok wire := by
  let batches := inputs.map (slots binding)
  let tail := suffix binding inputs
  let wire := schema ++ tail
  have emitted : (batches.zipIdx.mapM fun (col, i) => Internal.emitRecord {} binding col i) =
      .ok (inputs.map (frame binding)) := emit_records binding nullable inputs rows 0
  have lengths : batches.map List.length = inputs.map List.length := by
    simp [batches, List.map_map, Function.comp_def, slots]
  have budget : Body.checkBudget {} 1 (batches.map List.length).sum = .ok () := by
    change (inputs.map List.length).sum ≤ 1048576 at total
    simp (disch := omega) [Body.checkBudget, lengths, ite_eq_right]
  have serialized : Internal.serialize {} binding batches = .ok wire := by
    have within : batches.length ≤ ({} : ObservationLimits).ipc.batches := by
      simpa only [batches, List.length_map] using count
    unfold Internal.serialize
    rw [ite_eq_right (Nat.not_lt.mpr within), budget]
    simp [written, emitted, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure,
      wire, tail, suffix]
  obtain ⟨size, fields, envelope, msg, bound, next⟩ :=
    (TimestampStream.readSchema_iff ..).1 (emitSchema_readback written)
  have aligned : schema.len % 8 = 0 := by
    obtain ⟨_, _, _, _, _, _, padded, _⟩ := (readEnvelope_iff _ _ _ _ wf).1 envelope
    omega
  have head : TimestampStream.readSchema {} wire = .ok (binding, schema.len) := by
    let w : StreamWriter.Window schema wire 0 := .left .self tail
    apply (TimestampStream.readSchema_iff ..).2
    refine ⟨size, fields, w.readEnvelope_at (by decide) wf envelope, ?_, bound, next⟩
    rw [w.slice 8 size (by omega)]
    exact msg
  let w : StreamWriter.Window tail wire schema.len := .right schema .self
  obtain ⟨tailWf, sizes, len, frames⟩ :=
    read_suffix binding nullable inputs rows count w aligned rfl
  have readback : TimestampStream.read {} wire = .ok ⟨binding, batches⟩ :=
    (TimestampStream.read_iff ..).2
      ⟨KBytes.wf_append wf tailWf, schema.len, head, frames⟩
  refine ⟨_, emitted, sizes, ?_, serialized, frames, readback,
    emit_of_serialize_of_readback serialized readback⟩
  change schema.len + (suffix binding inputs).len = schema.len + (inputs.map recordSize).sum + 8
  rw [len, Nat.add_assoc]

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
  have single : ∀ ys ∈ [xs], ys.length ≤ ({} : Limits).rows := by simpa using rows
  obtain ⟨records, emitted, sizes, _, serialized, _, readback, checked⟩ :=
    emit_batches nullable written wf [xs] (by simp) single (by simpa using rows)
  have actual := emit_records binding nullable [xs] single 0
  have eq : records = [frame binding xs] := Except.ok.inj (emitted.symm.trans actual)
  subst records
  exact ⟨frame binding xs, (List.cons.inj sizes).1, record_emit binding xs rows nullable,
    serialized, readback, checked⟩

end Silmaril.Proofs.Formats.Arrow.TimestampStream.Writer
