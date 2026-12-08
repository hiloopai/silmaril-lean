module

public import Silmaril.Formats.ThriftCompact.Wire.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs
import Silmaril.Formats.ThriftCompact.Thms
import Init.Omega

namespace Silmaril.Proofs.Formats.ThriftCompact.Wire

open Silmaril.Formats Silmaril.Formats.ThriftCompact
open Silmaril.Formats.ThriftCompact.Wire

private theorem head_of_drop {source : Bytes} {offset : Nat} {byte : UInt8}
    {tail : List UInt8} (h : source.toList.drop offset = byte :: tail) :
    source.data[offset]? = some byte ∧ source.toList.drop (offset + 1) = tail := by
  have hlt : offset < source.toList.length := by
    apply Classical.byContradiction
    intro hge
    simp [List.drop_of_length_le (by omega : source.toList.length ≤ offset)] at h
  rw [List.drop_eq_getElem_cons hlt] at h
  obtain ⟨rfl, rfl⟩ := List.cons.inj h
  refine ⟨?_, rfl⟩
  have : source.data[offset]? = source.toList[offset]? := by
    rw [Bytes.toList, Array.getElem?_toList]; rfl
  rw [this, getElem?_def, dite_eq_left hlt]

private theorem drop_append_assoc {source : List UInt8} {offset : Nat}
    {first second suffix : List UInt8} (h : source.drop offset = first ++ second ++ suffix) :
    source.drop offset = first ++ (second ++ suffix) := by
  simpa using h

private theorem drop_after {source : List UInt8} {offset : Nat}
    {first suffix : List UInt8} (h : source.drop offset = first ++ suffix) :
    source.drop (offset + first.length) = suffix := by
  rw [← List.drop_drop, h, List.drop_left]

private theorem varint_nonempty {mode : VarintMode} {bytes : List UInt8} {value : Nat}
    (wire : VarintWire mode bytes value) : 0 < bytes.length := by
  cases wire <;> simp

private theorem tag_type (value : Value) :
    value.tag ≠ 0 ∧ value.tag < 16 ∧ ∃ type, ValueType.ofTag? value.tag = some type ∧
      (if value.tag = 1 then FieldType.bool true else if value.tag = 2 then FieldType.bool false
        else FieldType.payload type) = value.fieldType := by
  rcases value with (_ | _) | ⟨(_ | _ | _), _⟩ | _ | _ <;>
    simp [Value.tag, Value.fieldType, ValueType.ofTag?]

public theorem readFieldHeader_wire {mode : VarintMode} {previous id : Int}
    {header suffix : List UInt8} {value : Value}
    (wire : FieldHeaderWire mode previous header id value.tag) {source : Bytes} {offset : Nat}
    (at_ : source.toList.drop offset = header ++ suffix) :
    readFieldHeader mode previous source offset =
      .ok (.field id value.fieldType, offset + header.length) := by
  obtain ⟨nonzero, small, type, ofTag, typed⟩ := tag_type value
  cases wire with
  | short code positive nibble range =>
    rename_i byte delta
    have hb := (head_of_drop at_).1
    have mod : byte.toNat % 16 = value.tag := by omega
    have div : byte.toNat / 16 = delta := by omega
    have ne : byte.toNat ≠ 0 := by omega
    simp only [readFieldHeader, readOctet, hb, bind, Except.bind, pure, Except.pure, ne,
      ite_false, mod, ofTag, typed, div]
    have dne : delta ≠ 0 := by omega
    simp [dne, Int.not_lt.mpr range.1, Int.not_le.mpr range.2]
  | long code nibble varint short range =>
    rename_i byte idBytes
    obtain ⟨hb, rest⟩ := head_of_drop at_
    have mod : byte.toNat % 16 = value.tag := by omega
    have div : byte.toNat / 16 = 0 := by omega
    have ne : byte.toNat ≠ 0 := by omega
    have signed : readSigned .i16 mode source (offset + 1) = .ok (id, offset + 1 + idBytes.length) :=
      readSigned_ok_iff.mpr ⟨by simp [Width.halfRange, Width.bits]; omega, idBytes, suffix,
        by simpa using rest, varint, by simpa [Width.byteCount, Width.bits] using short, rfl⟩
    simp only [readFieldHeader, readOctet, hb, bind, Except.bind, pure, Except.pure, ne,
      ite_false, mod, ofTag, typed, div, ite_true, signed]
    simp [Int.not_lt.mpr range.1, Int.not_le.mpr range.2]
    omega

public theorem readFieldHeader_stop {mode : VarintMode} {previous : Int} {suffix : List UInt8}
    {source : Bytes} {offset : Nat} (at_ : source.toList.drop offset = [0] ++ suffix) :
    readFieldHeader mode previous source offset = .ok (.stop, offset + 1) := by
  have hb := (head_of_drop at_).1
  simp [readFieldHeader, readOctet, hb, bind, Except.bind, pure, Except.pure]


open Traversal in
mutual
  theorem skip_payload {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
      {payload : List UInt8} {value : Value} (wire : PayloadWire mode payload value)
      {depth offset : Nat} {suffix : List UInt8}
      (fits : Value.Fits reader.limits depth value)
      (at_ : reader.source.toList.drop offset = payload ++ suffix) :
      skipValue.skipField (skipValue reader depth) value.fieldType offset =
        .ok ((), offset + payload.length) := by
    match wire with
    | .bool value => simp [Value.fieldType, skipValue.skipField]
    | .int width varint short range =>
      rename_i v
      have signed : readSigned width reader.mode reader.source offset =
          .ok (v, offset + payload.length) :=
        readSigned_ok_iff.mpr ⟨range, payload, suffix, at_, hmode ▸ varint, short, rfl⟩
      cases width <;>
        simp [Value.fieldType, skipValue.skipField, skipValue, skipValue.discardValue, compact,
          signed, bind, Except.bind, pure, Except.pure, Except.mapError]
    | .binary varint short range =>
      rename_i lengthBytes body
      have varintRead : readVarint .i32 reader.mode reader.source offset =
          .ok (body.length, offset + lengthBytes.length) :=
        readVarint_ok_iff.mpr ⟨by simp [Width.bits]; omega, lengthBytes, body ++ suffix,
          by simpa using at_, hmode ▸ varint, by simpa [Width.byteCount, Width.bits] using short,
          rfl⟩
      have cap : body.length ≤ reader.limits.maxBinaryBytes := by
        simpa [Value.Fits] using fits
      have fitsSource : offset + lengthBytes.length + body.length ≤ reader.source.length := by
        have := congrArg List.length at_
        rw [List.length_drop, List.length_append, List.length_append, Bytes.length_toList] at this
        have := varint_nonempty varint
        omega
      simp [Value.fieldType, skipValue.skipField, skipValue, skipBinary, readLength, varintRead,
        compact, bind, Except.bind, pure, Except.pure, Except.mapError, range, cap]
      rw [ite_eq_left fitsSource, Nat.add_assoc]
    | .struct fieldsWire =>
      rename_i bytes fields
      match depth, fits with
      | depth + 1, fits =>
        obtain ⟨count, inner⟩ := fits
        have := skip_fields hmode fieldsWire (depth := depth)
          (budget := reader.limits.maxStructFields) inner count at_
        simpa [Value.fieldType, skipValue.skipField, skipValue] using this

  theorem skip_fields {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
      {previous : Int} {bytes : List UInt8} {fields : List (Int × Value)}
      (wire : FieldsWire mode previous bytes fields)
      {depth budget offset : Nat} {suffix : List UInt8}
      (fits : FieldsFit reader.limits depth fields) (count : fields.length ≤ budget)
      (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
      foldFields reader (fun _ type _ => skipValue.skipField (skipValue reader depth) type)
        budget previous () offset = .ok ((), offset + bytes.length) := by
    match wire with
    | .stop _ =>
      rw [foldFields]
      simp [compact, readFieldHeader_stop at_, bind, Except.bind, pure, Except.pure,
        Except.mapError]
    | .field headerWire payloadWire restWire =>
      rename_i id header payload rest value fields
      obtain ⟨valueFits, restFits⟩ := fits
      match budget, count with
      | budget + 1, count =>
        have hheader := readFieldHeader_wire headerWire (suffix := payload ++ rest ++ suffix)
          (by rw [at_]; simp)
        have hpayload := skip_payload hmode payloadWire valueFits
          (offset := offset + header.length) (suffix := rest ++ suffix)
          (by rw [drop_after (by rw [at_]; simp : _ = header ++ (payload ++ rest ++ suffix))]; simp)
        have hrest := skip_fields hmode restWire restFits (by simpa using count)
          (offset := offset + header.length + payload.length) (suffix := suffix)
          (by
            have := drop_after (by rw [at_]; simp :
              reader.source.toList.drop offset = (header ++ payload) ++ (rest ++ suffix))
            simpa [Nat.add_assoc] using this)
        rw [foldFields]
        simp only [compact, hmode, hheader, Except.mapError, bind, Except.bind, hpayload]
        rw [hrest]
        simp [Nat.add_assoc]
end


open Traversal in
private theorem index_fields {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {previous : Int} {bytes : List UInt8} {fields : List (Int × Value)}
    (wire : FieldsWire mode previous bytes fields)
    {depth budget offset bound : Nat} {suffix : List UInt8} (acc : List Field)
    (fits : FieldsFit reader.limits depth fields) (count : fields.length ≤ budget)
    (at_ : reader.source.toList.drop offset = bytes ++ suffix)
    (bounded : offset + bytes.length ≤ bound) :
    ∃ spans, foldFields reader (fun id type fields start => do
        let (_, stop) ← skipValue.skipField (skipValue reader depth) type start
        pure (⟨id, type, start, stop⟩ :: fields, stop)) budget previous acc offset =
        .ok (spans.reverse ++ acc, offset + bytes.length) ∧
      SpansHold mode reader.source.toList bound fields spans := by
  match wire with
  | .stop _ =>
    refine ⟨[], ?_, trivial⟩
    rw [foldFields]
    simp [compact, readFieldHeader_stop at_, bind, Except.bind, pure, Except.pure,
      Except.mapError]
  | .field headerWire payloadWire restWire =>
    rename_i id header payload rest value fields
    obtain ⟨valueFits, restFits⟩ := fits
    match budget, count with
    | budget + 1, count =>
      have hheader := readFieldHeader_wire headerWire (suffix := payload ++ rest ++ suffix)
        (by rw [at_]; simp)
      have atPayload : reader.source.toList.drop (offset + header.length) =
          payload ++ (rest ++ suffix) :=
        drop_after (by rw [at_]; simp : _ = header ++ (payload ++ rest ++ suffix)) |>.trans
          (by simp)
      have hpayload := skip_payload hmode payloadWire valueFits atPayload
      have atRest : reader.source.toList.drop (offset + header.length + payload.length) =
          rest ++ suffix := by
        have := drop_after (by rw [at_]; simp :
          reader.source.toList.drop offset = (header ++ payload) ++ (rest ++ suffix))
        simpa [Nat.add_assoc] using this
      obtain ⟨spans, hrest, related⟩ := index_fields hmode restWire
        (⟨id, value.fieldType, offset + header.length,
          offset + header.length + payload.length⟩ :: acc)
        restFits (by simpa using count) atRest (bound := bound) (by simp at bounded ⊢; omega)
      refine ⟨⟨id, value.fieldType, offset + header.length,
          offset + header.length + payload.length⟩ :: spans, ?_, ?_⟩
      · rw [foldFields]
        simp only [compact, hmode, hheader, Except.mapError, bind, Except.bind, hpayload, pure,
          Except.pure]
        simp only [bind, Except.bind, pure, Except.pure] at hrest
        rw [hrest]
        simp [Nat.add_assoc]
      · refine ⟨⟨rfl, rfl, payload, payloadWire, ?_, rfl, ?_⟩, related⟩
        · rw [atPayload]; exact List.prefix_append _ _
        · simp only [List.length_append] at bounded
          show offset + header.length + payload.length ≤ bound
          omega

open Traversal in
public theorem readStruct_wire {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bytes : List UInt8} {fields : List (Int × Value)} (wire : FieldsWire mode 0 bytes fields)
    (fits : Fits reader.limits fields) {offset : Nat} {suffix : List UInt8}
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    ∃ spans, readStruct reader offset = .ok (spans, offset + bytes.length) ∧
      SpansHold mode reader.source.toList (offset + bytes.length) fields spans := by
  unfold Fits at fits
  unfold readStruct
  split
  · rename_i depth maxDepth
    rw [maxDepth] at fits
    obtain ⟨count, inner⟩ := fits
    obtain ⟨spans, folded, related⟩ := index_fields hmode wire [] inner count at_ (Nat.le_refl _)
    refine ⟨spans, ?_, related⟩
    simp only [bind, Except.bind, pure, Except.pure] at folded ⊢
    rw [folded]
    simp
  · rename_i noDepth
    cases zero : reader.limits.maxDepth with
    | zero => rw [zero] at fits; exact fits.elim
    | succ depth => exact (noDepth depth zero).elim


mutual
  public theorem value_fits_mono {limits : Traversal.Limits} :
      ∀ {depth wider : Nat} {value : Value},
        Value.Fits limits depth value → depth ≤ wider → Value.Fits limits wider value
    | _, _, .bool _, fits, _ => fits
    | _, _, .int _ _, fits, _ => fits
    | _, _, .binary _, fits, _ => fits
    | 0, _, .struct _, fits, _ => fits.elim
    | _ + 1, 0, .struct _, _, le => absurd le (by omega)
    | _ + 1, _ + 1, .struct _, ⟨count, fits⟩, le => ⟨count, fields_fit_mono fits (by omega)⟩

  public theorem fields_fit_mono {limits : Traversal.Limits} :
      ∀ {depth wider : Nat} {fields : List (Int × Value)},
        FieldsFit limits depth fields → depth ≤ wider → FieldsFit limits wider fields
    | _, _, [], fits, _ => fits
    | _, _, (_, _) :: _, ⟨value, rest⟩, le => ⟨value_fits_mono value le, fields_fit_mono rest le⟩
end

end Silmaril.Proofs.Formats.ThriftCompact.Wire
