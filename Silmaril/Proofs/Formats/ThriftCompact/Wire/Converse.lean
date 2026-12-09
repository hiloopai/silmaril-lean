module

public import Silmaril.Formats.ThriftCompact.Wire.Converse.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs
import Silmaril.Formats.ThriftCompact.Thms
import Silmaril.Formats.ThriftCompact.Wire.Thms
import Init.Omega

namespace Silmaril.Proofs.Formats.ThriftCompact.Wire.Converse

open Silmaril.Formats Silmaril.Formats.ThriftCompact
open Silmaril.Formats.ThriftCompact.Wire

private theorem drop_of_get {source : Bytes} {offset : Nat} {byte : UInt8}
    (h : source.data[offset]? = some byte) :
    source.toList.drop offset = byte :: source.toList.drop (offset + 1) := by
  have eq : source.data[offset]? = source.toList[offset]? := by
    rw [Bytes.toList, Array.getElem?_toList]; rfl
  rw [eq] at h
  have hlt : offset < source.toList.length := by
    apply Classical.byContradiction
    intro hge
    simp [List.getElem?_eq_none (by omega : source.toList.length ≤ offset)] at h
  rw [List.drop_eq_getElem_cons hlt]
  simp only [List.getElem?_eq_getElem hlt, Option.some.injEq] at h
  rw [h]

theorem readFieldHeader_stop_inv {mode : VarintMode} {previous : Int} {source : Bytes}
    {offset next : Nat} (h : readFieldHeader mode previous source offset = .ok (.stop, next)) :
    ∃ suffix, source.toList.drop offset = 0 :: suffix ∧ next = offset + 1 := by
  cases byteAt : source.data[offset]? with
  | none => simp [readFieldHeader, readOctet, byteAt, bind, Except.bind] at h
  | some byte =>
    simp only [readFieldHeader, readOctet, byteAt, bind, Except.bind, pure, Except.pure] at h
    split at h
    · rename_i zero
      cases h
      refine ⟨source.toList.drop (offset + 1), ?_, rfl⟩
      rw [drop_of_get byteAt, show byte = 0 from UInt8.toNat_inj.mp zero]
    · split at h
      · split at h
        · split at h
          · contradiction
          · split at h <;> simp [throw, throwThe, MonadExceptOf.throw] at h
        · split at h <;> simp [throw, throwThe, MonadExceptOf.throw] at h
      · contradiction

theorem readFieldHeader_field_inv {mode : VarintMode} {previous id : Int} {type : FieldType}
    {source : Bytes} {offset next : Nat}
    (h : readFieldHeader mode previous source offset = .ok (.field id type, next)) :
    ∃ header suffix tag valueType, source.toList.drop offset = header ++ suffix ∧
      next = offset + header.length ∧ FieldHeaderWire mode previous header id tag ∧
      ValueType.ofTag? tag = some valueType ∧
      type = (if tag = 1 then .bool true else if tag = 2 then .bool false else .payload valueType) := by
  cases byteAt : source.data[offset]? with
  | none => simp [readFieldHeader, readOctet, byteAt, bind, Except.bind] at h
  | some byte =>
    have dropped := drop_of_get byteAt
    simp only [readFieldHeader, readOctet, byteAt, bind, Except.bind, pure, Except.pure] at h
    split at h
    · simp at h
    · rename_i nonzero
      split at h
      · rename_i valueType ofTag
        split at h
        · rename_i deltaZero
          split at h
          · contradiction
          · rename_i result signed
            obtain ⟨value, endOffset⟩ := result
            split at h
            · simp [throw, throwThe, MonadExceptOf.throw] at h
            · rename_i inRange
              simp only [Except.ok.injEq, Prod.mk.injEq, FieldHeader.field.injEq] at h
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
              obtain ⟨range, octets, suffix, after, varint, short, rfl⟩ :=
                readSigned_ok_iff.mp signed
              refine ⟨byte :: octets, suffix, byte.toNat % 16, valueType, ?_, ?_,
                .long (by omega) (by omega) varint (by simpa [Width.byteCount, Width.bits] using short)
                  (by omega), ofTag, rfl⟩
              · rw [dropped, after]; rfl
              · simp; omega
        · rename_i deltaNonzero
          split at h
          · simp [throw, throwThe, MonadExceptOf.throw] at h
          · rename_i inRange
            simp only [Except.ok.injEq, Prod.mk.injEq, FieldHeader.field.injEq] at h
            obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
            refine ⟨[byte], source.toList.drop (offset + 1), byte.toNat % 16, valueType, dropped,
              rfl, .short (by omega) (by omega) (by omega) (by omega), ofTag, rfl⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at h


private theorem tag_cases {tag : Nat} {valueType : ValueType}
    (ofTag : ValueType.ofTag? tag = some valueType) (supported : ¬ UnsupportedTag tag) :
    (tag = 1 ∧ valueType = .bool) ∨ (tag = 2 ∧ valueType = .bool) ∨
      (tag = 4 ∧ valueType = .i16) ∨ (tag = 5 ∧ valueType = .i32) ∨
      (tag = 6 ∧ valueType = .i64) ∨ (tag = 8 ∧ valueType = .binary) ∨
      (tag = 12 ∧ valueType = .struct) := by
  unfold ValueType.ofTag? at ofTag
  split at ofTag <;> cases ofTag <;> simp_all [UnsupportedTag]

private theorem drop_after {source : List UInt8} {offset : Nat}
    {first suffix : List UInt8} (h : source.drop offset = first ++ suffix) :
    source.drop (offset + first.length) = suffix := by
  rw [← List.drop_drop, h, List.drop_left]

/-- The inversion contract of skipping one field value at `depth`. -/
private def SkipInv (mode : VarintMode) (reader : Traversal.Reader) (depth : Nat) : Prop :=
  ∀ {tag : Nat} {valueType : ValueType} {offset next : Nat},
    ValueType.ofTag? tag = some valueType → ¬ UnsupportedTag tag →
    (tag = 12 → ¬ ReachesUnsupported mode 0 (reader.source.toList.drop offset)) →
    Traversal.skipValue.skipField (Traversal.skipValue reader depth)
      (if tag = 1 then .bool true else if tag = 2 then .bool false else .payload valueType)
      offset = .ok ((), next) →
    ∃ payload suffix value, value.tag = tag ∧ PayloadWire mode payload value ∧
      reader.source.toList.drop offset = payload ++ suffix ∧ next = offset + payload.length ∧
      Value.Fits reader.limits depth value

open Traversal in
private theorem fields_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {depth : Nat} (skip : SkipInv mode reader depth) {α : Type} (read : Int → FieldType → α → Read α)
    (reads : ∀ id type acc start acc' stop, read id type acc start = .ok (acc', stop) →
      skipValue.skipField (skipValue reader depth) type start = .ok ((), stop)) :
    ∀ (budget : Nat) {previous : Int} {acc acc' : α} {offset next : Nat},
      foldFields reader read budget previous acc offset = .ok (acc', next) →
      ¬ ReachesUnsupported mode previous (reader.source.toList.drop offset) →
      ∃ bytes suffix fields, reader.source.toList.drop offset = bytes ++ suffix ∧
        next = offset + bytes.length ∧ FieldsWire mode previous bytes fields ∧
        FieldsFit reader.limits depth fields ∧ fields.length ≤ budget := by
  intro budget
  induction budget with
  | zero =>
    intro previous acc acc' offset next run noReach
    rw [foldFields] at run
    cases hdr : readFieldHeader reader.mode previous reader.source offset with
    | error e => simp [compact, hdr, Except.mapError, bind, Except.bind] at run
    | ok result =>
      obtain ⟨header, after⟩ := result
      cases header with
      | stop =>
        simp [compact, hdr, Except.mapError, bind, Except.bind, pure, Except.pure] at run
        obtain ⟨suffix, dropped, rfl⟩ := readFieldHeader_stop_inv hdr
        exact ⟨[0], suffix, [], dropped, by rw [← run.2]; rfl, hmode ▸ .stop previous, trivial,
          by simp⟩
      | field id type =>
        simp [compact, hdr, Except.mapError, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw] at run
  | succ budget ih =>
    intro previous acc acc' offset next run noReach
    rw [foldFields] at run
    cases hdr : readFieldHeader reader.mode previous reader.source offset with
    | error e => simp [compact, hdr, Except.mapError, bind, Except.bind] at run
    | ok result =>
      obtain ⟨header, after⟩ := result
      cases header with
      | stop =>
        simp [compact, hdr, Except.mapError, bind, Except.bind, pure, Except.pure] at run
        obtain ⟨suffix, dropped, rfl⟩ := readFieldHeader_stop_inv hdr
        exact ⟨[0], suffix, [], dropped, by rw [← run.2]; rfl, hmode ▸ .stop previous, trivial,
          by simp⟩
      | field id type =>
        cases hread : read id type acc after with
        | error e => simp [compact, hdr, hread, Except.mapError, bind, Except.bind] at run
        | ok stepped =>
          obtain ⟨acc'', middle⟩ := stepped
          have rest : foldFields reader read budget id acc'' middle = .ok (acc', next) := by
            simpa [compact, hdr, hread, Except.mapError, bind, Except.bind] using run
          rw [hmode] at hdr
          obtain ⟨headerBytes, suffix, tag, valueType, dropped, rfl, headerWire, ofTag, rfl⟩ :=
            readFieldHeader_field_inv hdr
          have atPayload := drop_after dropped
          have supported : ¬ UnsupportedTag tag := fun unsupported =>
            noReach (dropped ▸ .here headerWire unsupported)
          have nested : tag = 12 → ¬ ReachesUnsupported mode 0
              (reader.source.toList.drop (offset + headerBytes.length)) := by
            intro twelve reaches
            apply noReach
            rw [dropped, ← atPayload]
            exact .inside (twelve ▸ headerWire) reaches
          obtain ⟨payload, payloadSuffix, value, valueTag, payloadWire, atValue, rfl, fits⟩ :=
            skip ofTag supported nested (reads _ _ _ _ _ _ hread)
          rw [← valueTag] at headerWire
          have whole : reader.source.toList.drop offset =
              headerBytes ++ payload ++ reader.source.toList.drop
                (offset + headerBytes.length + payload.length) := by
            rw [drop_after atValue, dropped, ← atPayload, atValue, List.append_assoc]
          have laterFree : ¬ ReachesUnsupported mode id
              (reader.source.toList.drop (offset + headerBytes.length + payload.length)) :=
            fun reaches => noReach (whole ▸ .after headerWire payloadWire reaches)
          obtain ⟨restBytes, restSuffix, fields, atRest, rfl, restWire, restFits, count⟩ :=
            ih rest laterFree
          refine ⟨headerBytes ++ payload ++ restBytes, restSuffix, (id, value) :: fields, ?_, ?_,
            .field headerWire payloadWire restWire, ⟨fits, restFits⟩, by simpa using count⟩
          · rw [whole, atRest]; simp
          · simp; omega

open Traversal in
private theorem signed_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {width : Width} {offset next : Nat}
    (run : skipValue.discardValue (readSigned width reader.mode reader.source) offset =
      .ok ((), next)) :
    ∃ payload suffix value, PayloadWire mode payload (.int width value) ∧
      reader.source.toList.drop offset = payload ++ suffix ∧ next = offset + payload.length := by
  simp only [skipValue.discardValue, compact, Except.mapError, bind, Except.bind] at run
  cases hs : readSigned width reader.mode reader.source offset with
  | error e => simp [hs] at run
  | ok result =>
    obtain ⟨value, after⟩ := result
    simp [hs, pure, Except.pure] at run
    obtain ⟨range, octets, suffix, dropped, varint, short, rfl⟩ := readSigned_ok_iff.mp hs
    exact ⟨octets, suffix, value, .int width (hmode ▸ varint) short range, dropped, run.symm⟩

open Traversal in
private theorem binary_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {offset next : Nat} (run : skipBinary reader offset = .ok ((), next)) :
    ∃ payload suffix data, PayloadWire mode payload (.binary data) ∧
      data.length ≤ reader.limits.maxBinaryBytes ∧
      reader.source.toList.drop offset = payload ++ suffix ∧ next = offset + payload.length := by
  simp only [skipBinary, compact, Except.mapError, bind, Except.bind] at run
  cases hv : readVarint .i32 reader.mode reader.source offset with
  | error e => simp [readLength, hv] at run
  | ok result =>
    obtain ⟨count, start⟩ := result
    by_cases width : count < 2 ^ 31
    · by_cases cap : count ≤ reader.limits.maxBinaryBytes
      · by_cases inside : start + count ≤ reader.source.length
        · simp [readLength, hv, width, cap, inside, pure, Except.pure] at run
          obtain ⟨_, lengthBytes, suffix, dropped, varint, short, rfl⟩ := readVarint_ok_iff.mp hv
          have length := congrArg List.length dropped
          rw [List.length_drop, List.length_append, Bytes.length_toList] at length
          let data := suffix.take count
          have dataLength : data.length = count := by simp [data]; omega
          refine ⟨lengthBytes ++ data, suffix.drop count, data,
            .binary (hmode ▸ dataLength ▸ varint) (by simpa [Width.byteCount, Width.bits] using short)
              (by omega), by omega, ?_, ?_⟩
          · rw [dropped, List.append_assoc, List.take_append_drop]
          · simp; omega
        · simp [readLength, hv, width, cap, inside, throw, throwThe, MonadExceptOf.throw] at run
      · simp [readLength, hv, width, cap] at run
    · simp [readLength, hv, width] at run

open Traversal in
private theorem scalar_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {depth tag : Nat} {valueType : ValueType} {offset next : Nat}
    (ofTag : ValueType.ofTag? tag = some valueType) (supported : ¬ UnsupportedTag tag)
    (notStruct : tag ≠ 12)
    (run : skipValue.skipField (skipValue reader depth)
      (if tag = 1 then .bool true else if tag = 2 then .bool false else .payload valueType)
      offset = .ok ((), next)) :
    ∃ payload suffix value, value.tag = tag ∧ PayloadWire mode payload value ∧
      reader.source.toList.drop offset = payload ++ suffix ∧ next = offset + payload.length ∧
      Value.Fits reader.limits depth value := by
  rcases tag_cases ofTag supported with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [skipValue.skipField] at run
    exact ⟨[], reader.source.toList.drop offset, .bool true, rfl, .bool true, by simp, by simp [run], trivial⟩
  · simp [skipValue.skipField] at run
    exact ⟨[], reader.source.toList.drop offset, .bool false, rfl, .bool false, by simp, by simp [run], trivial⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)] at run
    simp only [skipValue.skipField, skipValue] at run
    obtain ⟨payload, suffix, value, wire, dropped, rfl⟩ := signed_inv hmode run
    exact ⟨payload, suffix, .int .i16 value, rfl, wire, dropped, rfl, trivial⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)] at run
    simp only [skipValue.skipField, skipValue] at run
    obtain ⟨payload, suffix, value, wire, dropped, rfl⟩ := signed_inv hmode run
    exact ⟨payload, suffix, .int .i32 value, rfl, wire, dropped, rfl, trivial⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)] at run
    simp only [skipValue.skipField, skipValue] at run
    obtain ⟨payload, suffix, value, wire, dropped, rfl⟩ := signed_inv hmode run
    exact ⟨payload, suffix, .int .i64 value, rfl, wire, dropped, rfl, trivial⟩
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)] at run
    simp only [skipValue.skipField, skipValue] at run
    obtain ⟨payload, suffix, data, wire, cap, dropped, rfl⟩ := binary_inv hmode run
    exact ⟨payload, suffix, .binary data, rfl, wire, dropped, rfl, cap⟩
  · exact absurd rfl notStruct

open Traversal in
private theorem skip_inv {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode) :
    ∀ depth, SkipInv mode reader depth := by
  intro depth
  induction depth with
  | zero =>
    intro tag valueType offset next ofTag supported nested run
    by_cases twelve : tag = 12
    · subst twelve
      simp [ValueType.ofTag?] at ofTag
      subst ofTag
      simp [skipValue.skipField, skipValue] at run
    · exact scalar_inv hmode ofTag supported twelve run
  | succ depth ih =>
    intro tag valueType offset next ofTag supported nested run
    by_cases twelve : tag = 12
    · subst twelve
      simp [ValueType.ofTag?] at ofTag
      subst ofTag
      simp only [skipValue.skipField] at run
      obtain ⟨bytes, suffix, fields, dropped, rfl, wire, fits, count⟩ :=
        fields_inv hmode ih (fun _ type _ => skipValue.skipField (skipValue reader depth) type)
          (fun _ _ _ _ _ _ h => h) _ run (nested rfl)
      exact ⟨bytes, suffix, .struct fields, rfl, .struct wire, dropped, rfl, count, fits⟩
    · exact scalar_inv hmode ofTag supported twelve run

open Traversal in
public theorem readStruct_converse {reader : Reader} {offset next : Nat} {spans : List Field}
    (read : readStruct reader offset = .ok (spans, next))
    (supported : ¬ ReachesUnsupported reader.mode 0 (reader.source.toList.drop offset)) :
    ∃ bytes suffix fields, reader.source.toList.drop offset = bytes ++ suffix ∧
      next = offset + bytes.length ∧ FieldsWire reader.mode 0 bytes fields ∧
      Fits reader.limits fields ∧ SpansHold reader.mode reader.source.toList next fields spans := by
  have run := read
  unfold readStruct at run
  split at run
  · rename_i depth maxDepth
    simp only [bind, Except.bind] at run
    split at run
    · contradiction
    · rename_i result fold
      obtain ⟨indexed, endOffset⟩ := result
      obtain ⟨bytes, suffix, fields, dropped, ending, wire, fitsFields, count⟩ :=
        fields_inv rfl (skip_inv rfl depth) _ (fun id type acc start acc' stop h => by
          cases hs : skipValue.skipField (skipValue reader depth) type start with
          | error e => simp [hs] at h
          | ok r =>
            obtain ⟨_, stop'⟩ := r
            simp [hs, pure, Except.pure] at h
            rw [h.2]) _ fold supported
      have fits : Fits reader.limits fields := by
        unfold Fits; rw [maxDepth]; exact ⟨count, fitsFields⟩
      obtain ⟨spans', read', holds⟩ := readStruct_wire rfl wire fits dropped
      rw [read] at read'
      obtain ⟨rfl, nextEq⟩ := Prod.mk.inj (Except.ok.inj read')
      exact ⟨bytes, suffix, fields, dropped, nextEq, wire, fits, nextEq ▸ holds⟩
  · contradiction

/-! The admitted grammar and `ReachesUnsupported` are exclusive. -/

private theorem varint_det {mode : VarintMode} {first : List UInt8} {value : Nat}
    (wire : VarintWire mode first value) :
    ∀ {second : List UInt8} {value' : Nat} {rest rest' : List UInt8},
      VarintWire mode second value' → first ++ rest = second ++ rest' →
      first = second ∧ value = value' := by
  induction wire with
  | last byte terminal =>
    intro second value' rest rest' wire' same
    cases wire' with
    | last byte' _ =>
      obtain ⟨rfl, -⟩ := List.cons.inj same
      exact ⟨rfl, rfl⟩
    | more byte' continued _ _ =>
      obtain ⟨rfl, -⟩ := List.cons.inj same
      omega
  | more byte continued wire minimal ih =>
    intro second value' rest rest' wire' same
    cases wire' with
    | last byte' terminal =>
      obtain ⟨rfl, -⟩ := List.cons.inj same
      omega
    | more byte' _ wire' _ =>
      obtain ⟨rfl, tail⟩ := List.cons.inj same
      obtain ⟨rfl, rfl⟩ := ih wire' tail
      exact ⟨rfl, rfl⟩

private theorem zigzag_inj {first second : Int} (same : zigzag first = zigzag second) :
    first = second := by
  rw [← unzigzag_zigzag first, same, unzigzag_zigzag]

private theorem header_det {mode : VarintMode} {previous id id' : Int}
    {header header' rest rest' : List UInt8} {tag tag' : Nat}
    (wire : FieldHeaderWire mode previous header id tag)
    (wire' : FieldHeaderWire mode previous header' id' tag')
    (same : header ++ rest = header' ++ rest') :
    header = header' ∧ id = id' ∧ tag = tag' := by
  cases wire with
  | short code positive nibble range =>
    cases wire' with
    | short code' positive' nibble' range' =>
      obtain ⟨rfl, -⟩ := List.cons.inj same
      refine ⟨rfl, ?_, ?_⟩ <;> omega
    | long code' nibble' _ _ _ =>
      obtain ⟨rfl, -⟩ := List.cons.inj same
      omega
  | long code nibble varint short range =>
    cases wire' with
    | short code' positive' nibble' range' =>
      obtain ⟨rfl, -⟩ := List.cons.inj same
      omega
    | long code' nibble' varint' short' range' =>
      obtain ⟨rfl, tail⟩ := List.cons.inj same
      obtain ⟨rfl, ids⟩ := varint_det varint varint' tail
      exact ⟨rfl, zigzag_inj ids, by omega⟩

private theorem header_head {mode : VarintMode} {previous id : Int} {header : List UInt8}
    {tag : Nat} (wire : FieldHeaderWire mode previous header id tag) (nonzero : tag ≠ 0) :
    ∃ byte tail, header = byte :: tail ∧ byte ≠ 0 := by
  cases wire with
  | short code positive _ _ =>
    exact ⟨_, _, rfl, fun zero => by rw [zero] at code; simp at code; omega⟩
  | long code _ _ _ _ =>
    exact ⟨_, _, rfl, fun zero => by rw [zero] at code; simp at code; omega⟩

private theorem tag_ne_zero (value : Value) : value.tag ≠ 0 := by
  rcases value with (_ | _) | ⟨(_ | _ | _), _⟩ | _ | _ <;> simp [Value.tag]

private theorem tag_supported (value : Value) : ¬ UnsupportedTag value.tag := by
  rcases value with (_ | _) | ⟨(_ | _ | _), _⟩ | _ | _ <;> simp [Value.tag, UnsupportedTag]

mutual
  private theorem payload_det {mode : VarintMode} {payload payload' rest rest' : List UInt8}
      {value value' : Value} (wire : PayloadWire mode payload value)
      (wire' : PayloadWire mode payload' value') (tags : value.tag = value'.tag)
      (same : payload ++ rest = payload' ++ rest') : payload = payload' := by
    match wire, wire' with
    | .bool _, .bool _ => rfl
    | .int width varint _ _, .int width' varint' _ _ =>
      have : width = width' := by
        cases width <;> cases width' <;> simp_all [Value.tag]
      exact (varint_det varint varint' same).1
    | @PayloadWire.binary _ lengthBytes data varint _ _,
      @PayloadWire.binary _ lengthBytes' data' varint' _ _ =>
      have assoc : lengthBytes ++ (data ++ rest) = lengthBytes' ++ (data' ++ rest') := by
        simpa using same
      obtain ⟨rfl, lengths⟩ := varint_det varint varint' assoc
      have := List.append_inj (List.append_cancel_left assoc) lengths
      rw [this.1]
    | .struct fields, .struct fields' => exact fields_det fields fields' same
    | .bool b, .int w _ _ _ => cases b <;> cases w <;> simp [Value.tag] at tags
    | .bool b, .binary _ _ _ => cases b <;> simp [Value.tag] at tags
    | .bool b, .struct _ => cases b <;> simp [Value.tag] at tags
    | .int w _ _ _, .bool b => cases b <;> cases w <;> simp [Value.tag] at tags
    | .int w _ _ _, .binary _ _ _ => cases w <;> simp [Value.tag] at tags
    | .int w _ _ _, .struct _ => cases w <;> simp [Value.tag] at tags
    | .binary _ _ _, .bool b => cases b <;> simp [Value.tag] at tags
    | .binary _ _ _, .int w _ _ _ => cases w <;> simp [Value.tag] at tags
    | .binary _ _ _, .struct _ => simp [Value.tag] at tags
    | .struct _, .bool b => cases b <;> simp [Value.tag] at tags
    | .struct _, .int w _ _ _ => cases w <;> simp [Value.tag] at tags
    | .struct _, .binary _ _ _ => simp [Value.tag] at tags

  private theorem fields_det {mode : VarintMode} {previous : Int} {bytes bytes' rest rest' : List UInt8}
      {fields fields' : List (Int × Value)} (wire : FieldsWire mode previous bytes fields)
      (wire' : FieldsWire mode previous bytes' fields') (same : bytes ++ rest = bytes' ++ rest') :
      bytes = bytes' := by
    match wire, wire' with
    | .stop _, .stop _ => rfl
    | .stop _, .field headerWire _ _ =>
      obtain ⟨byte, tail, rfl, nonzero⟩ := header_head headerWire (tag_ne_zero _)
      simp at same
      exact absurd same.1.symm nonzero
    | .field headerWire _ _, .stop _ =>
      obtain ⟨byte, tail, rfl, nonzero⟩ := header_head headerWire (tag_ne_zero _)
      simp at same
      exact absurd same.1 nonzero
    | .field headerWire payloadWire restWire, .field headerWire' payloadWire' restWire' =>
      rename_i id header payload restBytes value _ id' header' payload' restBytes' value' _
      have assoc : header ++ (payload ++ restBytes ++ rest) =
          header' ++ (payload' ++ restBytes' ++ rest') := by simpa using same
      obtain ⟨rfl, rfl, tags⟩ := header_det headerWire headerWire' assoc
      have afterHeader := List.append_cancel_left assoc
      have assoc' : payload ++ (restBytes ++ rest) = payload' ++ (restBytes' ++ rest') := by
        simpa using afterHeader
      have := payload_det payloadWire payloadWire' tags assoc'
      subst this
      have := fields_det restWire restWire' (List.append_cancel_left assoc')
      subst this
      rfl
end

public theorem fieldsWire_not_reaches {mode : VarintMode} {previous : Int} {bytes : List UInt8}
    {fields : List (Int × Value)} (wire : FieldsWire mode previous bytes fields)
    (rest : List UInt8) : ¬ ReachesUnsupported mode previous (bytes ++ rest) := by
  intro reaches
  generalize hsource : bytes ++ rest = source at reaches
  induction reaches generalizing bytes fields rest with
  | here headerWire unsupported =>
    cases wire with
    | stop =>
      obtain ⟨byte, tail, rfl, nonzero⟩ := header_head headerWire
        (by rintro rfl; simp [UnsupportedTag] at unsupported)
      simp at hsource
      exact nonzero hsource.1.symm
    | field headerWire' _ _ =>
      have := (header_det headerWire' headerWire (by simpa using hsource)).2.2
      exact tag_supported _ (this ▸ unsupported)
  | after headerWire payloadWire later ih =>
    cases wire with
    | stop =>
      obtain ⟨byte, tail, rfl, nonzero⟩ := header_head headerWire (tag_ne_zero _)
      simp at hsource
      exact nonzero hsource.1.symm
    | field headerWire' payloadWire' restWire =>
      have assoc := hsource
      simp only [List.append_assoc] at assoc
      obtain ⟨rfl, rfl, tags⟩ := header_det headerWire' headerWire assoc
      have afterHeader := List.append_cancel_left assoc
      have := payload_det payloadWire' payloadWire tags afterHeader
      subst this
      exact ih restWire _ (List.append_cancel_left afterHeader)
  | inside headerWire nested ih =>
    cases wire with
    | stop =>
      obtain ⟨byte, tail, rfl, nonzero⟩ := header_head headerWire (by decide)
      simp at hsource
      exact nonzero hsource.1.symm
    | field headerWire' payloadWire' restWire =>
      have assoc := hsource
      simp only [List.append_assoc] at assoc
      obtain ⟨rfl, rfl, tags⟩ := header_det headerWire' headerWire assoc
      have afterHeader := List.append_cancel_left assoc
      cases payloadWire' with
      | struct innerWire => exact ih innerWire _ afterHeader
      | bool b => cases b <;> simp [Value.tag] at tags
      | int w _ _ _ => cases w <;> simp [Value.tag] at tags
      | binary _ _ _ => simp [Value.tag] at tags

end Silmaril.Proofs.Formats.ThriftCompact.Wire.Converse
