module

public import Silmaril.Wasm.Component.Reference.ABI.String.Unicode.Defs
public import Silmaril.Formats.Unicode.CodePoint.Thms
public import Silmaril.Formats.Unicode.UTF8.Thms
public import Silmaril.Formats.Unicode.UTF16.Thms
public import Silmaril.Formats.Unicode.Compact.Thms

/-! Proofs for `Silmaril.Wasm.Component.Reference.ABI.String.Unicode.Thms`. -/

@[expose] public section

namespace Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode

open Silmaril.Wasm (AddrType)
open Silmaril.Wasm.Component.ABI
open Silmaril.Formats.Unicode

/-! ## Tags -/

theorem utf16Tag_eq (a : AddrType) : utf16Tag a = CompactString.tag (utf16TagBit a) := by
  cases a <;> rfl

theorem isUtf16Tagged_eq (a : AddrType) (n : Nat) :
    isUtf16Tagged a n = CompactString.isTagged (utf16TagBit a) n := by
  cases a <;> rfl

theorem untagUtf16_eq (a : AddrType) (n : Nat) :
    untagUtf16 a n = CompactString.untag (utf16TagBit a) n := by
  cases a <;> rfl

theorem tagUtf16_eq (a : AddrType) (n : Nat) :
    tagUtf16 a n = CompactString.taggedLength (utf16TagBit a) (.utf16 (List.replicate n 0)) := by
  cases a <;> simp [tagUtf16, utf16Tag, CompactString.taggedLength, CompactString.tag, utf16TagBit]

/-! ## Codecs -/

theorem utf8Encode_eq (s : String) : utf8Encode s = UTF8.encodeChars s.toList := rfl

theorem utf8Decode?_eq (bs : List UInt8) :
    utf8Decode? bs = (UTF8.decodeStrict bs).map String.ofList := by
  rw [UTF8.decodeStrict_eq_fromUTF8?, Option.map_map]
  unfold utf8Decode?
  cases String.fromUTF8? bs.toByteArray <;> simp

theorem utf16EncodeChar_eq (c : Char) : utf16EncodeChar c = UTF16.encodeChar c := rfl

theorem utf16Units_eq (s : String) : utf16Units s = UTF16.encodeChars s.toList := rfl

theorem toChar?_unitCP_of_not_surrogate {u : UInt16} (h : ¬ IsSurrogate u.toNat) :
    (UTF16.unitCP u).toChar? = some (Char.ofNat u.toNat) := by
  simp [CodePoint.toChar?, UTF16.unitCP, h]

theorem toChar?_unitCP_of_surrogate {u : UInt16} (h : IsSurrogate u.toNat) :
    (UTF16.unitCP u).toChar? = none := by
  simp [CodePoint.toChar?, UTF16.unitCP, h]

theorem toCodePoints_cons_of_not_high {u : UInt16} (h : ¬ IsHighSurrogate u.toNat)
    (us : List UInt16) : UTF16.toCodePoints (u :: us) = UTF16.unitCP u :: UTF16.toCodePoints us := by
  cases us with
  | nil => rfl
  | cons v us => simp [UTF16.toCodePoints, h]

theorem decode?_cons_of_not_high {u : UInt16} (hs : ¬ IsSurrogate u.toNat) (us : List UInt16) :
    UTF16.decode? (u :: us) = (UTF16.decode? us).map (Char.ofNat u.toNat :: ·) := by
  have hh : ¬ IsHighSurrogate u.toNat := fun h => hs (by unfold IsSurrogate; unfold IsHighSurrogate at h; omega)
  rw [UTF16.decode?, toCodePoints_cons_of_not_high hh, toScalars?, List.mapM_cons,
    toChar?_unitCP_of_not_surrogate hs, UTF16.decode?, toScalars?]
  cases (UTF16.toCodePoints us).mapM CodePoint.toChar? <;> rfl

/-- The reference's strict UTF-16 decoder is `toScalars? ∘ toCodePoints`. -/
theorem utf16DecodeUnits?_eq : ∀ us : List UInt16, utf16DecodeUnits? us = UTF16.decode? us
  | [] => rfl
  | u :: us => by
    by_cases h1 : u.toNat < 0xD800 ∨ 0xE000 ≤ u.toNat
    · have hs : ¬ IsSurrogate u.toNat := by unfold IsSurrogate; omega
      rw [decode?_cons_of_not_high hs, ← utf16DecodeUnits?_eq us]
      rw [utf16DecodeUnits?.eq_def]; simp only [h1, ite_true]; rfl
    · have hs : IsSurrogate u.toNat := by unfold IsSurrogate; omega
      by_cases h2 : u.toNat < 0xDC00
      · have hh : IsHighSurrogate u.toNat := by unfold IsHighSurrogate; omega
        match us with
        | [] =>
          rw [utf16DecodeUnits?.eq_def]
          simp only [h1, h2, ite_false, ite_true]
          simp [UTF16.decode?, UTF16.toCodePoints, toScalars?, toChar?_unitCP_of_surrogate hs]
        | l :: us' =>
          by_cases h3 : 0xDC00 ≤ l.toNat ∧ l.toNat < 0xE000
          · have hl : IsLowSurrogate l.toNat := by unfold IsLowSurrogate; omega
            have hb := Silmaril.Formats.Unicode.supplementary_bounds hh hl
            have hns : ¬ IsSurrogate (supplementary u.toNat l.toNat) := by
              unfold IsSurrogate; omega
            rw [utf16DecodeUnits?.eq_def]
            simp only [h1, h2, h3, ite_false, ite_true]
            rw [utf16DecodeUnits?_eq us']
            simp only [UTF16.decode?, UTF16.toCodePoints, hh, hl, and_self, dite_true, toScalars?,
              List.mapM_cons, CodePoint.toChar?, hns, ite_false]
            cases (UTF16.toCodePoints us').mapM CodePoint.toChar? <;> rfl
          · have hl : ¬ IsLowSurrogate l.toNat := by unfold IsLowSurrogate; omega
            rw [utf16DecodeUnits?.eq_def]
            simp only [h1, h2, h3, ite_false, ite_true]
            simp [UTF16.decode?, UTF16.toCodePoints, hl, toScalars?,
              toChar?_unitCP_of_surrogate hs]
      · have hh : ¬ IsHighSurrogate u.toNat := by unfold IsHighSurrogate; omega
        rw [utf16DecodeUnits?.eq_def]
        simp only [h1, h2, ite_false]
        rw [UTF16.decode?, toCodePoints_cons_of_not_high hh, toScalars?, List.mapM_cons,
          toChar?_unitCP_of_surrogate hs]
        rfl

theorem unitsToBytesLE_eq (us : List UInt16) :
    unitsToBytesLE us = Silmaril.Formats.Utf16.serialize .little us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [unitsToBytesLE, ih]; rfl

theorem bytesToUnitsLE?_eq (bs : List UInt8) :
    bytesToUnitsLE? bs = Silmaril.Formats.Utf16.units .little bs := by
  induction bs using bytesToUnitsLE?.induct with
  | case1 => rfl
  | case2 b => rfl
  | case3 lo hi bs ih =>
    rw [bytesToUnitsLE?, ih, Silmaril.Formats.Utf16.units]
    simp only [Functor.map, Nat.add_comm lo.toNat, Nat.mul_comm 256]

theorem utf16Encode_eq (s : String) :
    utf16Encode s = UTF16.encodeBytes .little s.toList := by
  rw [utf16Encode, unitsToBytesLE_eq]; rfl

theorem utf16Decode?_eq (bs : List UInt8) :
    utf16Decode? bs = (UTF16.decodeBytes .little bs).map String.ofList := by
  unfold utf16Decode? UTF16.decodeBytes
  rw [bytesToUnitsLE?_eq]
  cases Silmaril.Formats.Utf16.units .little bs with
  | none => rfl
  | some us =>
    simp only [Option.bind_eq_bind, Option.bind_some, utf16DecodeUnits?_eq]
    cases UTF16.decode? us <;> rfl

theorem latin1Decode_eq (bs : List UInt8) :
    latin1Decode bs = String.ofList (CompactString.latin1Chars bs) := rfl

/-! ## `latin1+utf16` loading -/

theorem loadRange_latin1Utf16 (a : AddrType) (n : Nat) :
    loadRange .latin1Utf16 a n =
      ⟨.two, CompactString.payloadLength (utf16TagBit a) n,
        if CompactString.isTagged (utf16TagBit a) n then .utf16 else .latin1⟩ := by
  simp only [loadRange, CompactString.payloadLength, isUtf16Tagged_eq, untagUtf16_eq]
  split <;> rfl

/-- On the bytes it names, the `latin1+utf16` load decodes exactly the compact string read back
by `CompactString.ofPayload?`. -/
theorem decode_loadRange_latin1Utf16 {a : AddrType} {n : Nat} {bytes : List UInt8}
    (h : bytes.length = CompactString.payloadLength (utf16TagBit a) n) :
    (loadRange .latin1Utf16 a n).codec.decode? bytes =
      ((CompactString.ofPayload? (utf16TagBit a) n bytes).bind CompactString.decode?).map
        String.ofList := by
  rw [loadRange_latin1Utf16]
  simp only [CompactString.ofPayload?, h, ne_eq, not_true_eq_false, ite_false]
  split
  · simp only [Codec.decode?, utf16Decode?_eq, UTF16.decodeBytes]
    cases Silmaril.Formats.Utf16.units .little bytes <;> rfl
  · rfl

/-! ## `latin1+utf16` storing chooses the canonical representation -/

theorem length_takeWhile_eq_iff {p : Char → Bool} {l : List Char} :
    (l.takeWhile p).length = l.length ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp
  | cons x l ih =>
    by_cases hx : p x = true
    · simp [hx, ih]
    · simp only [List.takeWhile_cons, hx, Bool.false_eq_true, ite_false, List.length_nil,
        List.length_cons, List.mem_cons, forall_eq_or_imp, false_and, iff_false]
      omega

theorem prefixBelow_eq_length_iff (s : String) :
    prefixBelow 0x100 s = s.length ↔ CompactString.IsLatin1 s.toList := by
  unfold prefixBelow CompactString.IsLatin1
  rw [← String.length_toList, length_takeWhile_eq_iff]
  simp

theorem utf16Encode_length_div_two (s : String) :
    (utf16Encode s).length / 2 = (UTF16.encodeChars s.toList).length := by
  rw [utf16Encode_eq, UTF16.encodeBytes,
    Silmaril.Formats.Unicode.CompactString.length_serialize_little]
  omega

theorem encodeChars_length_of_isLatin1 {cs : List Char} (h : CompactString.IsLatin1 cs) :
    (UTF16.encodeChars cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self ..)
    simp only [UTF16.encodeChars, List.flatMap_cons, List.length_append, List.length_cons]
    rw [show UTF16.encodeChar c = [UInt16.ofNat c.toNat] by
      simp [UTF16.encodeChar, UTF16.encodeNat, show c.toNat < 0x10000 by omega]]
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [UTF16.encodeChars] at this
    simp [this]; omega

theorem taggedLength_encode_latin1 {a : AddrType} {s : String}
    (h : CompactString.IsLatin1 s.toList) :
    CompactString.taggedLength (utf16TagBit a) (CompactString.encode s.toList) = s.length := by
  simp [CompactString.encode, h, CompactString.taggedLength, String.length_toList]

theorem taggedLength_encode_utf16 {a : AddrType} {s : String}
    (h : ¬ CompactString.IsLatin1 s.toList) :
    CompactString.taggedLength (utf16TagBit a) (CompactString.encode s.toList) =
      tagUtf16 a ((utf16Encode s).length / 2) := by
  simp only [CompactString.encode, h, ite_false, CompactString.taggedLength,
    utf16Encode_length_div_two]
  cases a <;> rfl

/-- `store_string_to_latin1_or_utf16` returns the tagged length of the canonical compact form. -/
theorem storeStringToLatin1OrUtf16_taggedCodeUnits (a : AddrType) (s : String) (n : Nat) :
    (storeStringToLatin1OrUtf16 a s n).taggedCodeUnits =
      CompactString.taggedLength (utf16TagBit a) (CompactString.encode s.toList) := by
  unfold storeStringToLatin1OrUtf16
  by_cases h : prefixBelow 0x100 s = s.length
  · simp only [h, ite_true]
    rw [taggedLength_encode_latin1 ((prefixBelow_eq_length_iff s).mp h)]
  · simp only [h, ite_false]
    rw [taggedLength_encode_utf16 (fun hl => h ((prefixBelow_eq_length_iff s).mpr hl))]

/-- `store_probably_utf16_to_latin1_or_utf16` returns the tagged length of the canonical compact
form. -/
theorem storeProbablyUtf16ToLatin1OrUtf16_taggedCodeUnits (a : AddrType) (s : String) (n : Nat) :
    (storeProbablyUtf16ToLatin1OrUtf16 a s n).taggedCodeUnits =
      CompactString.taggedLength (utf16TagBit a) (CompactString.encode s.toList) := by
  unfold storeProbablyUtf16ToLatin1OrUtf16
  have hiff : (s.toList.any fun c => decide (c.toNat ≥ 0x100)) = true ↔
      ¬ CompactString.IsLatin1 s.toList := by
    simp [CompactString.IsLatin1]
  by_cases h : (s.toList.any fun c => decide (c.toNat ≥ 0x100)) = true
  · simp only [h, ite_true]
    rw [taggedLength_encode_utf16 (hiff.mp h)]
  · simp only [h, Bool.false_eq_true, ite_false]
    have hl : CompactString.IsLatin1 s.toList := Classical.not_not.mp (mt hiff.mpr h)
    rw [taggedLength_encode_latin1 hl, utf16Encode_length_div_two,
      encodeChars_length_of_isLatin1 hl, String.length_toList]

/-- Every store into a `latin1+utf16` memory returns the tagged length of the canonical compact
form of the string, for values satisfying the reference's code-unit assertions. -/
theorem storeStringIntoRange_latin1Utf16_taggedCodeUnits {a : AddrType} {v : StringValue}
    (hv : v.Consistent a) :
    (storeStringIntoRange .latin1Utf16 a v).taggedCodeUnits =
      CompactString.taggedLength (utf16TagBit a) (CompactString.encode v.str.toList) := by
  obtain ⟨str, enc, t⟩ := v
  cases enc with
  | utf8 =>
    simp only [storeStringIntoRange]; exact storeStringToLatin1OrUtf16_taggedCodeUnits a _ _
  | utf16 =>
    simp only [storeStringIntoRange]; exact storeStringToLatin1OrUtf16_taggedCodeUnits a _ _
  | latin1Utf16 =>
    by_cases ht : isUtf16Tagged a t = true
    · simp only [storeStringIntoRange, StringValue.simpleCodec, ht, ite_true]
      exact storeProbablyUtf16ToLatin1OrUtf16_taggedCodeUnits a _ _
    · simp only [storeStringIntoRange, StringValue.simpleCodec, ht, Bool.false_eq_true, ite_false]
      simp only [StringValue.Consistent, ht, Bool.false_eq_true, ite_false] at hv
      obtain ⟨hlen, hlat⟩ := hv
      have hl : CompactString.IsLatin1 str.toList := by
        simpa [isLatin1, CompactString.IsLatin1] using hlat
      simp only [storeStringCopy, StringValue.codeUnits, ht, Bool.false_eq_true, ite_false]
      rw [taggedLength_encode_latin1 hl, hlen]

end Silmaril.Proofs.Wasm.Component.Reference.ABI.String.Unicode

end
