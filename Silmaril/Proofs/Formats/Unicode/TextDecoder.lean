module

public import Silmaril.Formats.Unicode.TextDecoder.Defs
public import Silmaril.Formats.TextDecoder.Partial.Defs
import Silmaril.Formats.Unicode.CodePoint.Thms
import Silmaril.Formats.Unicode.UTF8.Thms
import Silmaril.Formats.Unicode.UTF16.Thms
import Silmaril.Formats.Unicode.WTF8.Thms

/-! Proofs for `Silmaril.Formats.Unicode.TextDecoder.Thms`. -/

public section

namespace Silmaril.Proofs.Formats.Unicode.TextDecoder

open Silmaril.Formats.TextDecoder
open Silmaril.Formats.Unicode
open Silmaril.Formats.Unicode.Decoders
open Silmaril.Formats.Utf16 (Endian)

theorem utf8Dec_eq_utf8StrictDec : utf8Dec = utf8StrictDec := by
  funext b
  simp only [utf8Dec, utf8StrictDec, Silmaril.Unicode.utf8?, UTF8.decodeStrict_eq_fromUTF8?,
    Option.map_map]
  cases String.fromUTF8? b.toByteArray <;> simp

theorem utf8Dec_eq_some_iff {b : List UInt8} {s : String} :
    utf8Dec b = some s ↔ b = UTF8.encodeChars s.toList := by
  rw [utf8Dec_eq_utf8StrictDec, utf8StrictDec, ← UTF8.decodeStrict_eq_some_iff]
  constructor
  · intro h
    cases hd : UTF8.decodeStrict b with
    | none => simp [hd] at h
    | some cs => simp only [hd, Option.map_some, Option.some.injEq] at h; subst h
                 simp [String.toList_ofList]
  · intro h; simp [h, String.ofList_toList]

theorem utf8Codeword_eq_some_iff {b : List UInt8} {c : Char} :
    Decoders.utf8Codeword b = some c ↔ b = UTF8.encodeChar c := by
  unfold Decoders.utf8Codeword
  constructor
  · intro h
    split at h
    · next c' hc => cases h; simpa using UTF8.decodeOneStrict_eq_some_iff.mp hc
    · cases h
  · intro h
    have : UTF8.decodeOneStrict b = some (c, []) :=
      UTF8.decodeOneStrict_eq_some_iff.mpr (by simp [h])
    rw [this]

theorem utf8Codeword_eq : Silmaril.Formats.TextDecoder.utf8Codeword = Decoders.utf8Codeword := by
  funext b
  apply Option.ext
  intro c
  rw [utf8Codeword_eq_some_iff]
  unfold Silmaril.Formats.TextDecoder.utf8Codeword
  constructor
  · intro h
    split at h
    · next s hs =>
      split at h
      · next c' hc =>
        cases h
        have := utf8Dec_eq_some_iff.mp hs
        rw [hc] at this; simpa [UTF8.encodeChars] using this
      · cases h
    · cases h
  · intro h
    have hs : utf8Dec b = some (String.ofList [c]) :=
      utf8Dec_eq_some_iff.mpr (by simp [UTF8.encodeChars, h])
    simp only [utf8Dec] at hs
    rw [hs]; simp

theorem utf16Codeword_eq_some_iff {us : List UInt16} {c : Char} :
    Decoders.utf16Codeword us = some c ↔ us = UTF16.encodeChar c := by
  unfold Decoders.utf16Codeword
  constructor
  · intro h
    split at h
    · next c' hc => cases h; simpa using UTF16.decodeOne_eq_some_iff.mp hc
    · cases h
  · intro h
    have : UTF16.decodeOne us = some (c, []) :=
      UTF16.decodeOne_eq_some_iff.mpr (by simp [h])
    rw [this]

/-- The bytes of one character agree between `Silmaril.Unicode.utf16` and `UTF16`. -/
theorem utf16Units_bytes (be : Bool) (c : Char) :
    (Silmaril.Unicode.utf16Units c).flatMap (Silmaril.Unicode.unitBytes be) =
      Silmaril.Formats.Utf16.serialize (if be then .big else .little) (UTF16.encodeChar c) := by
  have hc := c.valid
  simp only [UInt32.isValidChar, Nat.isValidChar] at hc
  have hn : c.toNat < 0x110000 := by simp only [Char.toNat]; omega
  simp only [Silmaril.Unicode.utf16Units, UTF16.encodeChar, UTF16.encodeNat,
    Silmaril.Formats.Utf16.serialize]
  split <;> cases be <;>
    simp [Silmaril.Unicode.unitBytes, Silmaril.Formats.Utf16.unitBytes, UInt16.toNat_ofNat',
      ← UInt8.toNat_inj, UInt8.toNat_ofNat'] <;> omega

theorem utf16_eq_encodeBytes (be : Bool) (s : String) :
    Silmaril.Unicode.utf16 be s = UTF16.encodeBytes (if be then .big else .little) s.toList := by
  simp only [Silmaril.Unicode.utf16, UTF16.encodeBytes, UTF16.encodeChars,
    Silmaril.Formats.Utf16.serialize, List.flatMap_assoc]
  congr 1; funext c
  exact utf16Units_bytes be c

theorem utf16Dec_eq (be : Bool) : utf16Dec be = utf16BytesDec (if be then .big else .little) := by
  funext b
  apply Option.ext
  intro s
  simp only [utf16Dec, Silmaril.Unicode.utf16?_eq_some_iff, utf16_eq_encodeBytes, utf16BytesDec,
    Option.map_eq_some_iff]
  constructor
  · intro h; exact ⟨s.toList, UTF16.decodeBytes_eq_some_iff.mpr h.symm, String.ofList_toList⟩
  · rintro ⟨cs, h, rfl⟩
    rw [String.toList_ofList]; exact (UTF16.decodeBytes_eq_some_iff.mp h).symm

theorem uint32Char_eq : uint32Char = UTF32.decodeUnit? := by
  funext u
  simp only [uint32Char, natChar, UTF32.decodeUnit?]
  by_cases h : u.isValidChar
  · have h' : u.toNat.isValidChar := h
    simp only [h, dite_true, ite_true, Option.some.injEq]
    apply Char.ext
    apply UInt32.toNat_inj.mp
    simp [Char.ofNat, Char.ofNatAux, h']
  · have h' : ¬ u.toNat.isValidChar := h
    simp [h]

theorem natChar_eq (n : Nat) : natChar n = (CodePoint.ofNat? n).bind CodePoint.toChar? := by
  simp only [natChar, CodePoint.ofNat?]
  by_cases h1 : n < 0x110000
  · simp only [h1, dite_true, Option.bind_some, CodePoint.toChar?]
    by_cases h2 : IsSurrogate n
    · have : ¬ n.isValidChar := by simp only [Nat.isValidChar, IsSurrogate] at *; omega
      simp [h2, this]
    · have : n.isValidChar := by simp only [Nat.isValidChar, IsSurrogate] at *; omega
      simp [h2, this]
  · have : ¬ n.isValidChar := by simp only [Nat.isValidChar] at *; omega
    simp [h1, this]

theorem wtf8StrictDec_eq : wtf8StrictDec = utf8StrictDec := by
  funext b; simp [wtf8StrictDec, utf8StrictDec, WTF8.toScalars?_eq_decodeStrict]

theorem utf8Dec_le_wtf8LossyDec : PDec.of utf8Dec ≤ PDec.of wtf8LossyDec := by
  intro b s h
  have h := utf8Dec_eq_some_iff.mp h
  simp [wtf8LossyDec, h, WTF8.toScalarsLossy_encodeChars, String.ofList_toList]

end Silmaril.Proofs.Formats.Unicode.TextDecoder

end
