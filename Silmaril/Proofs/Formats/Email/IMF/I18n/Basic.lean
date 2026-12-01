module

public import Silmaril.Formats.Email.IMF.I18n.Defs

@[expose] public section

namespace Silmaril.Proofs.Formats.Email.IMF.I18n

open Silmaril.Formats Silmaril.Formats.Email.IMF.I18n

theorem mem_utf8NonAscii_iff {w : List UInt8} :
    w ∈ utf8NonAscii ↔ ∃ c : Char, w = Utf8.encode [c] ∧ 0x80 ≤ c.toNat := by
  constructor
  · intro h
    obtain ⟨cs, rfl⟩ := Utf8.isWellFormed_iff_exists_chars.mp (Utf8.good_multibyte _ h)
    obtain ⟨c, rfl, hc⟩ := Utf8.encode_mem_multibyte.mp h
    exact ⟨c, rfl, hc⟩
  · rintro ⟨c, rfl, hc⟩
    exact Utf8.encode_mem_multibyte.mpr ⟨c, rfl, hc⟩

private theorem decodeHead_iff {input : List UInt8} {c : Char} :
    (input.take 4).toByteArray.utf8DecodeChar? 0 = some c ↔
      ∃ tail, input = String.utf8EncodeChar c ++ tail := by
  constructor
  · intro h
    obtain ⟨tail, ht⟩ := ByteArray.exists_of_utf8DecodeChar?_eq_some h
    have split := congrArg (fun b : ByteArray => b.data.toList) ht
    simp at split
    exact ⟨tail.data.toList ++ input.drop 4, by
      rw [← List.append_assoc, ← split, List.take_append_drop]⟩
  · rintro ⟨tail, rfl⟩
    have bound : (String.utf8EncodeChar c).length ≤ 4 := by simpa using c.utf8Size_le_four
    rw [List.take_append, List.take_of_length_le bound, List.toByteArray_append]
    exact ByteArray.utf8DecodeChar?_utf8EncodeChar_append

theorem takeNonAscii?_iff {input w rest : List UInt8} :
    takeNonAscii? input = some (w, rest) ↔ Span utf8NonAscii input w rest := by
  constructor
  · cases hd : (input.take 4).toByteArray.utf8DecodeChar? 0 with
    | none => simp [takeNonAscii?, hd]
    | some c =>
      by_cases hc : 0x80 ≤ c.toNat
      · obtain ⟨tail, rfl⟩ := decodeHead_iff.mp hd
        simp [takeNonAscii?, hd, hc, ← String.length_utf8EncodeChar]
        rintro rfl rfl
        exact ⟨rfl, mem_utf8NonAscii_iff.mpr ⟨c, by simp [Utf8.encode], hc⟩⟩
      · simp [takeNonAscii?, hd, hc]
  · rintro ⟨rfl, hw⟩
    obtain ⟨c, he, hc⟩ := mem_utf8NonAscii_iff.mp hw
    have enc : w = String.utf8EncodeChar c := by simpa [Utf8.encode] using he
    subst w
    have hd := (decodeHead_iff (c := c) (input := String.utf8EncodeChar c ++ rest)).mpr ⟨rest, rfl⟩
    simp [takeNonAscii?, hd, hc, ← String.length_utf8EncodeChar]

theorem measureLine?_iff {w : List UInt8} {n : LineLengths} :
    measureLine? w = some n ↔ 13 ∉ w ∧ 10 ∉ w ∧
      ∃ cs, w = Utf8.encode cs ∧ n = ⟨w.length, cs.length⟩ := by
  by_cases clean : 13 ∉ w ∧ 10 ∉ w
  · obtain ⟨cr, lf⟩ := clean
    simp only [measureLine?, cr, lf, not_false_eq_true, and_self, true_and]
    constructor
    · cases h : String.fromUTF8? w.toByteArray with
      | none => simp
      | some s =>
        rintro ⟨⟩
        exact ⟨s.toList, by simpa using Utf8.fromUTF8?_eq_some h, rfl⟩
    · rintro ⟨cs, rfl, rfl⟩
      obtain ⟨s, hs, rfl⟩ := Utf8.fromUTF8?_encode cs
      simp [hs, String.length_toList]
  · rw [← and_assoc]
    simp [measureLine?, clean]

end Silmaril.Proofs.Formats.Email.IMF.I18n
