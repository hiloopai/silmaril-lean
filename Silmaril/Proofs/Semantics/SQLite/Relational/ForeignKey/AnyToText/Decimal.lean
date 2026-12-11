module

public import Silmaril.Semantics.SQLite.Relational.ForeignKey.AnyToText.Defs
import Silmaril.Semantics.SQLite.Relational.ForeignKey.TextNoCase.Thms

public section

namespace Silmaril.Proofs.SQLite.Relational.ForeignKey.AnyToText

open Silmaril.SQLite.Relational
open Silmaril.SQLite.Relational.ForeignKey
open Silmaril.SQLite.Relational.ForeignKey.AnyToText

private theorem chars (i : Int64) : (toString i.toInt).toList = decimalChars i := by
  simp only [decimalChars, Int.toString_eq_repr]
  rw [Int.repr_eq_ite]
  by_cases h : 0 ≤ i.toInt
  · simp [h, Nat.toList_repr, show ¬i.toInt < 0 by omega, show i.toInt.toNat = i.toInt.natAbs by omega]
  · simp [h, Nat.toList_repr, show i.toInt < 0 by omega, show (-i.toInt).toNat = i.toInt.natAbs by omega]

private theorem char_bounds {i : Int64} {c : Char} (h : c ∈ decimalChars i) :
    45 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  rcases List.mem_append.mp h with sign | digit
  · split at sign <;> simp_all
  · have range := Char.isDigit_iff_toNat.mp
      (Nat.isDigit_of_mem_toDigits (by decide) (by decide) digit)
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at range
    omega

theorem rendered_bytes (i : Int64) :
    (Text.utf8 (toString i.toInt)).bytes.data.toList = decimalBytes i := by
  change (toString i.toInt).toByteArray.data.toList = _
  rw [← String.utf8Encode_toList, chars]
  change (decimalChars i).flatMap String.utf8EncodeChar = decimalBytes i
  unfold decimalBytes
  rw [List.map_eq_flatMap, List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro c hc
  apply String.utf8EncodeChar_eq_singleton
  apply Char.utf8Size_eq_one_iff.mpr
  change c.toNat ≤ 127
  exact (char_bounds hc).2.trans (by decide)

private theorem byte_bounds {i : Int64} {b : UInt8} (h : b ∈ decimalBytes i) :
    45 ≤ b ∧ b ≤ 57 := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  change 45 ≤ c.val.toUInt8.toNat ∧ c.val.toUInt8.toNat ≤ 57
  have range := char_bounds hc
  change 45 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 at range
  simp only [UInt32.toNat_toUInt8]
  omega

theorem rendered_supported (i : Int64) :
    TextNoCase.supported (.text (.utf8 (toString i.toInt))) = true := by
  have roundtrip (s : String) : String.fromUTF8? s.toByteArray = some s := by
    simp [String.fromUTF8?, s.isValidUTF8]
  have nz : (0 : UInt8) ∉ decimalBytes i := fun h => by
    have := (byte_bounds h).1
    contradiction
  simp only [TextNoCase.supported, rendered_bytes]
  simp [Text.utf8, roundtrip, nz]

theorem rendered_fold (i : Int64) :
    TextNoCase.fold (.utf8 (toString i.toInt)) = decimalBytes i := by
  rw [TextNoCase.fold, rendered_bytes]
  refine (List.map_congr_left ?_).trans (List.map_id' _)
  intro b hb
  have lt : ¬65 ≤ b := by
    change ¬65 ≤ b.toNat
    have h : b.toNat ≤ 57 := (byte_bounds hb).2
    omega
  simp [lt]

/-- A folded ASCII letter cannot occur in the decimal rendering. -/
theorem decimal_match (i : Int64) (p : Text) :
    decimalBytes i = TextNoCase.fold p ↔ decimalBytes i = p.bytes.data.toList := by
  constructor
  · intro h
    rw [h]
    unfold TextNoCase.fold
    refine (List.map_congr_left ?_).trans (List.map_id' _)
    intro b hb
    split
    · rename_i upper
      have mem : b + 32 ∈ decimalBytes i := by
        rw [h, TextNoCase.fold]
        exact List.mem_map.mpr ⟨b, hb, by simp only [upper, ↓reduceIte]⟩
      have small : (b + 32).toNat ≤ 57 := (byte_bounds mem).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at upper
      change 65 ≤ b.toNat ∧ b.toNat ≤ 90 at upper
      rw [UInt8.toNat_add] at small
      change (b.toNat + 32) % 256 ≤ 57 at small
      omega
    · rfl
  · intro h
    rw [TextNoCase.fold, ← h, ← rendered_bytes i]
    exact (rendered_bytes i).trans (rendered_fold i).symm

private theorem no_padding (n : Nat) (hn : 0 < n) :
    (Nat.toDigits 10 n).head? ≠ some '0' := by
  by_cases small : n < 10
  · simp [Nat.toDigits_of_lt_base small, Nat.ne_of_gt hn]
  · rw [Nat.toDigits_of_base_le (by decide) (by omega),
      List.head?_append_of_ne_nil _ Nat.toDigits_ne_nil]
    exact no_padding (n / 10) (by omega)
termination_by n

theorem magnitude_digits (i : Int64) :
    let ds := Nat.toDigits 10 i.toInt.natAbs
    0 < ds.length ∧ ds.length ≤ 19 ∧ Nat.ofDigitChars 10 ds 0 = i.toInt.natAbs ∧
      (ds.head? = some '0' ↔ i.toInt = 0) := by
  have low := Int64.le_toInt i
  have high := Int64.toInt_lt i
  have fits : i.toInt.natAbs < 10 ^ 19 := by omega
  refine ⟨Nat.length_toDigits_pos, (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr fits,
    Nat.ofDigitChars_ten_toDigits, ?_⟩
  by_cases zero : i.toInt = 0
  · simp [zero]
  · simp [zero, no_padding i.toInt.natAbs (by omega)]

end Silmaril.Proofs.SQLite.Relational.ForeignKey.AnyToText
