module

public import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Operational.Defs
import Silmaril.Languages.Starlark.Binary64.GeneralFormat.Selection.Thms
import Silmaril.Languages.Starlark.Binary64.ScientificFormat.Thms
import Silmaril.Languages.Starlark.Binary64.ShortestDecimal.Thms
import Init.Data.List.Nat.TakeDrop

public section

namespace Silmaril.Proofs.Languages.Starlark.Binary64

open Silmaril.Languages.Starlark.Binary64

private theorem mantissa_eq {digits : List Char} {text : String} (h : GeneralMantissas digits text) :
    generalMantissa digits = text := by
  cases h
  · exact String.singleton_eq_ofList.symm
  · rfl

private theorem mantissa_run (digits : List Char) (nonempty : digits ≠ []) :
    GeneralMantissas digits (generalMantissa digits) := by
  cases digits with
  | nil => exact (nonempty rfl).elim
  | cons a rest =>
    cases rest with
    | nil => simpa only [generalMantissa, ← String.singleton_eq_ofList] using GeneralMantissas.single a
    | cons b rest => exact .multiple a b rest

private theorem layout_eq {upper : Bool} {digits : List Char} {point : Int} {text : String}
    (h : GeneralLayouts upper digits point text) : generalLayout upper digits point = text := by
  cases h with
  | @scientific _ point _ _ exponent mantissa suffix =>
    have scientific : point ≤ -4 ∨ 6 < point := by omega
    simp only [generalLayout, ite_eq_left scientific, mantissa_eq mantissa,
      (scientificExponentText_iff ..).mp suffix]
  | @leading _ point zeros lower place =>
    have fixed : ¬ (point ≤ -4 ∨ 6 < point) := by omega
    have nonpositive : point ≤ 0 := by omega
    have padding : (-point).toNat = zeros := by omega
    simp only [generalLayout, ite_eq_right fixed, ite_eq_left nonpositive, padding, generalZeros]
  | @interior whole fraction point wholeNonempty tailNonempty place upperBound =>
    have wholePositive : 0 < whole.length := List.length_pos_iff.mpr wholeNonempty
    have tailPositive : 0 < fraction.length := List.length_pos_iff.mpr tailNonempty
    have fixed : ¬ (point ≤ -4 ∨ 6 < point) := by omega
    have positive : ¬ point ≤ 0 := by omega
    have split : point.toNat = whole.length := by omega
    have inside : whole.length < (whole ++ fraction).length := by rw [List.length_append]; omega
    simp only [generalLayout, ite_eq_right fixed, ite_eq_right positive, split, ite_eq_left inside,
      List.take_left, List.drop_left]
  | @trailing digits point zeros positive upperBound place =>
    have fixed : ¬ (point ≤ -4 ∨ 6 < point) := by omega
    have notLeading : ¬ point ≤ 0 := by omega
    have after : ¬ point.toNat < digits.length := by omega
    have padding : point.toNat - digits.length = zeros := by omega
    simp only [generalLayout, ite_eq_right fixed, ite_eq_right notLeading, ite_eq_right after,
      padding, generalZeros]

private theorem layout_total (upper : Bool) (digits : List Char) (point : Int) (nonempty : digits ≠ []) :
    ∃ text, GeneralLayouts upper digits point text := by
  by_cases scientific : point ≤ -4 ∨ 6 < point
  · exact ⟨_, .scientific (by omega) (mantissa_run digits nonempty) ((scientificExponentText_iff ..).mpr rfl)⟩
  by_cases leading : point ≤ 0
  · exact ⟨_, .leading (zeros := (-point).toNat) (by omega) (by omega)⟩
  by_cases inside : point.toNat < digits.length
  · have firstLength : (digits.take point.toNat).length = point.toNat := List.length_take_of_le (by omega)
    have wholeNonempty : digits.take point.toNat ≠ [] := by
      apply List.length_pos_iff.mp
      rw [firstLength]
      omega
    have tailNonempty : digits.drop point.toNat ≠ [] := by
      apply List.length_pos_iff.mp
      rw [List.length_drop]
      omega
    have ran := GeneralLayouts.interior (upper := upper) (point := point) wholeNonempty tailNonempty
      (by rw [firstLength]; omega) (by omega)
    rw [List.take_append_drop] at ran
    exact ⟨_, ran⟩
  · exact ⟨_, .trailing (zeros := point.toNat - digits.length) (by omega) (by omega) (by omega)⟩

theorem generalLayouts_iff (upper : Bool) (digits : List Char) (point : Int) (text : String)
    (nonempty : digits ≠ []) : GeneralLayouts upper digits point text ↔ generalLayout upper digits point = text := by
  constructor
  · exact layout_eq
  · rintro rfl
    obtain ⟨_, h⟩ := layout_total upper digits point nonempty
    exact (layout_eq h).symm ▸ h

private theorem decimal_eq {upper : Bool} {selected : GeneralDecimal} {text : String}
    (h : GeneralDecimalTexts upper selected text) : generalDecimalText upper selected = text := by
  cases h with
  | zero zero => simp [generalDecimalText, zero]
  | @nonzero digits _ positive read layout =>
    subst digits
    simp only [generalDecimalText, ite_eq_right (Nat.ne_of_gt positive), layout_eq layout]

private theorem decimal_run (upper : Bool) (selected : GeneralDecimal) :
    GeneralDecimalTexts upper selected (generalDecimalText upper selected) := by
  by_cases zero : selected.coefficient = 0
  · simpa only [generalDecimalText, ite_eq_left zero] using (GeneralDecimalTexts.zero (upper := upper) zero)
  · have ran := GeneralDecimalTexts.nonzero (Nat.pos_of_ne_zero zero) rfl
        ((generalLayouts_iff upper _ _ _ Nat.toDigits_ne_nil).mpr rfl)
    exact decimal_eq ran ▸ ran

private theorem infinity_toNat : (0x7ff0000000000000 : UInt64).toNat = 0x7ff0000000000000 := rfl

private theorem candidate_none_iff (bits : UInt64) :
    generalCandidate bits = none ↔ 0x7fefffffffffffff < (abs bits).toNat := by
  rw [generalCandidate_eq, Option.map_eq_none_iff, shortestDecimal?_none_iff]
  rfl

private theorem infinity_none {bits : UInt64} (inf : abs bits = 0x7ff0000000000000) :
    generalCandidate bits = none := (candidate_none_iff bits).mpr (by rw [inf, infinity_toNat]; decide)

private theorem nan_none {bits : UInt64} (nan : 0x7ff0000000000000 < (abs bits).toNat) :
    generalCandidate bits = none := (candidate_none_iff bits).mpr (by omega)

private theorem text_eq {bits : UInt64} {upper : Bool} {text : String} (h : GeneralFloatText bits upper text) :
    generalFloatText upper bits = text := by
  cases h with
  | finite read layout => simp only [generalFloatText, read, decimal_eq layout]
  | infinity inf => simp only [generalFloatText, infinity_none inf, ite_eq_left inf]
  | nan nan =>
    have different : abs bits ≠ 0x7ff0000000000000 := by
      intro h
      rw [h, infinity_toNat] at nan
      omega
    simp only [generalFloatText, nan_none nan, ite_eq_right different]

theorem generalFloatText_iff (bits : UInt64) (upper : Bool) (text : String) :
    GeneralFloatText bits upper text ↔ generalFloatText upper bits = text := by
  constructor
  · exact text_eq
  · rintro rfl
    cases h : generalCandidate bits with
    | some selected =>
      exact text_eq (.finite h (decimal_run upper selected)) ▸ GeneralFloatText.finite h (decimal_run upper selected)
    | none =>
      by_cases inf : abs bits = 0x7ff0000000000000
      · exact text_eq (.infinity inf) ▸ GeneralFloatText.infinity inf
      · have above := (candidate_none_iff bits).mp h
        have ne : (abs bits).toNat ≠ 0x7ff0000000000000 := fun eq =>
          inf (UInt64.toNat_inj.mp (eq.trans infinity_toNat.symm))
        have ran : GeneralFloatText bits upper "nan" := .nan (by omega)
        exact text_eq ran ▸ ran

end Silmaril.Proofs.Languages.Starlark.Binary64
