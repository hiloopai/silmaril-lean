module

public import Silmaril.Numeric.BenJoffeFast64Int32.Defs
import Silmaril.Numeric.Gregorian.AlgorithmBridge.Thms
import Silmaril.Proofs.Numeric.BenJoffeFast64Int32.Words

public section

namespace Silmaril.Proofs.Numeric.BenJoffeFast64Int32

open Silmaril.Numeric
open Gregorian (CivilDate yearStart)
open BenJoffeFast64Int32
open BenJoffeFastDate64 (Profile high64)

theorem effectiveDay_bounds (day : BitVec 32) :
    minExactDay ≤ effectiveDay day ∧ effectiveDay day ≤ dayShift := by
  have lo := day.le_toInt
  have hi := BitVec.toInt_lt (x := day)
  change -2147483648 ≤ day.toInt at lo
  change day.toInt < 2147483648 at hi
  change -2147476476 ≤ effectiveDay day ∧ effectiveDay day ≤ 2147490819
  unfold effectiveDay minExactDay
  split <;> omega

theorem reverseWord_eq (day : BitVec 32) :
    (reverseWord day).toNat = (dayShift - effectiveDay day).toNat := by
  have bounds := effectiveDay_bounds day
  have h : 0 ≤ dayShift - effectiveDay day ∧ dayShift - effectiveDay day < 4294967296 := by
    unfold minExactDay dayShift eras at bounds
    unfold dayShift eras
    omega
  have word : reverseWord day = BitVec.ofInt 32 (dayShift - effectiveDay day) := by
    unfold reverseWord effectiveDay
    rw [ofInt_sub, BitVec.ofInt_add, BitVec.ofInt_toInt]
    split <;> simp
  rw [word, toNat_ofInt_eq h.1 h.2]

-- Moving the wide origin by whole eras preserves the products at the same reverse count.
private def eraOffset : Int := eras - BenJoffeFastDate64.eras

private theorem residue4 (year : BitVec 64) :
    (year.setWidth 32 + BitVec.ofInt 32 (400 * eraOffset)) % 4 =
      (year % 4).setWidth 32 := by
  let offset := BitVec.ofInt 32 (400 * eraOffset)
  have multiple : offset.toNat % 4 = 0 := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_umod]
  change ((year.toNat % 4294967296 + offset.toNat) % 4294967296) % 4 =
    (year.toNat % 4) % 4294967296
  omega

private theorem finish_translate (profile : Profile) (year : BitVec 64) (part : BitVec 32) :
    finishWord profile (year.setWidth 32 + BitVec.ofInt 32 (400 * eraOffset)) part =
      let wide := BenJoffeFastDate64.finishWord profile year part
      { wide with year := (BitVec.ofInt 32 (wide.year + 400 * eraOffset)).toInt } := by
  have h : 32 ≤ 64 := by decide
  have bump (b : Prop) [Decidable b] :
      (if b then (1 : BitVec 64) else 0).setWidth 32 = (if b then 1 else 0) := by
    split <;> rfl
  unfold finishWord BenJoffeFastDate64.finishWord
  simp only [BitVec.setWidth_add _ _ h, BitVec.setWidth_mul _ _ h, narrow_sub h,
    BitVec.setWidth_setWidth_of_le _ h, BitVec.setWidth_eq, narrow_ofInt h, residue4]
  simp only [← bump, narrow_add_offset]

private theorem year_translate (num : BitVec 128) :
    BitVec.ofInt 32 yearShift - (high64 num).setWidth 32 =
      ((BitVec.ofInt 128 BenJoffeFastDate64.yearShift - (num >>> (64 : Nat))).setWidth 64).setWidth 32 +
        BitVec.ofInt 32 (400 * eraOffset) := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    narrow_sub (by decide), narrow_ofInt (by decide : 32 ≤ 128)]
  change BitVec.ofInt 32 yearShift - ((num >>> (64 : Nat)).setWidth 64).setWidth 32 =
    BitVec.ofInt 32 BenJoffeFastDate64.yearShift - (num >>> (64 : Nat)).setWidth 32 +
      BitVec.ofInt 32 (400 * eraOffset)
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm (-(num >>> (64 : Nat)).setWidth 32), ← BitVec.add_assoc, ← BitVec.ofInt_add]
  rfl

private theorem translate_words (profile : Profile) (day : BitVec 32) (wideDay : Int)
    (rev : (reverseWord day).setWidth 64 =
      BitVec.ofInt 64 BenJoffeFastDate64.dayShift - BitVec.ofInt 64 wideDay) :
    decodeWord profile day =
      let wide := BenJoffeFastDate64.decodeWord profile (BitVec.ofInt 64 wideDay)
      { wide with year := (BitVec.ofInt 32 (wide.year + 400 * eraOffset)).toInt } := by
  unfold decodeWord BenJoffeFastDate64.decodeWord
  simp only [← rev, year_translate]
  apply finish_translate

theorem civil_year_bounds {day : Int} (lo : -2147483648 ≤ day) (hi : day ≤ dayShift) :
    -5880000 < (CivilDate.ofEpochDay day).year ∧ (CivilDate.ofEpochDay day).year ≤ 5881600 := by
  let year := (CivilDate.ofEpochDay day).year
  have hy := (CivilDate.ofEpochDay_year_eq_iff (day := day) (year := year)).mp rfl
  change yearStart year ≤ day ∧ day < yearStart (year + 1) at hy
  change day ≤ 2147490819 at hi
  simp only [yearStart] at hy
  change -5880000 < year ∧ year ≤ 5881600
  omega

theorem decodeWord_effective (profile : Profile) (day : BitVec 32) :
    decodeWord profile day = CivilDate.ofEpochDay (effectiveDay day) := by
  let narrowDay := effectiveDay day
  let wideDay := narrowDay - 146097 * eraOffset
  have range := effectiveDay_bounds day
  have wideBounds : BenJoffeFastDate64.InRange wideDay := by
    change -690527216974164 ≤ wideDay ∧ wideDay ≤ 690527217032721
    have hi := range.2
    change narrowDay ≤ 2147490819 at hi
    change -690527216974164 ≤ narrowDay + 690525069541902 ∧
      narrowDay + 690525069541902 ≤ 690527217032721
    unfold minExactDay at range
    omega
  have wideSigned : (BitVec.ofInt 64 wideDay).toInt = wideDay := by
    apply BitVec.toInt_ofInt_eq_self (by decide)
    · exact Int.le_trans (by decide : -2 ^ (64 - 1) ≤ BenJoffeFastDate64.minDay) wideBounds.1
    · exact Int.lt_of_le_of_lt wideBounds.2 (by decide)
  have revBounds : 0 ≤ dayShift - narrowDay ∧ dayShift - narrowDay < 2 ^ (64 : Nat) := by
    have hi := range.2
    change narrowDay ≤ 2147490819 at hi
    change 0 ≤ 2147490819 - narrowDay ∧ 2147490819 - narrowDay < 2 ^ (64 : Nat)
    unfold minExactDay at range
    omega
  have sameReverse : (reverseWord day).setWidth 64 =
      BitVec.ofInt 64 BenJoffeFastDate64.dayShift - BitVec.ofInt 64 wideDay := by
    rw [← ofInt_sub]
    have h : BenJoffeFastDate64.dayShift - wideDay = dayShift - narrowDay := by
      change 690527217032721 - (narrowDay + 690525069541902) = 2147490819 - narrowDay
      omega
    rw [h]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le (by decide), reverseWord_eq, toNat_ofInt_eq revBounds.1 revBounds.2]
  have shiftedDay : wideDay + 146097 * eraOffset = narrowDay := by
    dsimp only [wideDay]
    omega
  have gregorian := (CivilDate.ofEpochDay_shift400 wideDay eraOffset)
  rw [shiftedDay] at gregorian
  have wordBounds : BenJoffeFastDate64.InRange (BitVec.ofInt 64 wideDay).toInt := by
    rwa [wideSigned]
  rw [translate_words profile day wideDay sameReverse,
    BenJoffeFastDate64.decodeWord_eq profile _ wordBounds, wideSigned]
  have bounds := civil_year_bounds (Int.le_trans (by decide : -2147483648 ≤ minExactDay) range.1) range.2
  change -5880000 < (CivilDate.ofEpochDay narrowDay).year ∧
    (CivilDate.ofEpochDay narrowDay).year ≤ 5881600 at bounds
  have yearEq : (CivilDate.ofEpochDay narrowDay).year =
      (CivilDate.ofEpochDay wideDay).year + 400 * eraOffset := congrArg CivilDate.year gregorian
  rw [yearEq] at bounds
  dsimp only
  rw [BitVec.toInt_ofInt_eq_self (by decide) (by exact Int.le_trans (by decide) (Int.le_of_lt bounds.1))
    (Int.lt_of_le_of_lt bounds.2 (by decide))]
  exact gregorian.symm

theorem decodeWord_eq_wide_iff (profile : Profile) (day : BitVec 32) :
    decodeWord profile day = BenJoffeFastDate64.decodeWord profile (day.signExtend 64) ↔
      minExactDay ≤ day.toInt := by
  have lo := day.le_toInt
  have hi := BitVec.toInt_lt (x := day)
  have sign : (day.signExtend 64).toInt = day.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have bounds : BenJoffeFastDate64.InRange (day.signExtend 64).toInt := by
    rw [sign]
    change -690527216974164 ≤ day.toInt ∧ day.toInt ≤ 690527217032721
    omega
  rw [decodeWord_effective, BenJoffeFastDate64.decodeWord_eq profile _ bounds, sign]
  by_cases guard : minExactDay ≤ day.toInt
  · simp [effectiveDay, Int.not_lt.mpr guard, guard]
  · have wrap := Int.lt_of_not_ge guard
    simp only [effectiveDay, wrap, ite_true, guard, iff_false]
    intro eq
    have same := congrArg CivilDate.toEpochDay? eq
    simp only [CivilDate.toEpochDay?_ofEpochDay, Option.some.injEq] at same
    omega

end Silmaril.Proofs.Numeric.BenJoffeFast64Int32
