module

public import Silmaril.Numeric.Gregorian.JoffeJanuary.Defs
import Silmaril.Numeric.Gregorian.Thms
import Init.Data.SInt.Lemmas
import Init.Data.UInt.Lemmas

public section

namespace Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary

open Silmaril.Numeric.Gregorian
open Silmaril.Numeric.Gregorian.JoffeJanuary
open Silmaril.Numeric.Gregorian.JoffeJanuary.Internal

theorem centuryLeap_eq (year : Int) : centuryLeap year = isLeapYear year := by
  rw [Bool.eq_iff_iff, isLeapYear_iff]
  simp only [centuryLeap, decide_eq_true_eq, Int.dvd_iff_emod_eq_zero]
  split <;> omega

theorem quarterCenturyLeap_eq (year : Int) : quarterCenturyLeap year = isLeapYear year := by
  rw [Bool.eq_iff_iff, isLeapYear_iff]
  simp only [quarterCenturyLeap, decide_eq_true_eq, Int.dvd_iff_emod_eq_zero]
  split <;> omega

-- In each residue class the low product is affine in the quotient q.
-- Check both endpoints of the q interval against a single wrap and cutoff.
private def endpoints (width mul bias cut lo hi r : Int) : Prop :=
  let first := mul * r + bias + 4 * ((lo - r + 99) / 100)
  let last := mul * r + bias + 4 * ((hi - r) / 100)
  let base := width * (first / width)
  base ≤ first ∧ last < base + width ∧
    if r = 0 then last < base + cut else base + cut ≤ first

private instance (width mul bias cut lo hi r : Int) :
    Decidable (endpoints width mul bias cut lo hi r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ if r = 0 then _ else _))

private theorem reciprocal_test {width mul bias cut lo hi x : Int}
    (product : ∃ k : Int, mul * 100 = width * k + 4)
    (bounds : lo ≤ x ∧ x ≤ hi) (four : x % 4 = 0)
    (cert : ∀ r : Fin 25, endpoints width mul bias cut lo hi (4 * (r.val : Int))) :
    ((x * mul + bias) % width < cut ↔ x % 100 = 0) := by
  obtain ⟨k, hk⟩ := product
  let q := x / 100
  let r := x % 100
  have decompose : x = r + 100 * q := (Int.emod_add_mul_ediv x 100).symm
  have remainder : r % 4 = 0 := by change x % 100 % 4 = 0; omega
  let i : Fin 25 := ⟨(r / 4).toNat, by dsimp [r]; omega⟩
  have phase : 4 * (i.val : Int) = r := by simp only [i]; omega
  have checked := cert i
  rw [phase] at checked
  let first := mul * r + bias + 4 * ((lo - r + 99) / 100)
  let last := mul * r + bias + 4 * ((hi - r) / 100)
  let base := width * (first / width)
  change base ≤ first ∧ last < base + width ∧
    (if r = 0 then last < base + cut else base + cut ≤ first) at checked
  let value := mul * r + bias + 4 * q
  have range : first ≤ value ∧ value ≤ last := by
    have hq : (lo - r + 99) / 100 ≤ q ∧ q ≤ (hi - r) / 100 := by omega
    dsimp only [first, last, value]
    omega
  have low : (x * mul + bias) % width = value - base := by
    have expand : x * mul + bias = value + width * (q * k) := by
      conv => lhs; rw [decompose, Int.add_mul, Int.mul_assoc, Int.mul_comm q mul,
        ← Int.mul_assoc, Int.mul_comm 100 mul, hk, Int.add_mul, Int.mul_assoc, Int.mul_comm r mul, Int.mul_comm k q]
      dsimp only [value]
      omega
    rw [expand, Int.add_mul_emod_self_left]
    conv => lhs; lhs; rw [show value = value - base + width * (first / width) by
      dsimp only [base]; omega]
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  change (x * mul + bias) % width < cut ↔ r = 0
  rw [low]
  by_cases hr : r = 0
  · have bound := checked.2.2
    rw [ite_eq_left hr] at bound
    exact iff_of_true (by omega) hr
  · have bound := checked.2.2
    rw [ite_eq_right hr] at bound
    exact iff_of_false (by omega) hr

private theorem reciprocal_eq {year width mul inputBias outputBias cutoff lo hi : Int}
    (align : inputBias % 100 = 0)
    (bounds : lo ≤ year + inputBias ∧ year + inputBias ≤ hi)
    (product : ∃ k : Int, mul * 100 = width * k + 4)
    (cert : ∀ r : Fin 25, endpoints width mul outputBias cutoff lo hi (4 * (r.val : Int))) :
    reciprocalLeap year width mul inputBias outputBias cutoff = isLeapYear year := by
  rw [← centuryLeap_eq]
  unfold reciprocalLeap centuryLeap
  by_cases h : year % 4 = 0
  · have phase := reciprocal_test product bounds (by omega) cert
    have exactCentury : ((year + inputBias) * mul + outputBias) % width < cutoff ↔
        year % 100 = 0 := by rw [phase]; omega
    simp only [exactCentury]
  · have h16 : year % 16 ≠ 0 := by omega
    split <;> split <;> simp [h, h16]

-- The lowest signed inputs lie below the bias. These three short intervals
-- check the wrapped product and the final leap result together.
private theorem fuzzy16_below :
    ∀ i : Fin 68, reciprocalLeap ((i.val : Int) - 32768) 65536 23593 32700 0 2622 =
      centuryLeap ((i.val : Int) - 32768) := by decide

private theorem fuzzy32_below :
    ∀ i : Fin 48, reciprocalLeap ((i.val : Int) - 2147483648) 4294967296 42949673
      2147483600 0 171798692 = centuryLeap ((i.val : Int) - 2147483648) := by decide

private theorem fuzzy64_below :
    ∀ i : Fin 8, reciprocalLeap ((i.val : Int) - 9223372036854775808) 18446744073709551616
      1106804644422573097 9223372036854775800 0 737869762948382065 =
      centuryLeap ((i.val : Int) - 9223372036854775808) := by decide

theorem fuzzy16_eq (year : Int16) : fuzzy16 year = isLeapYear year.toInt := by
  have lo := year.le_toInt
  have hi := year.toInt_lt
  change -32768 ≤ year.toInt at lo
  change year.toInt < 32768 at hi
  unfold fuzzy16
  by_cases below : year.toInt < -32700
  · let i : Fin 68 := ⟨(year.toInt + 32768).toNat, by omega⟩
    have eq : (i.val : Int) - 32768 = year.toInt := by dsimp [i]; omega
    rw [← centuryLeap_eq, ← eq]
    exact fuzzy16_below i
  · exact reciprocal_eq (by decide) (lo := 0) (hi := 65467) (by omega) ⟨36, by decide⟩
      (by decide)

theorem fuzzy32_eq (year : Int32) : fuzzy32 year = isLeapYear year.toInt := by
  have lo := year.le_toInt
  have hi := year.toInt_lt
  change -2147483648 ≤ year.toInt at lo
  change year.toInt < 2147483648 at hi
  unfold fuzzy32
  by_cases below : year.toInt < -2147483600
  · let i : Fin 48 := ⟨(year.toInt + 2147483648).toNat, by omega⟩
    have eq : (i.val : Int) - 2147483648 = year.toInt := by dsimp [i]; omega
    rw [← centuryLeap_eq, ← eq]
    exact fuzzy32_below i
  · exact reciprocal_eq (by decide) (lo := 0) (hi := 4294967295) (by omega) ⟨1, by decide⟩
      (by decide)

theorem fuzzy64_eq (year : Int64) : fuzzy64 year = isLeapYear year.toInt := by
  have lo := year.le_toInt
  have hi := year.toInt_lt
  change -9223372036854775808 ≤ year.toInt at lo
  change year.toInt < 9223372036854775808 at hi
  unfold fuzzy64
  by_cases below : year.toInt < -9223372036854775800
  · let i : Fin 8 := ⟨(year.toInt + 9223372036854775808).toNat, by omega⟩
    have eq : (i.val : Int) - 9223372036854775808 = year.toInt := by dsimp [i]; omega
    rw [← centuryLeap_eq, ← eq]
    exact fuzzy64_below i
  · exact reciprocal_eq (by decide) (lo := 0) (hi := 18446744073709551607) (by omega)
      ⟨6, by decide⟩ (by decide)

theorem fuzzyUnsigned32_eq (year : UInt32) : fuzzyUnsigned32 year = isLeapYear year.toNat := by
  have hi := year.toBitVec.isLt
  change year.toNat < 4294967296 at hi
  exact reciprocal_eq (by decide) (lo := 0) (hi := 4294967295) (by omega) ⟨1, by decide⟩
    (by decide)

theorem unrolled32_eq (year : Int32) : unrolled32 year = isLeapYear year.toInt := by
  have lo := year.le_toInt
  have hi := year.toInt_lt
  change -2147483648 ≤ year.toInt at lo
  change year.toInt < 2147483648 at hi
  exact reciprocal_eq (by decide) (lo := -2147483648) (hi := 2147483647) (by omega)
    ⟨-24, by decide⟩ (by decide)

theorem neri16_eq (year : Int16) : neri16 year = isLeapYear year.toInt := by
  have lo := year.le_toInt
  have hi := year.toInt_lt
  change -32768 ≤ year.toInt at lo
  change year.toInt < 32768 at hi
  exact reciprocal_eq (by decide) (lo := 536838032) (hi := 536903567) (by omega)
    ⟨1, by decide⟩ (by decide)

end Silmaril.Proofs.Numeric.Gregorian.JoffeJanuary
