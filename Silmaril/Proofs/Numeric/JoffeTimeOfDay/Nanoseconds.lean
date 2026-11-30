module

public import Silmaril.Numeric.JoffeTimeOfDay.Defs
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.Arithmetic
import Silmaril.Proofs.Numeric.JoffeTimeOfDay.WholeSeconds
import Init.Omega

public section

namespace Silmaril.Proofs.Numeric.JoffeTimeOfDay

open Silmaril.Numeric.JoffeTimeOfDay

theorem ns1_eq {t : Nat} (ht : t < 2255819000000000) :
    ns1 t = elapsedSubsecond 1000000000 t := by
  have h : t / 1000000000 ≤ 2255818 := by omega
  have h32 : t / 1000000000 < 2^32 := by omega
  simp only [ns1, elapsedSubsecond, Nat.mod_eq_of_lt h32, v2_eq h]

/-- Only the surviving low 32 bits of the wrapped product and subtraction matter. -/
private theorem subLow32 (x y r : Nat) (hx : x = y + r) (hr : r < 2^32) :
    sub32 x y = r := by
  unfold sub32
  rw [hx, Nat.add_mod, Nat.mod_eq_of_lt hr]
  have h : y % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  generalize y % 2^32 = residue at h ⊢
  by_cases hsum : residue + r < 2^32
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hwrap : (residue + r) % 2^32 = residue + r - 2^32 := by omega
    rw [hwrap]
    omega

theorem nanoResidue_word_eq (t seconds : Nat) :
    ((t % 2^64 + 2^64 - (seconds * 1000000000) % 2^32) % 2^64) % 2^32 =
      nanoResidue t seconds := by
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  unfold nanoResidue sub32
  have h : (seconds * 1000000000) % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
  generalize (seconds * 1000000000) % 2^32 = low at h ⊢
  omega

private theorem nanoResidue_eq (t : Nat) :
    nanoResidue t (t / 1000000000 % 2^32) = t % 1000000000 := by
  have hmul (x : Nat) : (x % 2^32 * 1000000000) % 2^32 = (x * 1000000000) % 2^32 := by
    rw [Nat.mul_mod (x % 2^32), Nat.mod_mod, ← Nat.mul_mod]
  unfold nanoResidue sub32
  rw [hmul]
  exact subLow32 t (t / 1000000000 * 1000000000) (t % 1000000000) (by omega) (by omega)

theorem ns2_eq {t : Nat} (ht : t < 2^64) : ns2 t = elapsedSubsecond 1000000000 t := by
  have hm : t / 1000000000 / 60 < 2^32 := by omega
  have hh : t / 1000000000 / 3600 < 2^32 := by omega
  have hmin : t / 60000000000 = t / 1000000000 / 60 :=
    (Nat.div_div_eq_div_mul t 1000000000 60).symm
  have hhour : t / 3600000000000 = t / 1000000000 / 3600 :=
    (Nat.div_div_eq_div_mul t 1000000000 3600).symm
  have hsec (x : Nat) : sub32 (x % 2^32) (x / 60 * 60) = x % 60 := by
    have h := subLow32 x (x / 60 * 60) (x % 60) (by omega) (by omega)
    simpa only [sub32, Nat.mod_mod] using h
  have hminute (x : Nat) : sub32 (x / 60) (x / 3600 * 60) = x / 60 % 60 :=
    subLow32 _ _ _ (by omega) (by omega)
  simp only [ns2, elapsedSubsecond, elapsed, hmin, hhour, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hh,
    hminute, hsec, nanoResidue_eq]

private theorem secondsReciprocal (x : Nat) (hx : x < 168750000000) :
    x * 9444732965740 / 2^64 = x / 1953125 := by
  apply Nat.div_eq_of_lt_le <;> omega

private theorem minutesReciprocal (x : Nat) (hx : x < 42187500000) :
    x * 629648864383 / 2^64 = x / 29296875 := by
  apply Nat.div_eq_of_lt_le <;> omega

private theorem hoursReciprocal (x : Nat) (hx : x < 10546875000) :
    x * 41976590959 / 2^64 = x / 439453125 := by
  apply Nat.div_eq_of_lt_le <;> omega

private theorem nanoSecondsReciprocal {t : Nat} (ht : t < 86400000000000) :
    t / 2^9 * 9444732965740 / 2^64 = t / 1000000000 := by
  rw [secondsReciprocal _ (by omega), Nat.div_div_eq_div_mul]

theorem ns3_eq {t : Nat} (ht : t < 86400000000000) :
    ns3 t = elapsedSubsecond 1000000000 t := by
  have hm : t / 2^11 * 629648864383 / 2^64 = t / 60000000000 := by
    rw [minutesReciprocal _ (by omega), Nat.div_div_eq_div_mul]
  have hh : t / 2^13 * 41976590959 / 2^64 = t / 3600000000000 := by
    rw [hoursReciprocal _ (by omega), Nat.div_div_eq_div_mul]
  simpa only [ns3, ns2, nanoSecondsReciprocal ht, hm, hh] using ns2_eq (by omega : t < 2^64)

private theorem nanoV2 {t seconds : Nat} (ht : t < 86400000000000)
    (hs : seconds = t / 1000000000) :
    (⟨v2 seconds, t - seconds * 1000000000⟩ : Subsecond) = elapsedSubsecond 1000000000 t := by
  rw [hs, v2_eq (by omega : t / 1000000000 ≤ 2255818)]
  have hr : t - t / 1000000000 * 1000000000 = t % 1000000000 := by omega
  rw [hr]
  rfl

theorem ns4_eq {t : Nat} (ht : t < 86400000000000) :
    ns4 t = elapsedSubsecond 1000000000 t :=
  nanoV2 ht (nanoSecondsReciprocal ht)

/-- Reassemble the split reciprocal. Division by its low-word scale discards only
    bits that the final shift would discard anyway. -/
private theorem splitReciprocal (x high low base divisor : Nat) (hb : 0 < base) :
    (x * high + x * low / base) / divisor =
      x * (high * base + low) / (base * divisor) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (x * high), ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div hb]

theorem ns5_eq {t : Nat} (ht : t < 86400000000000) :
    ns5 t = elapsedSubsecond 1000000000 t := by
  apply nanoV2 ht
  rw [splitReciprocal _ _ _ _ _ (by decide)]
  change t / 2^9 * 9444732965775 / 2^64 = _
  have hr : ∀ x : Nat, x < 168750000000 → x * 9444732965775 / 2^64 = x / 1953125 := by
    intro x hx
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hr _ (by omega), Nat.div_div_eq_div_mul]

theorem ns6_eq {t : Nat} (ht : t < 86400000000000) :
    ns6 t = elapsedSubsecond 1000000000 t := by
  apply nanoV2 ht
  rw [splitReciprocal _ _ _ _ _ (by decide)]
  change t / 2^9 * 73786976295 / 2^57 = _
  have hr : ∀ x : Nat, x < 168750000000 → x * 73786976295 / 2^57 = x / 1953125 := by
    intro x hx
    apply Nat.div_eq_of_lt_le <;> omega
  rw [hr _ (by omega), Nat.div_div_eq_div_mul]

end Silmaril.Proofs.Numeric.JoffeTimeOfDay
