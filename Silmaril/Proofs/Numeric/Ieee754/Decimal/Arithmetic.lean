module

public import Silmaril.Numeric.Ieee754.Decimal.Defs
import Silmaril.Proofs.Numeric.Ieee754.Decimal.Conversion
import Silmaril.Numeric.Ieee754.DecimalNormalization

/-! # Preferred decimal exponents and arithmetic delivery -/

public section

namespace Silmaril.Proofs.Numeric.Ieee754.Decimal

open Silmaril.Numeric.Ieee754 Silmaril.Numeric.Ieee754.Decimal

variable {F : DecimalFormat}

-- Trimming a nonzero coefficient reaches the target or exhausts the factors of ten.
private theorem trim_exponent (k : Nat) (n : Number) (nz : n.coefficient ≠ 0) :
    let r := trim k n
    n.exponent ≤ r.exponent ∧ r.exponent ≤ n.exponent + k ∧
      (r.exponent = n.exponent + k ∨ r.coefficient % 10 ≠ 0) := by
  induction k generalizing n with
  | zero => simp [trim]
  | succ k ih =>
    simp only [trim]
    split
    · rename_i h
      have hd : n.coefficient % 10 = 0 := by simpa [nz] using h
      obtain ⟨lo, hi, stop⟩ := ih ⟨n.coefficient / 10, n.exponent + 1⟩ (by dsimp; omega)
      dsimp only at lo hi stop
      omega
    · rename_i h
      have hd : n.coefficient % 10 ≠ 0 := by simpa [nz] using h
      omega

private theorem prefer_spec (q : Int) (n : Number) (hn : F.Fits n)
    (fine : ∀ m, F.Fits m → m.value = n.value → n.exponent ≤ m.exponent) :
    let r := prefer F q n
    F.Fits r ∧ r.value = n.value ∧ ∀ m, F.Fits m → m.value = r.value →
      (r.exponent - q).natAbs ≤ (m.exponent - q).natAbs := by
  obtain ⟨⟨small, lo⟩, hi⟩ := hn
  unfold prefer
  dsimp only
  split
  · rename_i hz
    refine ⟨⟨⟨by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩,
      by simp [Number.value, hz], ?_⟩
    intro m hm _
    obtain ⟨⟨_, ml⟩, mu⟩ := hm
    dsimp only
    omega
  · rename_i nz
    let k := (max F.qmin (min F.qmax q) - n.exponent).toNat
    obtain ⟨lower, upper, stop⟩ := trim_exponent k n nz
    have valid : F.Fits (trim k n) :=
      ⟨⟨(trim_coefficient_le k n).trans_lt small, lo.trans lower⟩, by omega⟩
    refine ⟨valid, trim_value k n, ?_⟩
    intro m hm he
    have ml := fine m hm (he.trans (trim_value k n))
    have mu := hm.2
    change ((trim k n).exponent - q).natAbs ≤ _
    rcases stop with reached | stuck
    · omega
    · have endOfCohort : m.exponent ≤ (trim k n).exponent :=
        le_of_not_gt fun lt => stuck (divisible_of_coarser (trim k n) m he lt)
      omega

private theorem preferred_spec (q : Int) (out : Result (Decimal F))
    (fine : ∀ b n hn, out.value = .finite b n hn →
      ∀ m, F.Fits m → m.value = n.value → n.exponent ≤ m.exponent) :
    (withPreferred q out).value.datum = out.value.datum ∧
    (withPreferred q out).flags = out.flags ∧ Cohort q (withPreferred q out) := by
  obtain ⟨v, flags⟩ := out
  cases v with
  | inf | nan => simp [withPreferred, Cohort]
  | finite b n hn =>
    have least := fine b n hn rfl
    by_cases hi : flags.inexact
    · simpa [withPreferred, Cohort, hi] using least
    · obtain ⟨valid, eq, nearest⟩ := prefer_spec q n hn least
      simpa [withPreferred, Cohort, hi, valid, datum, eq] using nearest

theorem deliver_spec (mode : RoundingMode) (p : NaNPolicy) (xs : List (Decimal F))
    (q : Int) (e : Std.Exact ℚ) : Deliver mode p xs q e (deliver mode p xs q e) := by
  cases e with
  | nan inv =>
    refine ⟨?_, rfl, rfl⟩
    change (quietNaN p xs).datum = .nan false
    cases p <;> simp only [quietNaN] <;> (try split) <;> rfl
  | inf => rfl
  | num neg x =>
    obtain ⟨hd, hf, hc⟩ := preferred_spec q (roundWith F mode neg |x|)
      (roundWith_finest F mode neg |x| (abs_nonneg x))
    refine ⟨?_, hc⟩
    obtain ⟨d, u, hb, hr⟩ := roundWith_spec F mode neg |x| (abs_nonneg x)
    refine ⟨d, u, hb, ?_⟩
    dsimp only [deliver] at hr ⊢
    split at hr
    · rename_i h
      rw [ite_eq_left h, hr]
      rfl
    · rename_i h
      rw [ite_eq_right h, hd, hf]
      exact hr

end Silmaril.Proofs.Numeric.Ieee754.Decimal
