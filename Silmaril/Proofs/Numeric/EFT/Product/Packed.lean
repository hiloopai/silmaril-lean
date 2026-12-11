module

public import Silmaril.Proofs.Numeric.EFT.Product.Rounding
public import Silmaril.Numeric.Ieee754.Precision.Binary.Thms

/-! The RNE operators on packed words satisfy the signed grid bounds. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product

open Silmaril.Numeric.EFT.Product Silmaril.Numeric.Ieee754
open Silmaril.Numeric.Ieee754.Std DoubleDouble

local notation "fmt" => Interchange.binary64.fmt
local notation "deliver" => Binary.deliver Interchange.binary64 RoundingMode.nearestTiesToEven

variable {a b : Binary64} {x y : ℚ}

theorem finite (ha : value? a = some x) :
    ∃ s m, a.datum = .fin s m ∧ 0 ≤ m ∧ Std.signed s m = x := by
  unfold value? at ha
  split at ha
  · rename_i s m hd
    exact ⟨s, m, hd, Grid.rep_nonneg (Precision.datum_finite hd).1, Option.some.inj ha⟩
  · contradiction

theorem abs_signed (s : Bool) {m : ℚ} (hm : 0 ≤ m) : |Std.signed s m| = m := by
  cases s <;> simp [Std.signed, abs_of_nonneg hm]

theorem signed_mul (s t : Bool) (m n : ℚ) :
    Std.signed (s ^^ t) (m * n) = Std.signed s m * Std.signed t n := by
  cases s <;> cases t <;> simp [Std.signed]

private theorem deliver_num (s : Bool) {m : ℚ} (hm : 0 ≤ m) (hb : m ≤ (fmt).maxFinite) :
    ∃ r, value? (deliver (.num s m)).value = some r ∧ Rounded (Std.signed s m) r := by
  have hd := Binary.deliver_spec (F := Interchange.binary64) .nearestTiesToEven (.num s m)
  rw [Deliver, abs_of_nonneg hm] at hd
  have hv := (Precision.finite_error hm hb hd).1
  have hr := (fmt).grid.roundMagQ_spec (fmt).one_le_prec .nearestTiesToEven s hm
  refine ⟨Std.signed s (Precision.nearest fmt s m), by rw [value?, hv], ?_⟩
  constructor
  · rw [abs_signed s hm, abs_signed s (Grid.rep_nonneg hr.rep)]
    exact ⟨s, hr⟩
  · rw [abs_signed s hm, abs_signed s (Grid.rep_nonneg hr.rep)]
    exact Precision.signed_error _ _ _

theorem deliver_signed (q : ℚ) (z : Bool) (hb : |q| ≤ (fmt).maxFinite) :
    ∃ r, value? (deliver (ofSigned q z)).value = some r ∧ Rounded q r := by
  unfold ofSigned
  split
  · subst q
    simpa [Std.signed] using deliver_num z (m := 0) le_rfl (by simpa using hb)
  · have h : Std.signed (decide (q < 0)) |q| = q := by
      by_cases hn : q < 0
      · simp [Std.signed, hn, abs_of_neg hn]
      · simp [Std.signed, hn, abs_of_nonneg (le_of_not_gt hn)]
    simpa only [h] using deliver_num (decide (q < 0)) (abs_nonneg _) hb

theorem mul_round (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x * y| ≤ (fmt).maxFinite) :
    ∃ r, value? (a * b) = some r ∧ Rounded (x * y) r := by
  obtain ⟨s, m, hs, hp, rfl⟩ := finite ha
  obtain ⟨t, n, ht, hq, rfl⟩ := finite hb
  change ∃ r, value? (deliver (exactMul a.datum b.datum)).value = some r ∧ _
  rw [hs, ht, ← signed_mul]
  rw [abs_mul, abs_signed s hp, abs_signed t hq] at hm
  exact deliver_num _ (mul_nonneg hp hq) hm

theorem sub_round (ha : value? a = some x) (hb : value? b = some y)
    (hm : |x - y| ≤ (fmt).maxFinite) :
    ∃ r, value? (a - b) = some r ∧ Rounded (x - y) r := by
  obtain ⟨s, m, hs, _, rfl⟩ := finite ha
  obtain ⟨t, n, ht, _, rfl⟩ := finite hb
  change ∃ r, value? (deliver (exactSub .nearestTiesToEven a.datum b.datum)).value = some r ∧ _
  rw [hs, ht]
  have hn : Std.signed (!t) n = -Std.signed t n := by cases t <;> simp [Std.signed]
  change ∃ r, value? (deliver (ofSigned (Std.signed s m + Std.signed (!t) n)
    (sumZeroSign .nearestTiesToEven s (!t)))).value = some r ∧ _
  rw [hn, ← sub_eq_add_neg]
  exact deliver_signed _ _ hm

theorem sub_exact {e : ℤ} (ha : value? a = some x) (hb : value? b = some y)
    (hl : -1074 ≤ e) (hu : e + 53 ≤ 1023)
    (hm : Multiple e (x - y)) (hv : |x - y| ≤ Q (e + 53)) :
    value? (a - b) = some (x - y) := by
  obtain ⟨_, h, hr⟩ := sub_round ha hb (range_of_le hv hu)
  rwa [hr.exact (rep hm hl hv)] at h

end Silmaril.Proofs.Numeric.EFT.Product
