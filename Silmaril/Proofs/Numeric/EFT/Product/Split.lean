module

public import Silmaril.Proofs.Numeric.EFT.Product.Packed

/-! The two large rounds in Split land on a common coarse lattice.
Their difference fits, and the second round bounds the low part. -/

public section

namespace Silmaril.Proofs.Numeric.EFT.Product

open Silmaril.Numeric.EFT.Product Silmaril.Numeric.Ieee754 DoubleDouble

variable {e : ℤ} {x c : ℚ}

private theorem discrete (hm : Multiple e x) (n : ℤ) :
    |x| ≤ n * Q e ∨ (n + 1 : ℤ) * Q e ≤ |x| := by
  obtain ⟨k, hk⟩ := multiple_abs.mpr hm
  rw [hk]
  rcases le_or_gt k n with h | h
  · left
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Qpos e).le
  · right
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n + 1 ≤ k by omega)) (Qpos e).le

private theorem big_bounds (hx : Significand e x) (he : -1074 ≤ e)
    (hr : Rounded (134217729 * x) c) (hc : |c - 134217729 * x| ≤ Q (e + 27)) :
    Q (e + 79) ≤ |c - x| ∧ |c - x| ≤ Q (e + 80) := by
  obtain ⟨hm, hl, hu⟩ := hx
  have ht : abs (|c - x| - 134217728 * |x|) ≤ Q (e + 27) := by
    have h := abs_abs_sub_abs_le_abs_sub (c - x) (134217728 * x)
    rw [show c - x - 134217728 * x = c - 134217729 * x by ring, abs_mul] at h
    norm_num at h
    exact h.trans hc
  rw [abs_le, Qadd] at ht
  rw [Qadd, Qadd]
  constructor
  · rcases discrete hm (2 ^ 52) with h | h
    · -- At the first point of the binade the splitter product is exact.
      have heq : |x| = Q (e + 52) := by
        rw [Qadd]
        norm_num [Q] at hl h ⊢
        linarith
      have ha : |134217729 * x| = 134217729 * Q (e + 52) := by
        rw [abs_mul, heq]; norm_num
      have hmult : Multiple (e + 52) (134217729 * x) :=
        multiple_abs.mp ⟨134217729, ha⟩
      have hb : |134217729 * x| ≤ Q (e + 52 + 53) := by
        rw [ha, Qadd (e + 52) 53, mul_comm (Q (e + 52))]
        exact mul_le_mul_of_nonneg_right (by norm_num [Q]) (Qpos _).le
      rw [hr.exact (rep hmult (by omega) hb),
        show 134217729 * x - x = 134217728 * x by ring, abs_mul, heq, Qadd]
      norm_num [Q]
      ring_nf
      exact le_rfl
    · norm_num [Q] at ht h ⊢
      linarith only [ht.1, h]
  · norm_num [Q] at ht hu ⊢
    linarith only [ht.2, hu]

theorem split_exact {a : Binary64} (ha : value? a = some x)
    (hx : Significand e x) (he : -1074 ≤ e) (he' : e ≤ 942) :
    ∃ h l, value? (split a).hi = some h ∧ value? (split a).lo = some l ∧
      h + l = x ∧ Multiple (e + 27) h ∧ |h| ≤ Q (e + 53) ∧
      Multiple e l ∧ |l| ≤ Q (e + 26) := by
  have hc₀ : Q (e + 79) ≤ |134217729 * x| ∧ |134217729 * x| ≤ Q (e + 81) := by
    obtain ⟨_, hl, hu⟩ := hx
    rw [abs_mul, Qadd, Qadd]
    norm_num [Q] at hl hu ⊢
    constructor <;> linarith [Qpos e]
  have hs : value? splitter = some 134217729 := by decide +kernel
  obtain ⟨c, hc, rc⟩ := mul_round hs ha (range_of_le hc₀.2 (by omega))
  have mc : Multiple (e + 27) c :=
    rc.align (by omega) (by simpa only [add_assoc, Int.reduceAdd] using hc₀.1)
  have ec : |c - 134217729 * x| ≤ Q (e + 27) := by
    have h := rc.bound (e := e + 28) (by omega)
      (by simpa only [add_assoc, Int.reduceAdd] using hc₀.2)
    rwa [show e + 28 - 1 = e + 27 by omega] at h
  obtain ⟨bl, bu⟩ := big_bounds hx he rc ec
  obtain ⟨b, hb, rb⟩ := sub_round hc ha (range_of_le bu (by omega))
  have mb : Multiple (e + 27) b :=
    rb.align (by omega) (by simpa only [add_assoc, Int.reduceAdd] using bl)
  have el : |x - (c - b)| ≤ Q (e + 26) := by
    have h := rb.bound (e := e + 27) (by omega)
      (by simpa only [add_assoc, Int.reduceAdd] using bu)
    rwa [show e + 27 - 1 = e + 26 by omega, show b - (c - x) = x - (c - b) by ring] at h
  have mh := multiple_sub mc mb
  have eh : |c - b| ≤ Q (e + 53) := by
    rcases discrete mh (2 ^ 26) with h | h
    · rw [Qadd] at h ⊢
      norm_num [Q] at h ⊢
      linarith only [h]
    · have ht := abs_sub_abs_le_abs_sub (c - b) x
      rw [abs_sub_comm (c - b) x] at ht
      have hu := hx.2.2
      rw [Qadd] at h el
      norm_num [Q] at h el hu
      linarith only [ht, hu, el, h, Qpos e]
  have mh' : Multiple e (c - b) := finer mh (by omega)
  have hh := sub_exact hc hb he (by omega) mh' eh
  have ml := multiple_sub hx.1 mh'
  have hl := sub_exact ha hh he (by omega) ml (el.trans (Qmono (by omega)))
  exact ⟨_, _, hh, hl, by ring, mh, eh, ml, el⟩

end Silmaril.Proofs.Numeric.EFT.Product
