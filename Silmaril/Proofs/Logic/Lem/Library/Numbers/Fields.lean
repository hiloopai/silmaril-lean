module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Defs

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Proofs

theorem sqrt_nonneg_domain (p : Profile) (z : p.choice ℝ) {x : ℝ} (h : 0 ≤ x) :
    Fields.sqrt p z x = Real.sqrt x := by
  cases p <;> simp only [Fields.sqrt, ite_eq_right (not_lt.mpr h)]

theorem sqrt_iff (p : Profile) (z : p.choice ℝ) {x : ℝ} (hx : 0 ≤ x) (y : ℝ) :
    Fields.sqrt p z x = y ↔ 0 ≤ y ∧ y ^ 2 = x := by
  rw [sqrt_nonneg_domain _ _ hx]
  refine ⟨fun h => h ▸ ⟨Real.sqrt_nonneg x, Real.sq_sqrt hx⟩, fun ⟨h, hy⟩ => ?_⟩
  exact (Real.sqrt_eq_iff_eq_sq hx h).mpr hy.symm

theorem hol_sqrt_choice (q r : Int → Int) (x : ℝ) :
    Fields.sqrt (.hol q r) (Classical.epsilon (fun _ : ℝ => False)) x =
      Classical.epsilon (fun u : ℝ => (0 < x → 0 < u) ∧ u ^ 2 = x) := by
  by_cases hx : x < 0
  · have same : (fun u : ℝ => (0 < x → 0 < u) ∧ u ^ 2 = x) = fun _ => False := by
      funext u
      exact propext ⟨fun h => (not_le.mpr hx) (h.2 ▸ sq_nonneg u), False.elim⟩
    simp [Fields.sqrt, hx, same]
  · have hn := le_of_not_gt hx
    have witness : ∃ u : ℝ, (0 < x → 0 < u) ∧ u ^ 2 = x :=
      ⟨Real.sqrt x, fun h => Real.sqrt_pos.mpr h, Real.sq_sqrt hn⟩
    obtain ⟨pos, eq⟩ := Classical.epsilon_spec witness
    refine (sqrt_iff _ _ hn _).mpr ⟨?_, eq⟩
    rcases hn.eq_or_lt with h | h
    · exact le_of_eq (sq_eq_zero_iff.mp (eq.trans h.symm)).symm
    · exact le_of_lt (pos h)

theorem isabelle_sqrt_neg (x : ℝ) :
    Fields.sqrt .isabelle () (-x) = -Fields.sqrt .isabelle () x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Fields.sqrt, h, not_lt.mpr h.le]
  · simp [Fields.sqrt]
  · simp [Fields.sqrt, h, not_lt.mpr h.le]

theorem integerSqrt_iff (p : Profile) (z : p.choice ℝ) {i k : Int} (hi : 0 ≤ i) (hk : 0 ≤ k) :
    ⌊Fields.sqrt p z (i : ℝ)⌋ = k ↔ k ^ 2 ≤ i ∧ i < (k + 1) ^ 2 := by
  have h : 0 ≤ (i : ℝ) := Int.cast_nonneg hi
  have l : 0 ≤ (k : ℝ) := Int.cast_nonneg hk
  rw [sqrt_nonneg_domain _ _ h, Int.floor_eq_iff, Real.le_sqrt l h,
      Real.sqrt_lt h (add_nonneg l zero_le_one)]
  norm_cast

end Silmaril.Logic.Lem.Library.Numbers.Proofs
