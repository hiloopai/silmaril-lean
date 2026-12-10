module

public import Silmaril.Logic.Lem.Library.Numbers.Fields.Defs

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Proofs

open Rational in
theorem holCons_nonzero (z : Rat) (n d : Int) (hd : d ≠ 0) :
    holCons z n d = (n : Rat) / (d : Rat) := by
  rw [holCons, ite_eq_right hd, mul_right_comm, Int.sign_mul_natAbs, Rat.divInt_eq_div]
  rcases lt_or_gt_of_ne hd with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, Int.ofNat_natAbs_of_nonpos h.le, mul_neg_one,
      Int.cast_neg, Int.cast_neg, neg_div_neg_eq]
  · rw [Int.sign_eq_one_of_pos h, Int.ofNat_natAbs_of_nonneg h.le, mul_one]

open Rational in
theorem hol_fraction_iff (q r : Int → Int) (z : Rat) (n d : Int) :
    divide (.hol q r) z (Rat.ofInt n) (Rat.ofInt d) = holCons z n d ↔ d ≠ 0 ∨ z = 0 ∨ n = 1 := by
  change divide (.hol q r) z (n : Rat) (d : Rat) = _ ↔ _
  by_cases hd : d = 0
  · subst d
    simp only [Int.cast_zero, divide, holCons, ite_true, ne_eq, not_true_eq_false, false_or]
    by_cases hz : z = 0
    · simp [hz]
    · simp [hz, mul_eq_right₀ hz]
  · simp [holCons_nonzero z n d hd, divide, hd]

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

open Fields (sqrt integerRoot negativeValue)

private theorem upperRoot (n : Nat) : ⌈Real.sqrt (↑(n + 1) : ℝ)⌉ = (n.sqrt + 1 : Nat) := by
  rw [Int.ceil_eq_iff]
  push_cast
  rw [add_sub_cancel_right, Real.lt_sqrt (Nat.cast_nonneg _), Real.sqrt_le_left (by positivity)]
  norm_cast
  exact ⟨Nat.lt_succ_of_le (Nat.sqrt_le' n), Nat.succ_le_of_lt (Nat.lt_succ_sqrt' n)⟩

theorem floor_sqrt (p : Profile) (empty : p.choice ℝ) (i : Int) :
    ⌊sqrt p empty (i : ℝ)⌋ = integerRoot p (negativeValue p empty) i := by
  cases i with
  | ofNat n =>
    apply (integerSqrt_iff p empty (i := ↑n) (k := ↑n.sqrt) (by omega) (by omega)).mpr
    norm_cast
    exact ⟨Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
  | negSucc n =>
    have hn : -(↑(n + 1) : ℝ) < 0 := neg_lt_zero.mpr (by positivity)
    cases p with
    | hol q r => simp only [sqrt, Int.cast_negSucc, ite_eq_left hn]; rfl
    | isabelle =>
      simp only [sqrt, Int.cast_negSucc, ite_eq_left hn, neg_neg, Int.floor_neg, upperRoot]
      rfl

theorem integerRoot_agrees_iff (q r : Int → Int) (k i : Int) :
    integerRoot (.hol q r) k i = integerRoot .isabelle () i ↔
      0 ≤ i ∨ (k < 0 ∧ (k + 1) ^ 2 < -i ∧ -i ≤ k ^ 2) := by
  cases i with
  | ofNat n => exact iff_of_true rfl (.inl (Int.natCast_nonneg _))
  | negSucc n =>
    change k = Int.negSucc n.sqrt ↔ _
    cases k with
    | ofNat u => simp
    | negSucc u =>
      rw [Int.negSucc.injEq, Nat.eq_sqrt', Int.negSucc_eq, Int.negSucc_eq, neg_neg,
        show -((u : Int) + 1) + 1 = -↑u by omega, neg_sq, neg_sq]
      rw [← Int.natCast_pow, ← Nat.cast_add_one u, ← Int.natCast_pow]
      omega

end Silmaril.Logic.Lem.Library.Numbers.Proofs
