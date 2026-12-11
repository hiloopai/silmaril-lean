module

public import Silmaril.Logic.Lem.Library.Numbers.Powers.Defs

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Powers.Proofs

variable {α : Type} [Monoid α]

variable (inv : α → α) (b : α) (n : Nat)

private theorem pos_eq : value inv b n = b ^ n := by simp [value]
private theorem neg_eq : value inv b (-(n : Int)) = inv b ^ n := by
  cases n with
  | zero => simp [value]
  | succ n => rw [value, ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast]

private theorem satisfies : Equation (fun x y => x * inv y) (value inv) := by
  intro b e
  rcases e with n | n
  · cases n with
    | zero => simp [value]
    | succ n =>
      simp only [Int.ofNat_eq_natCast]
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [show (↑(n+1) : Int) - 1 = (n:Int) by omega, pos_eq, pos_eq, pow_succ]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    rw [show Int.negSucc n + 1 = -(n:Int) by omega,
        show Int.negSucc n = -(↑(n+1) : Int) by omega, neg_eq, neg_eq, pow_succ]

private theorem unique {div : α → α → α} {f g : α → Int → α}
    (hf : Equation div f) (hg : Equation div g) : f = g := by
  funext b e
  induction e using Int.inductionOn' (b := 0) with
  | zero => rw [hf, hg]; simp
  | succ k hk ih =>
    rw [hf, hg]
    simp only [show k + 1 ≠ 0 by omega, show k + 1 > 0 by omega, ↓reduceIte, add_sub_cancel_right, ih]
  | pred k hk ih =>
    rw [hf, hg]
    simp only [show k - 1 ≠ 0 by omega, show ¬ k - 1 > 0 by omega, ↓reduceIte, sub_add_cancel, ih]

private theorem rat_mul_inv (p : Profile) (z : p.choice Rat) (x y : Rat) :
    Rational.divide p z x y = x * Rational.divide p z 1 y := by
  cases p <;> by_cases h : y = 0 <;> simp [Rational.divide, h, div_eq_mul_inv]

theorem rational_iff (p : Profile) (z : p.choice Rat) (f : Rat → Int → Rat) :
    Equation (Rational.divide p z) f ↔ f = rational p z := by
  have h : Equation (Rational.divide p z) (rational p z) := by
    intro b e
    rw [rat_mul_inv]
    exact satisfies _ b e
  exact ⟨fun hf => unique hf h, fun eq => eq.symm ▸ h⟩

theorem rational_agrees_iff (q r : Int → Int) (z x : Rat) (e : Int) :
    rational (.hol q r) z x e = rational .isabelle () x e ↔
      0 ≤ e ∨ x ≠ 0 ∨ z = 0 := by
  by_cases h : e < 0
  · have h' : e.natAbs ≠ 0 := by omega
    by_cases hb : x = 0
    · simp [rational, value, Rational.divide, h, hb, h', not_le.mpr h]
    · simp [rational, value, Rational.divide, h, hb]
  · simp [rational, value, h, le_of_not_gt h]

private theorem value_inv_eq {β : Type} [DivisionMonoid β] (x : β) (e : Int) :
    value Inv.inv x e = x ^ e := by
  rcases e with n | n
  · exact (pos_eq _ _ _).trans (zpow_natCast x n).symm
  · rw [zpow_negSucc, ← inv_pow]
    exact neg_eq _ _ (n + 1)

theorem isabelle_eq (b : Rat) (e : Int) : rational .isabelle () b e = b ^ e := by
  unfold rational
  rw [show Rational.divide .isabelle () 1 = Inv.inv by funext y; simp [Rational.divide]]
  exact value_inv_eq b e

theorem real_iff (f : ℝ → Int → ℝ) :
    Equation (· / ·) f ↔ f = (· ^ ·) := by
  rw [← show value Inv.inv = (fun (x : ℝ) (e : Int) => x ^ e) by funext x e; exact value_inv_eq x e]
  have h : Equation (fun x y : ℝ => x / y) (value Inv.inv) := by
    simpa only [div_eq_mul_inv] using satisfies (α := ℝ) Inv.inv
  exact ⟨fun hf => unique hf h, fun eq => eq.symm ▸ h⟩

end Silmaril.Logic.Lem.Library.Numbers.Powers.Proofs
