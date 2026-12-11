module

public import Silmaril.Logic.Lem.Library.Numbers.Powers.Defs
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Powers

/-! # Unique solutions of the signed power equations and modular word power -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Powers

theorem rational_iff (p : Profile) (z : p.choice Rat) (f : Rat → Int → Rat) :
    Equation (Rational.divide p z) f ↔ f = rational p z :=
  Proofs.rational_iff p z f

theorem isabelle_eq (b : Rat) (e : Int) : rational .isabelle () b e = b ^ e :=
  Proofs.isabelle_eq b e

theorem rational_agrees_iff (q r : Int → Int) (z x : Rat) (e : Int) :
    rational (.hol q r) z x e = rational .isabelle () x e ↔
      0 ≤ e ∨ x ≠ 0 ∨ z = 0 :=
  Proofs.rational_agrees_iff q r z x e

theorem real_iff (f : ℝ → Int → ℝ) :
    Equation (· / ·) f ↔ f = (· ^ ·) :=
  Proofs.real_iff f

theorem word_eq {w : Nat} (b : BitVec w) (n : Nat) :
    b.pow n = BitVec.ofNat w (b.toNat ^ n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.pow_eq, BitVec.toNat_pow, BitVec.toNat_ofNat]

end Silmaril.Logic.Lem.Library.Numbers.Powers
