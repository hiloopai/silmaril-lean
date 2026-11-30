module

public import Silmaril.Computability.UniformHaltingClock.PolynomialTally.Defs
import Mathlib.Algebra.Polynomial.Degree.Support

public section

namespace Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally

open Silmaril.Computability

/-- The coefficient sum plus one and the natural degree give one majorant,
including for the zero polynomial and for input size zero. -/
theorem majorant (p : Polynomial Nat) : ∃ clock : PolynomialClock, ∀ n, p.eval n ≤ clock.budget n := by
  classical
  let coefficient := ∑ i ∈ p.support, p.coeff i
  refine ⟨⟨coefficient + 1, Nat.succ_pos _, p.natDegree⟩, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum, Polynomial.sum]
  calc
    _ ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) (p.le_natDegree_of_mem_supp i hi)))
    _ = coefficient * (n + 1) ^ p.natDegree := by rw [Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

end Silmaril.Proofs.Computability.UniformHaltingClock.PolynomialTally
