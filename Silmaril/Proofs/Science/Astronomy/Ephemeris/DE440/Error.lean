module

public import Silmaril.Science.Astronomy.Ephemeris.DE440.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.Tactic.Ring

public section

namespace Silmaril.Proofs.Science.Astronomy.Ephemeris.DE440

open Silmaril.Science.Astronomy.Ephemeris.DE440.Chebyshev
open Polynomial.Chebyshev

private theorem basis_add_two (x : ℚ) (n : Nat) :
    basis x (n + 2) = 2 * x * basis x (n + 1) - basis x n := rfl

private theorem basis_cast (x : ℚ) (n : Nat) :
    (basis x n : ℝ) = (T ℝ (n : ℤ)).eval (x : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [basis, basisPair]
  | one => simp [basis, basisPair]
  | more n ih₀ ih₁ =>
    simp only [basis_add_two, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X] at *
    rw [ih₀, ih₁]

private theorem abs_basis_le_one (x : ℚ) (n : Nat) (hx : |x| ≤ 1) :
    |basis x n| ≤ 1 := by
  have hxReal : |(x : ℝ)| ≤ 1 := by exact_mod_cast hx
  have h := abs_eval_T_real_le_one (n : ℤ) hxReal
  rw [← basis_cast] at h
  exact_mod_cast h

private theorem evaluateFrom_add_error_le (x : ℚ) (hx : |x| ≤ 1) (degree : Nat)
    (coefficients perturbations : List ℚ) (sameLength : coefficients.length = perturbations.length) :
    |evaluateFrom x degree (List.zipWith (· + ·) coefficients perturbations) -
        evaluateFrom x degree coefficients| ≤ (perturbations.map abs).sum := by
  induction coefficients generalizing perturbations degree with
  | nil => cases perturbations <;> simp_all [evaluateFrom]
  | cons coefficient coefficients ih =>
    cases perturbations with
    | nil => simp at sameLength
    | cons delta deltas =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at sameLength
      simp only [List.zipWith_cons_cons, evaluateFrom, List.map_cons, List.sum_cons]
      have splitError :
          (coefficient + delta) * basis x degree +
              evaluateFrom x (degree + 1) (List.zipWith (· + ·) coefficients deltas) -
              (coefficient * basis x degree + evaluateFrom x (degree + 1) coefficients) =
            delta * basis x degree +
              (evaluateFrom x (degree + 1) (List.zipWith (· + ·) coefficients deltas) -
                evaluateFrom x (degree + 1) coefficients) := by ring
      have hTerm : |delta * basis x degree| ≤ |delta| := by
        rw [abs_mul]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (abs_basis_le_one x degree hx) (abs_nonneg delta)
      rw [splitError]
      exact (abs_add_le _ _).trans (add_le_add hTerm (ih (degree + 1) deltas sameLength))

theorem evaluate_add_error_le (x : ℚ) (hx : |x| ≤ 1)
    (coefficients perturbations : List ℚ) (sameLength : coefficients.length = perturbations.length) :
    |evaluate (List.zipWith (· + ·) coefficients perturbations) x - evaluate coefficients x| ≤
      (perturbations.map abs).sum :=
  evaluateFrom_add_error_le x hx 0 coefficients perturbations sameLength

end Silmaril.Proofs.Science.Astronomy.Ephemeris.DE440
