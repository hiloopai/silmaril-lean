module

public import Silmaril.Logic.LinArith.Optimization.Encoding.Defs
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas

public section

namespace Silmaril.Proofs.Logic.LinArith.Optimization

open Silmaril.Logic.LinArith
open Silmaril.Logic.LinArith.Optimization

theorem scaleCoefficient_cast (d : ℕ) (a : ℚ) (hd : a.den ∣ d) :
    (scaleCoefficient d a : ℚ) = (d : ℚ) * a := by
  have hne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have ha : (a.num : ℚ) = (a.den : ℚ) * a := by
    rw [mul_comm]
    exact (div_eq_iff hne).mp a.num_div_den
  have hc : (↑(d / a.den) : ℚ) * ↑a.den = ↑d := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd]
  simp only [scaleCoefficient, Int.cast_mul, Int.cast_natCast]
  rw [ha, ← mul_assoc, hc]

theorem eval_scaled (d : ℕ) (coeffs : List (ℕ × ℚ))
    (h : ∀ e ∈ coeffs, e.2.den ∣ d) (x : ℕ → ℚ) :
    (Ineq.mk (coeffs.map fun (j, a) => (j, scaleCoefficient d a)) 0).eval x =
      (d : ℚ) * evalRat coeffs x := by
  simp only [Ineq.eval, List.map_map, evalRat, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  obtain ⟨j, a⟩ := e
  simp [scaleCoefficient_cast d a (h _ he), mul_assoc]

theorem rowOfRat_sat (coeffs : List (ℕ × ℚ)) (bound : ℚ) (x : ℕ → ℚ) :
    (rowOfRat coeffs bound).Sat x ↔ evalRat coeffs x ≤ bound := by
  let d := bound.den * commonDenominator coeffs
  have hd : (0 : ℚ) < d := Nat.cast_pos.mpr
    (Nat.mul_pos bound.den_pos (commonDenominator_pos coeffs))
  have he := eval_scaled d coeffs (fun e he =>
    (List.dvd_prod (List.mem_map_of_mem (f := fun e => e.2.den) he)).mul_left bound.den) x
  change (Ineq.mk (coeffs.map fun (j, a) => (j, scaleCoefficient d a)) 0).eval x ≤
    (scaleCoefficient d bound : ℚ) ↔ _
  rw [he, scaleCoefficient_cast d bound (dvd_mul_right ..), mul_le_mul_iff_right₀ hd]

theorem objectiveOfRat_eval (coeffs : List (ℕ × ℚ)) (x : ℕ → ℚ) :
    (Objective.ofRat coeffs).eval x = evalRat coeffs x := by
  have he := eval_scaled (commonDenominator coeffs) coeffs (fun _ he =>
    List.dvd_prod (List.mem_map_of_mem (f := fun e => e.2.den) he)) x
  have hn : (commonDenominator coeffs : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (commonDenominator_pos coeffs).ne'
  rw [Objective.eval, Objective.ofRat, he, mul_comm, mul_div_cancel_right₀ _ hn]

theorem splitCoeffs_length (coeffs : List (ℕ × ℤ)) :
    (splitCoeffs coeffs).length = 2 * coeffs.length := by
  induction coeffs with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨j, a⟩
    change ([(3 * j, a), (3 * j + 1, -a)] ++ splitCoeffs es).length = 2 * (es.length + 1)
    simp only [List.length_append, List.length_cons, List.length_nil, ih]
    omega

theorem entryCount_standardRows (rows : List Ineq) :
    ((rows.mapIdx standardRow).map fun row => row.coeffs.length).sum =
      2 * (rows.map fun row => row.coeffs.length).sum + rows.length := by
  have h : ((rows.mapIdx standardRow).map fun row => row.coeffs.length) =
      rows.map (fun row => 2 * row.coeffs.length + 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [standardRow, splitCoeffs_length]
  rw [h]
  clear h
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

end Silmaril.Proofs.Logic.LinArith.Optimization
