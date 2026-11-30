module

public import Silmaril.Logic.LinArith.Optimization.Defs
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Rat.Cast.Order

public section

namespace Silmaril.Proofs.Logic.LinArith.Optimization

open Silmaril.Logic.LinArith
open Silmaril.Logic.LinArith.Optimization

namespace Minimization

variable {X Y : Type} {P : Optimization.Minimization X} {Q : Optimization.Minimization Y}

theorem feasible_iff (t : P.Translation Q) : P.Feasible ↔ Q.Feasible :=
  ⟨fun ⟨x, hx⟩ => ⟨t.lift x, t.lift_satisfies x hx⟩,
    fun ⟨y, hy⟩ => ⟨t.project y, t.project_satisfies y hy⟩⟩

theorem project_approx_iff (t : P.Translation Q) {ε : ℚ} {y : Y}
    (hy : Q.satisfies y) : P.IsApproxMin ε (t.project y) ↔ Q.IsApproxMin ε y := by
  constructor
  · rintro ⟨he, _, bound⟩
    refine ⟨he, hy, fun z hz => ?_⟩
    simpa only [t.project_value] using bound (t.project z) (t.project_satisfies z hz)
  · rintro ⟨he, _, bound⟩
    refine ⟨he, t.project_satisfies y hy, fun x hx => ?_⟩
    simpa only [t.project_value, t.lift_value] using bound (t.lift x) (t.lift_satisfies x hx)

theorem lift_approx_iff (t : P.Translation Q) {ε : ℚ} {x : X}
    (hx : P.satisfies x) : Q.IsApproxMin ε (t.lift x) ↔ P.IsApproxMin ε x := by
  constructor
  · rintro ⟨he, _, bound⟩
    refine ⟨he, hx, fun z hz => ?_⟩
    simpa only [t.lift_value] using bound (t.lift z) (t.lift_satisfies z hz)
  · rintro ⟨he, _, bound⟩
    refine ⟨he, t.lift_satisfies x hx, fun y hy => ?_⟩
    simpa only [t.lift_value, t.project_value] using bound (t.project y) (t.project_satisfies y hy)

end Minimization

variable {K : Type*} [Ring K]

theorem eval_split (row : Ineq) (y : ℕ → K) :
    (Ineq.mk (splitCoeffs row.coeffs) row.bound).eval y = row.eval (project y) := by
  obtain ⟨coeffs, bound⟩ := row
  induction coeffs with
  | nil => rfl
  | cons e coeffs ih =>
    obtain ⟨j, a⟩ := e
    simp only [Ineq.eval, splitCoeffs, List.flatMap_cons, List.cons_append, List.nil_append,
      List.map_cons, List.sum_cons, Int.cast_neg, project, mul_sub, neg_mul] at ih ⊢
    rw [← ih, sub_eq_add_neg, add_assoc]

theorem eval_standardRow (i : ℕ) (row : Ineq) (y : ℕ → K) :
    (standardRow i row).eval y = y (3 * i + 2) + row.eval (project y) := by
  simpa [standardRow, Ineq.eval] using
    congrArg (y (3 * i + 2) + ·) (eval_split row y)

variable [LinearOrder K] [AddLeftMono K]

theorem project_lift (P : Problem) (x : ℕ → K) : project (P.lift x) = x := by
  funext j
  have h₀ : (3 * j) % 3 = 0 := by omega
  have h₁ : (3 * j + 1) % 3 = 1 := by omega
  have hd₀ : (3 * j) / 3 = j := by omega
  have hd₁ : (3 * j + 1) / 3 = j := by omega
  simpa only [project, Problem.lift, h₀, h₁, hd₀, hd₁] using
    max_zero_sub_max_neg_zero_eq_self (x j)

theorem lift_satisfies (P : Problem) (x : ℕ → K) (hx : P.Satisfies x) :
    P.toStandard.Satisfies (P.lift x) := by
  constructor
  · intro k
    unfold Problem.lift
    split
    · exact le_max_right ..
    · exact le_max_right ..
    · split
      · next row hrow =>
        exact sub_nonneg.mpr (hx row (List.mem_iff_getElem?.mpr ⟨_, hrow⟩))
      · exact le_rfl
  · intro row hr
    change row ∈ P.rows.mapIdx standardRow at hr
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp hr
    have hm : (3 * i + 2) % 3 = 2 := by omega
    have hd : (3 * i + 2) / 3 = i := by omega
    rw [eval_standardRow, project_lift]
    simp [Problem.lift, hm, hd, List.getElem?_eq_getElem hi, standardRow]

theorem project_satisfies (P : Problem) (y : ℕ → K) (hy : P.toStandard.Satisfies y) :
    P.Satisfies (project y) := by
  intro row hr
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have he := hy.2 (standardRow i P.rows[i]) (by
    unfold Problem.toStandard
    exact List.mem_mapIdx.mpr ⟨i, hi, rfl⟩)
  rw [eval_standardRow] at he
  change _ = (P.rows[i].bound : K) at he
  change _ ≤ (P.rows[i].bound : K)
  rw [← he]
  exact le_add_of_nonneg_left (hy.1 (3 * i + 2))

theorem project_value (P : Problem) (y : ℕ → ℚ) :
    P.objective.eval (project y) = P.toStandard.objective.eval y :=
  congrArg (· / (P.objective.denominator : ℚ))
    (eval_split (Ineq.mk P.objective.coeffs 0) y).symm

theorem project_toRat (y : Integer.Assignment) :
    Integer.Assignment.toRat (project y) = project y.toRat := by
  funext j
  exact Int.cast_sub ..

end Silmaril.Proofs.Logic.LinArith.Optimization
