module

public import Silmaril.Logic.LinArith.Optimization.Thms
public import Silmaril.Logic.LinArith.Integer.Examples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Silmaril.Logic.LinArith.Optimization.Examples

/-- Minimize `3x/2` subject to `x ≥ 0`, `y ≤ 0`, and
`(-1/3)x + (-1/3)x ≤ -1/3`. The last row mentions `x` twice. -/
def fractional : Problem :=
  ⟨[nonnegativeRow 0, nonpositiveRow 1, rowOfRat [(0, -1/3), (0, -1/3)] (-1/3)],
    Objective.ofRat [(0, 3/2)]⟩

/-- Set the second source coordinate to a strictly negative value. -/
def point {K : Type} [Ring K] (a : K) : ℕ → K
  | 0 => a
  | 1 => -2
  | _ => 0

private theorem rat_satisfies (a : ℚ) (h : 1/2 ≤ a) :
    fractional.lp.satisfies (point a) := by
  intro row hr
  change row ∈ fractional.rows at hr
  simp only [fractional, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · rw [nonnegativeRow_sat]
    change 0 ≤ a
    linarith
  · apply (nonpositiveRow_sat 1 (point a)).mpr
    change (-2 : ℚ) ≤ 0
    norm_num
  · rw [rowOfRat_sat]
    norm_num [evalRat, point]
    linarith

private theorem rat_lower (x : ℕ → ℚ) (hx : fractional.lp.satisfies x) : 1/2 ≤ x 0 := by
  have h := (rowOfRat_sat [(0, -1/3), (0, -1/3)] (-1/3) x).mp
    (hx _ (by simp [fractional]))
  norm_num [evalRat] at h
  linarith

private theorem rat_cost (x : ℕ → ℚ) : fractional.lp.value x = (3/2) * x 0 := by
  change (Objective.ofRat [(0, (3/2 : ℚ))]).eval x = _
  simp [Objective.ofRat_eval, evalRat]

private theorem int_lower (x : Integer.Assignment) (hx : fractional.ilp.satisfies x) :
    (1 : ℚ) ≤ (x 0 : ℚ) := by
  have h := rat_lower x.toRat (fun row hr => (Integer.holds_iff_rat row x).mp (hx row hr))
  have hpos : (0 : ℚ) < (x 0 : ℚ) := by
    change (1/2 : ℚ) ≤ (x 0 : ℚ) at h
    linarith
  have hpos' : (0 : ℤ) < x 0 := Int.cast_pos.mp hpos
  exact_mod_cast (show (1 : ℤ) ≤ x 0 by omega)

private theorem int_cost (x : Integer.Assignment) : fractional.ilp.value x = (3/2) * (x 0 : ℚ) :=
  rat_cost x.toRat

theorem lp_min : fractional.lp.IsMin (point (1/2 : ℚ)) := by
  refine ⟨rat_satisfies _ le_rfl, fun y hy => ?_⟩
  have h := rat_lower y hy
  rw [rat_cost, rat_cost]
  norm_num [point]
  linarith

theorem lp_approx : fractional.lp.IsApproxMin (3/8) (point (3/4 : ℚ)) := by
  refine ⟨by decide +kernel, rat_satisfies _ (by decide +kernel), fun y hy => ?_⟩
  have h := rat_lower y hy
  rw [rat_cost, rat_cost]
  norm_num [point]
  linarith

theorem lp_approx_too_small : ¬ fractional.lp.IsApproxMin (1/4) (point (3/4 : ℚ)) := by
  intro h
  have hb := h.2.2 (point (1/2 : ℚ)) lp_min.1
  exact (by decide +kernel : ¬ fractional.lp.value (point (3/4 : ℚ)) ≤
    fractional.lp.value (point (1/2 : ℚ)) + 1/4) hb

theorem ilp_min : fractional.ilp.IsMin (point (1 : ℤ)) := by
  refine ⟨(Integer.checkAssignment_iff _ _).mp (by decide +kernel), fun y hy => ?_⟩
  have h := int_lower y hy
  rw [int_cost, int_cost]
  norm_num [point]
  linarith

theorem ilp_approx : fractional.ilp.IsApproxMin (3/2) (point (2 : ℤ)) := by
  refine ⟨by decide +kernel, (Integer.checkAssignment_iff _ _).mp (by decide +kernel), fun y hy => ?_⟩
  have h := int_lower y hy
  rw [int_cost, int_cost]
  norm_num [point]
  linarith

theorem ilp_approx_too_small : ¬ fractional.ilp.IsApproxMin 1 (point (2 : ℤ)) := by
  intro h
  have hb := h.2.2 (point (1 : ℤ)) ilp_min.1
  exact (by decide +kernel : ¬ fractional.ilp.value (point (2 : ℤ)) ≤
    fractional.ilp.value (point (1 : ℤ)) + 1) hb

theorem standard_lp_min :
    fractional.toStandard.lp.IsMin (fractional.lift (point (1/2 : ℚ))) :=
  (fractional.lpTranslation.lift_min_iff lp_min.1).mpr lp_min

theorem standard_lp_approx :
    fractional.toStandard.lp.IsApproxMin (3/8) (fractional.lift (point (3/4 : ℚ))) :=
  (fractional.lpTranslation.lift_approx_iff lp_approx.2.1).mpr lp_approx

theorem standard_ilp_min :
    fractional.toStandard.ilp.IsMin (fractional.lift (point (1 : ℤ))) :=
  (fractional.ilpTranslation.lift_min_iff ilp_min.1).mpr ilp_min

/-- An independently supplied standard-form integer witness with a noncanonical split of
`x = 2`. Its three slacks are `2`, `2`, and `27`. -/
def standardInt : Integer.Assignment
  | 0 => 3
  | 1 => 1
  | 2 => 2
  | 4 => 2
  | 5 => 2
  | 8 => 27
  | _ => 0

private theorem standardInt_satisfies : fractional.toStandard.ilp.satisfies standardInt := by
  constructor
  · intro j
    unfold standardInt
    split <;> decide +kernel
  · intro row hr
    change row ∈ fractional.toStandard.rows at hr
    change row ∈ [standardRow 0 (nonnegativeRow 0), standardRow 1 (nonpositiveRow 1),
      standardRow 2 (rowOfRat [(0, -1/3), (0, -1/3)] (-1/3))] at hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> decide +kernel

private theorem standardInt_project : project standardInt = point (2 : ℤ) := by
  funext j
  match j with
  | 0 | 1 | 2 => decide +kernel
  | _ + 3 => rfl

theorem standard_ilp_approx : fractional.toStandard.ilp.IsApproxMin (3/2) standardInt := by
  apply (fractional.ilpTranslation.project_approx_iff standardInt_satisfies).mp
  change fractional.ilp.IsApproxMin (3/2) (project standardInt)
  rw [standardInt_project]
  exact ilp_approx

theorem exact_costs :
    fractional.toStandard.lp.value (fractional.lift (point (1/2 : ℚ))) = 3/4 ∧
    fractional.toStandard.ilp.value (fractional.lift (point (1 : ℤ))) = 3/2 := by decide +kernel

theorem sparse_sizes :
    Size.columnCount fractional.rows fractional.objective = 2 ∧
    Size.columnCount fractional.toStandard.rows fractional.toStandard.objective = 9 ∧
    Size.entryCount fractional.rows fractional.objective = 5 ∧
    Size.entryCount fractional.toStandard.rows fractional.toStandard.objective = 13 := by decide +kernel

theorem sparse_bit_budgets :
    Size.ratRowBits [(0, -1/3), (0, -1/3)] (-1/3) = 32 ∧
    Size.problemBits fractional.rows fractional.objective = 72 ∧
    Size.problemBits fractional.toStandard.rows fractional.toStandard.objective = 158 := by decide +kernel

/-- The integer split example `2x = 1` with a constant zero objective. -/
def halfIntegral : Problem := ⟨Integer.Examples.halfIntegral, ⟨[], 1, Nat.zero_lt_one⟩⟩

theorem halfIntegral_standard_lp_feasible : halfIntegral.toStandard.lp.Feasible :=
  halfIntegral.lpTranslation.feasible_iff.mp
    (halfIntegral.lp_feasible_iff.mpr Integer.Examples.halfIntegral_relaxation_feasible)

theorem halfIntegral_standard_ilp_infeasible : ¬ halfIntegral.toStandard.ilp.Feasible :=
  fun h => Integer.Examples.halfIntegral_infeasible
    (halfIntegral.ilp_feasible_iff.mp (halfIntegral.ilpTranslation.feasible_iff.mpr h))

end Silmaril.Logic.LinArith.Optimization.Examples
