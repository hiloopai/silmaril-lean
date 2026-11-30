module

public import Silmaril.Logic.LinArith.Optimization.Encoding.Defs
public import Silmaril.Logic.LinArith.Integer.Thms
import Silmaril.Proofs.Logic.LinArith.Optimization.Encoding
import Silmaril.Proofs.Logic.LinArith.Optimization.StandardForm

@[expose] public section

namespace Silmaril.Logic.LinArith.Optimization

namespace Minimization

variable {X Y : Type} {P : Minimization X} {Q : Minimization Y}

theorem Translation.feasible_iff (t : P.Translation Q) : P.Feasible ↔ Q.Feasible :=
  Proofs.Logic.LinArith.Optimization.Minimization.feasible_iff t

theorem isMin_iff_isApproxMin_zero {x : X} : P.IsMin x ↔ P.IsApproxMin 0 x := by
  simp [IsMin, IsApproxMin]

theorem Translation.lift_approx_iff (t : P.Translation Q) {ε : ℚ} {x : X}
    (hx : P.satisfies x) : Q.IsApproxMin ε (t.lift x) ↔ P.IsApproxMin ε x :=
  Proofs.Logic.LinArith.Optimization.Minimization.lift_approx_iff t hx

theorem Translation.project_approx_iff (t : P.Translation Q) {ε : ℚ} {y : Y}
    (hy : Q.satisfies y) : P.IsApproxMin ε (t.project y) ↔ Q.IsApproxMin ε y :=
  Proofs.Logic.LinArith.Optimization.Minimization.project_approx_iff t hy

theorem Translation.lift_min_iff (t : P.Translation Q) {x : X}
    (hx : P.satisfies x) : Q.IsMin (t.lift x) ↔ P.IsMin x := by
  simpa only [← isMin_iff_isApproxMin_zero] using t.lift_approx_iff (ε := 0) hx

theorem Translation.project_min_iff (t : P.Translation Q) {y : Y}
    (hy : Q.satisfies y) : P.IsMin (t.project y) ↔ Q.IsMin y := by
  simpa only [← isMin_iff_isApproxMin_zero] using t.project_approx_iff (ε := 0) hy

end Minimization

theorem nonnegativeRow_sat {K : Type*} [Ring K] [LinearOrder K] [AddLeftMono K]
    (j : ℕ) (x : ℕ → K) : (nonnegativeRow j).Sat x ↔ 0 ≤ x j := by
  simp [nonnegativeRow, Ineq.Sat, Ineq.eval]

theorem nonpositiveRow_sat {K : Type*} [Ring K] [LinearOrder K]
    (j : ℕ) (x : ℕ → K) : (nonpositiveRow j).Sat x ↔ x j ≤ 0 := by
  simp [nonpositiveRow, Ineq.Sat, Ineq.eval]

/-- LP feasibility uses the same rows as the Farkas checker. -/
theorem Problem.lp_feasible_iff (P : Problem) : P.lp.Feasible ↔ LinArith.Feasible ℚ P.rows :=
  Iff.rfl

/-- ILP feasibility uses the same rows and assignments as the assignment and split checkers. -/
theorem Problem.ilp_feasible_iff (P : Problem) : P.ilp.Feasible ↔ Integer.Feasible P.rows :=
  Iff.rfl

theorem Problem.project_lift {K : Type*} [Ring K] [LinearOrder K] [AddLeftMono K]
    (P : Problem) (x : ℕ → K) : project (P.lift x) = x :=
  Proofs.Logic.LinArith.Optimization.project_lift P x

theorem Problem.lift_satisfies_iff {K : Type*} [Ring K] [LinearOrder K] [AddLeftMono K]
    (P : Problem) (x : ℕ → K) : P.toStandard.Satisfies (P.lift x) ↔ P.Satisfies x :=
  ⟨fun h => P.project_lift x ▸ Proofs.Logic.LinArith.Optimization.project_satisfies P _ h,
    Proofs.Logic.LinArith.Optimization.lift_satisfies P x⟩

private theorem Problem.lp_project_value (P : Problem) (y : ℕ → ℚ) :
    P.lp.value (project y) = P.toStandard.lp.value y :=
  Proofs.Logic.LinArith.Optimization.project_value P y

/-- Rational standard form with the same feasible costs. -/
def Problem.lpTranslation (P : Problem) : P.lp.Translation P.toStandard.lp where
  lift := P.lift
  project := project
  lift_satisfies := by exact Proofs.Logic.LinArith.Optimization.lift_satisfies P
  project_satisfies := by exact Proofs.Logic.LinArith.Optimization.project_satisfies P
  project_value := by exact Problem.lp_project_value P
  lift_value x := by
    exact (Problem.lp_project_value P (P.lift x)).symm.trans
      (congrArg P.lp.value (P.project_lift x))

private theorem Problem.ilp_project_value (P : Problem) (y : Integer.Assignment) :
    P.ilp.value (project y) = P.toStandard.ilp.value y := by
  change P.objective.eval (Integer.Assignment.toRat (project y)) = _
  rw [Proofs.Logic.LinArith.Optimization.project_toRat]
  exact Problem.lp_project_value P y.toRat

/-- Integer standard form with the same feasible costs and integer slacks. -/
def Problem.ilpTranslation (P : Problem) : P.ilp.Translation P.toStandard.ilp where
  lift := P.lift
  project := project
  lift_satisfies := by exact Proofs.Logic.LinArith.Optimization.lift_satisfies P
  project_satisfies := by exact Proofs.Logic.LinArith.Optimization.project_satisfies P
  project_value := by exact Problem.ilp_project_value P
  lift_value x := by
    exact (Problem.ilp_project_value P (P.lift x)).symm.trans
      (congrArg P.ilp.value (P.project_lift x))

/-- Positive denominator clearing preserves a raw rational inequality. -/
theorem rowOfRat_sat (coeffs : List (ℕ × ℚ)) (bound : ℚ) (x : ℕ → ℚ) :
    (rowOfRat coeffs bound).Sat x ↔ evalRat coeffs x ≤ bound :=
  Proofs.Logic.LinArith.Optimization.rowOfRat_sat coeffs bound x

theorem rowOfRat_holds (coeffs : List (ℕ × ℚ)) (bound : ℚ) (x : Integer.Assignment) :
    Integer.Holds (rowOfRat coeffs bound) x ↔ evalRat coeffs x.toRat ≤ bound :=
  (Integer.holds_iff_rat _ _).trans (rowOfRat_sat coeffs bound x.toRat)

theorem Objective.ofRat_eval (coeffs : List (ℕ × ℚ)) (x : ℕ → ℚ) :
    (Objective.ofRat coeffs).eval x = evalRat coeffs x :=
  Proofs.Logic.LinArith.Optimization.objectiveOfRat_eval coeffs x

theorem Problem.standard_rowCount (P : Problem) : P.toStandard.rows.length = P.rows.length :=
  List.length_mapIdx

/-- Splitting doubles the stored coefficients and adds one slack entry per row. -/
theorem Problem.standard_entryCount (P : Problem) :
    Size.entryCount P.toStandard.rows P.toStandard.objective =
      2 * Size.entryCount P.rows P.objective + P.rows.length := by
  simp only [Size.entryCount, Problem.toStandard,
    Proofs.Logic.LinArith.Optimization.entryCount_standardRows,
    Proofs.Logic.LinArith.Optimization.splitCoeffs_length]
  omega

end Silmaril.Logic.LinArith.Optimization
