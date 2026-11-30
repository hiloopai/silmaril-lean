module

public import Silmaril.Logic.LinArith.Integer.Thms
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Silmaril.Logic.LinArith.Integer.Examples

/-- The equality `2x₀ = 1` written as two inequalities. -/
def halfIntegral : System :=
  [⟨[(0, 2)], 1⟩, ⟨[(0, -2)], -1⟩]

theorem halfIntegral_relaxation_feasible : LinArith.Feasible ℚ halfIntegral := by
  refine ⟨fun _ => 1 / 2, fun row member => ?_⟩
  simp [halfIntegral] at member
  rcases member with rfl | rfl <;> norm_num [Ineq.Sat, Ineq.eval]

def halfIntegralCert : SplitCertificate :=
  ⟨0, 0, [0, 1, 2], [1, 0, 2]⟩

theorem halfIntegral_split_accepted : checkSplit halfIntegral halfIntegralCert = true := by decide

theorem halfIntegral_infeasible : ¬ Feasible halfIntegral :=
  checkSplit_sound halfIntegral_split_accepted

/-- The refutation is true even though this altered evidence fails to check. -/
theorem halfIntegral_tampered_rejected :
    checkSplit halfIntegral { halfIntegralCert with atMost := [0, 0, 2] } = false := by decide

theorem halfIntegral_tampered_unknown :
    splitChecker.certify halfIntegral { halfIntegralCert with atMost := [0, 0, 2] } = none := by
  simp [SoundChecker.certify, splitChecker, halfIntegral_tampered_rejected]

/-- The equality `2x₀ = 2` admits the integer witness `x₀ = 1`. -/
def integral : System :=
  [⟨[(0, 2)], 2⟩, ⟨[(0, -2)], -2⟩]

theorem integral_feasible : Feasible integral :=
  checkAssignment_sound (x := fun _ => 1) (by decide)

theorem integral_wrong_assignment_rejected : checkAssignment integral (fun _ => 0) = false := by decide

theorem integral_wrong_problem_rejected : checkSplit integral halfIntegralCert = false := by decide

end Silmaril.Logic.LinArith.Integer.Examples
