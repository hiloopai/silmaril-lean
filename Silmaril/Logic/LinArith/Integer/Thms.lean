module

public import Silmaril.Logic.Checker.Defs
public import Silmaril.Logic.LinArith.Integer.Defs
public import Silmaril.Logic.Reduction.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Silmaril.Proofs.Logic.LinArith.Integer

@[expose] public section

namespace Silmaril.Logic.LinArith.Integer

theorem eval_cast (row : Ineq) (x : Assignment) :
    (eval row x : ℚ) = row.eval x.toRat :=
  Proofs.Logic.LinArith.Integer.eval_cast row x

theorem holds_iff_rat (row : Ineq) (x : Assignment) :
    Holds row x ↔ row.Sat x.toRat :=
  Proofs.Logic.LinArith.Integer.holds_iff_rat row x

theorem feasible_relaxation {rows : System} :
    Feasible rows → LinArith.Feasible ℚ rows :=
  Proofs.Logic.LinArith.Integer.feasible_relaxation

theorem checkAssignment_iff (rows : System) (x : Assignment) :
    checkAssignment rows x = true ↔ Satisfies rows x := by
  simp [checkAssignment, Satisfies, Holds, List.all_eq_true]

theorem checkAssignment_sound {rows : System} {x : Assignment}
    (accepted : checkAssignment rows x = true) : Feasible rows :=
  ⟨x, (checkAssignment_iff rows x).mp accepted⟩

/-- Every integer model extends to one of the rational branches. Refuting both
branches therefore proves integer infeasibility. -/
theorem splitBranches_sound {rows : System} {j : ℕ} {k : ℤ}
    (refutes : ∀ side, ¬ LinArith.Feasible ℚ (splitBranch rows j k side)) :
    ¬ Feasible rows :=
  Proofs.Logic.LinArith.Integer.splitBranches_sound refutes

/-- View the split as two obligations in the shared verification reduction API. -/
def splitReduction (j : ℕ) (k : ℤ) :
    SoundReduction (fun rows => ¬ Feasible rows) (fun rows => ¬ LinArith.Feasible ℚ rows) :=
  SoundReduction.ofIndexed (fun rows side => splitBranch rows j k side)
    (fun _ refutes => splitBranches_sound refutes)

theorem checkSplit_sound {rows : System} {cert : SplitCertificate}
    (accepted : checkSplit rows cert = true) : ¬ Feasible rows :=
  Proofs.Logic.LinArith.Integer.checkSplit_sound accepted

/-- Expose split refutations through the shared checked-evidence interface. -/
def splitChecker : SoundChecker (fun rows => ¬ Feasible rows) (fun _ => SplitCertificate) where
  check := checkSplit
  sound := checkSplit_sound

end Silmaril.Logic.LinArith.Integer
