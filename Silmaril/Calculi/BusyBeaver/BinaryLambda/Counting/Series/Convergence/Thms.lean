module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Counting.Convergence

/-! A lower bound on the convergence radii of the binary lambda generating series. -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting

/-- The binary encoding bounds the number of terms of length `n` by `2 ^ n`. -/
theorem count_le_two_pow (m n : Nat) : count m n ≤ 2 ^ n :=
  ConvergenceProofs.count_le_two_pow m n

/-- Each fixed-context series converges absolutely in the complex disk of radius `1 / 2`. -/
theorem summable_norm_count (m : Nat) (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Summable (fun n : Nat => ‖(count m n : ℂ) * z ^ n‖) :=
  ConvergenceProofs.summable_norm_count m z hz

/-- The unrestricted series converges absolutely in the complex disk of radius `1 / 2`. -/
theorem summable_norm_countAll (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Summable (fun n : Nat => ‖(countAll n : ℂ) * z ^ n‖) :=
  ConvergenceProofs.summable_norm_countAll z hz

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting
