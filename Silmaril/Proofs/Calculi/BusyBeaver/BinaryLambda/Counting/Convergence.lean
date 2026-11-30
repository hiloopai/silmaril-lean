module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.Thms
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators

/-! The codec's injectivity gives a geometric majorant for the generating series. -/

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.ConvergenceProofs

theorem count_le_two_pow (m n : Nat) : count m n ≤ 2 ^ n := by
  let bits (rank : Fin (count m n)) : List.Vector Bool n :=
    ⟨encode (unrank m n rank), ((exists_unrank_iff m n _).mp ⟨rank, rfl⟩).2⟩
  have hinj : Function.Injective bits := fun _ _ h =>
    encode_unrank_injective m n (congrArg Subtype.val h)
  simpa only [Fintype.card_fin, card_vector, Fintype.card_bool] using
    Fintype.card_le_of_injective bits hinj

private theorem summable_norm_of_le_two_pow (a : Nat → Nat) (ha : ∀ n, a n ≤ 2 ^ n)
    (z : ℂ) (hz : ‖z‖ < 1 / 2) : Summable (fun n : Nat => ‖(a n : ℂ) * z ^ n‖) := by
  have hlt : 2 * ‖z‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ zero_lt_two).mp hz
  have hgeom := summable_geometric_of_lt_one (mul_nonneg zero_le_two (norm_nonneg z)) hlt
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom
  rw [Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha n) (pow_nonneg (norm_nonneg z) n)

theorem summable_norm_count (m : Nat) (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Summable (fun n : Nat => ‖(count m n : ℂ) * z ^ n‖) :=
  summable_norm_of_le_two_pow (count m) (count_le_two_pow m) z hz

theorem summable_norm_countAll (z : ℂ) (hz : ‖z‖ < 1 / 2) :
    Summable (fun n : Nat => ‖(countAll n : ℂ) * z ^ n‖) :=
  summable_norm_of_le_two_pow countAll (fun n => count_le_two_pow (n - 1) n) z hz

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Counting.ConvergenceProofs
