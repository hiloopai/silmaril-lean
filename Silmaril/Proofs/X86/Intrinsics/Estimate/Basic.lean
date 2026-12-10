module

public import Silmaril.X86.Intrinsics.Estimate.Accuracy

public section

namespace Silmaril.Proofs.X86.Intrinsics.Estimate

open Silmaril.X86.Intrinsics.Estimate Silmaril.Numeric.Ieee754

theorem tolerance_bounds (op : Op) (F : Std.Interchange) :
    0 ≤ (op.tolerance F : ℝ) ∧ (op.tolerance F : ℝ) < 1 := by
  cases op with
  | exp2 => norm_num [Op.tolerance]
  | reciprocal a | reciprocalSqrt a =>
    cases a <;> by_cases h : F.t = 23 <;> norm_num [Op.tolerance, h]

theorem target_mem (op : Op) (F : Std.Interchange) (t z : ℝ)
    (h : relative op F t z) : t ∈ (enclosure op F z).points dist := by
  let ε : ℝ := op.tolerance F
  obtain ⟨he, hl⟩ := tolerance_bounds op F
  have hb : dist z t ≤ ε * |t| := by
    unfold relative at h
    split at h
    · exact h
    · exact h.le
  have ht : |t| ≤ dist z t + |z| := by
    simpa [Real.dist_eq, abs_sub_comm] using dist_triangle t z 0
  have hd : |t| ≤ |z| / (1 - ε) := by
    apply (le_div_iff₀ (sub_pos.mpr hl)).mpr
    linarith
  change dist t z ≤ ε * (|z| / (1 - ε))
  rw [dist_comm]
  exact hb.trans (mul_le_mul_of_nonneg_left hd he)

end Silmaril.Proofs.X86.Intrinsics.Estimate
