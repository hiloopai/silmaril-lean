module

public import Silmaril.X86.Intrinsics.Estimate.Thms
public import Silmaril.X86.Intrinsics.EstimateCheck.Defs
import Silmaril.Proofs.X86.Intrinsics.EstimateCheck.Basic

public section

namespace Silmaril.X86.Intrinsics.Estimate

open Numeric.Ieee754 Numeric.Approx

/-- The check has no dependency on how the estimate was produced. -/
theorem check_sound {F : Std.Interchange} (op : Op) (x z : Binary F)
    (h : check op x z = true) : admissible op x z :=
  Proofs.X86.Intrinsics.EstimateCheck.check_sound op x z h

theorem checked_enclosure {F : Std.Interchange} (op : Op) (x z : Binary F)
    (h : check op x z = true) :
    ∃ a b : ℝ, toValue x = Value.finite a ∧ toValue z = Value.finite b ∧
      target op a ∈ (enclosure op F b).points dist := by
  obtain ⟨a, b, hx, hz, hr⟩ := check_sound op x z h
  exact ⟨a, b, hx, hz, target_mem op F _ _ hr⟩

end Silmaril.X86.Intrinsics.Estimate
