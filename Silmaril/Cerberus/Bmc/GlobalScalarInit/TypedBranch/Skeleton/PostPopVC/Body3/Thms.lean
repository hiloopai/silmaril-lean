module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3

open GuardBinding.Semantics

/-- The actual restored equality, interpreted in the same datatype valuation,
is sufficient for this positive VC. No aggregate or solver status is involved. -/
theorem positive_of_binding (c : Capture) (j : Join) (v : Nat → Loaded)
    (h : check c j = true) (binding : v j.lhs = .specified j.value) : positive j v = true := by
  have same : j.lhs = j.specified := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  simp [positive, ← same, binding, Loaded.isSpecified]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3
