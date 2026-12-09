module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3

open GuardBinding.Semantics

/-- Exhaustive recognizers on one `Loaded` value make body VC 3 true in
all valuations, without using the restored equality. -/
theorem positive_of_vc (c : Capture) (j : Join) (v : Nat → Loaded)
    (h : checkVC c j = true) : positive j v = true := by
  have same : j.negatedSpecified = j.specified ∧ j.unspecified = j.specified :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  cases v j.specified <;> simp_all [positive, Loaded.isSpecified]

theorem positive_of_check (c : Capture) (j : Join) (v : Nat → Loaded)
    (h : check c j = true) : positive j v = true :=
  positive_of_vc c j v (Bool.and_eq_true_iff.mp h).2

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Body3
