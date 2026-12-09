module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected.ReadBinding.Guard.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.ProjectedGuardFromExecution

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected

/-- The checked projection already validates the actual Event and guard
accessor, even for rows excluded from the active view. -/
theorem eventGuard_of_checkExecution {e : Execution} (ok : checkExecution e = true)
    (i : ExactRf.Semantics.Event) : Nonempty (EventGuardBinding e i) := guardLookupProof ok i

/-- Select the guards from the actual execution paired with this iteration
in the checked capture. No separate pointwise guard check is required. -/
theorem eventGuard_of_check {p : Capture} {r : Enumerator.Capture} {c : CatSource.Capture}
    {d : Dependencies.Capture} {s : Branch.SkeletonV1.Capture} {e : Execution}
    {it : Enumerator.Iteration} (ok : check p r c d s = true)
    (pair : (e,it) ∈ p.executions.zip r.iterations) (i : ExactRf.Semantics.Event) :
    Nonempty (EventGuardBinding e i) := by
  simp only [check, Bool.and_eq_true, and_assoc] at ok
  have row := List.all_eq_true.mp ok.2.2.2 _ pair
  simp only [Bool.and_eq_true, and_assoc] at row
  exact eventGuard_of_checkExecution row.1 i

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Projected
