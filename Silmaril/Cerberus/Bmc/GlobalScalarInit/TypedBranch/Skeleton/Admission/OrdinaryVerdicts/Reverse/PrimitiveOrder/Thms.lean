module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveOrder
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder

/-- Satisfy the installed primitive definitions with the raw source cells,
under the same CO-clock extension used by the CAT result. -/
theorem holds_of_checks (s : ClockJoint.Slice) (x : Extension) (clock : V → Int)
    (link : indexed s.cat s.queue = true) (source : checkSource s.cat x = true) :
    Attached s (Mo.withClocks x clock) :=
  ⟨link, proofOfSource s.cat x clock source⟩

/-- Append the two complete primitive grids to the selected joint roots.
Each receipt retains its own term table and queue coordinates. -/
theorem joint_of_source {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (ordinary : Cat.RC11.OrdinaryChecks η) (clock : Fin n → Int)
    (s : ClockJoint.Slices) (p : ClockJoint.Slice) (checked : ClockJoint.check η e inv x clock s = true)
    (link : indexed p.cat p.queue = true) (source : checkSource p.cat x = true) :
    ClockJoint.Holds s (Mo.withClocks x (clock ∘ e)) ∧ Attached p (Mo.withClocks x (clock ∘ e)) :=
  ⟨ClockJoint.holds_of_source built ordinary clock s checked, holds_of_checks p x (clock ∘ e) link source⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder
