module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.EcoJoint
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco

/-- The checked operand inventory and all three defining grids hold in the
same interpretation. RF is interpreted by the checked source selector. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : checkSelector η inv = true) (clock : Fin n → Int)
    (order : Mo.checkOrdering η clock = true) (s : ClockJoint.Slice) (ok : indexed s = true)
    (reads : Fr.checkReads s.cat x = true) : Attached s (Mo.withClocks x (clock ∘ e)) :=
  attachedOfBuild built selector clock order s ok reads

/-- Add the ECO roots to the prior bounded result, keeping each installed
root in its own receipt-local queue and term table. -/
theorem joint_of_source {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (ordinary : Cat.RC11.OrdinaryChecks η) (clock : Fin n → Int)
    (s : ClockJoint.Slices) (p out ec : ClockJoint.Slice) (checked : ClockJoint.check η e inv x clock s = true)
    (link : PrimitiveOrder.indexed p.cat p.queue = true) (source : PrimitiveOrder.checkSource p.cat x = true)
    (input : Hb.checkInputs η e = true) (exportOk : HbExport.indexed out = true)
    (ecoOk : indexed ec = true) (reads : Fr.checkReads ec.cat x = true) :
    ((ClockJoint.Holds s (Mo.withClocks x (clock ∘ e)) ∧ PrimitiveOrder.Attached p (Mo.withClocks x (clock ∘ e))) ∧
      HbExport.Attached out (Mo.withClocks x (clock ∘ e))) ∧ Attached ec (Mo.withClocks x (clock ∘ e)) :=
  ⟨HbExport.joint_of_source built ordinary clock s p out checked link source input exportOk,
    attachedOfClockJoint built clock s ec checked ecoOk reads⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco
