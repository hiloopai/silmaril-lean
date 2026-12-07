module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Hb.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport

/-- Evaluate both the installed recurrence slice and its builtin export in
one clock-extended source interpretation, without a root-truth premise. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (input : Hb.checkInputs η e = true) (clock : V → Int)
    (s : ClockJoint.Slice) (ok : indexed s = true) : Attached s (Mo.withClocks x clock) :=
  ⟨ok, fun r hr => ClockJoint.eval_preserved_of_build built clock s.cat.rf.ast 56 r.term (.bool true)
    (Hb.holds_of_build built input s.cat s.queue (Bool.and_eq_true_iff.mp ok).1 r hr),
    hbExportRoots built clock s (Bool.and_eq_true_iff.mp ok).2⟩

/-- Add the attached export to the previously selected CAT and Common roots. -/
theorem joint_of_source {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (ordinary : Cat.RC11.OrdinaryChecks η) (clock : Fin n → Int)
    (s : ClockJoint.Slices) (p out : ClockJoint.Slice) (checked : ClockJoint.check η e inv x clock s = true)
    (link : PrimitiveOrder.indexed p.cat p.queue = true) (source : PrimitiveOrder.checkSource p.cat x = true)
    (input : Hb.checkInputs η e = true) (exportOk : indexed out = true) :
    (ClockJoint.Holds s (Mo.withClocks x (clock ∘ e)) ∧ PrimitiveOrder.Attached p (Mo.withClocks x (clock ∘ e))) ∧
      Attached out (Mo.withClocks x (clock ∘ e)) :=
  ⟨PrimitiveOrder.joint_of_source built ordinary clock s p checked link source,
    holds_of_build built input (clock ∘ e) out exportOk⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport
