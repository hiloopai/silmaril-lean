module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.HbExport.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.PrimitiveOrder.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence

/-- Satisfy the complete installed release-sequence families with the
resolved source bindings. The pinned cut only specializes `rs_prime`. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : checkSelector η inv = true) (cut : checkTail η = true)
    (clock : V → Int) (s : ClockJoint.Slice) (ok : indexed s = true) : Holds s (Mo.withClocks x clock) :=
  fun r hr => ClockJoint.eval_preserved_of_build built clock s.cat.rf.ast 56 r.term (.bool true)
    (releaseRoots built (checkedSelector selector) cut s ok r hr)

/-- Extend the same bounded source interpretation, with each receipt retaining
its own queue and term indices. -/
theorem joint_of_source {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (ordinary : Cat.RC11.OrdinaryChecks η) (clock : Fin n → Int)
    (s : ClockJoint.Slices) (p out ec rel : ClockJoint.Slice) (checked : ClockJoint.check η e inv x clock s = true)
    (link : PrimitiveOrder.indexed p.cat p.queue = true) (source : PrimitiveOrder.checkSource p.cat x = true)
    (input : Hb.checkInputs η e = true) (exportOk : HbExport.indexed out = true)
    (ecoOk : Eco.indexed ec = true) (reads : Fr.checkReads ec.cat x = true)
    (selector : checkSelector η inv = true) (cut : checkTail η = true) (releaseOk : indexed rel = true) :
    (((ClockJoint.Holds s (Mo.withClocks x (clock ∘ e)) ∧ PrimitiveOrder.Attached p (Mo.withClocks x (clock ∘ e))) ∧
      HbExport.Attached out (Mo.withClocks x (clock ∘ e))) ∧ Eco.Attached ec (Mo.withClocks x (clock ∘ e))) ∧
      Holds rel (Mo.withClocks x (clock ∘ e)) :=
  ⟨Eco.joint_of_source built ordinary clock s p out ec checked link source input exportOk ecoOk reads,
    holds_of_build built selector cut (clock ∘ e) rel releaseOk⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ReleaseSequence
