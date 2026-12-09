module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco

theorem attachedOfBuild {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (selector : checkSelector η inv = true) (clock : Fin n → Int)
    (order : Mo.checkOrdering η clock = true) (s : ClockJoint.Slice) (ok : indexed s = true)
    (reads : Fr.checkReads s.cat x = true) : Attached s (Mo.withClocks x (clock ∘ e)) := by
  have facts := ok
  simp only [indexed, Bool.and_eq_true_iff] at facts
  have fr := frRoots built (checkedSelector selector) s.cat s.queue (by tauto) reads
  have eco := ecoRoots built (checkedSelector selector) s.cat (by tauto)
  exact ⟨ok, moRoots built clock order s.cat s.queue (by tauto) reads,
    fun r hr => ClockJoint.eval_preserved_of_build built (clock ∘ e) s.cat.rf.ast 56 r.term (.bool true) (fr r hr),
    fun r hr => ClockJoint.eval_preserved_of_build built (clock ∘ e) s.cat.rf.ast 56 r.term (.bool true) (eco r hr)⟩

theorem attachedOfClockJoint {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (clock : Fin n → Int) (s : ClockJoint.Slices) (ec : ClockJoint.Slice)
    (checked : ClockJoint.check η e inv x clock s = true) (ecoOk : indexed ec = true)
    (reads : Fr.checkReads ec.cat x = true) : Attached ec (Mo.withClocks x (clock ∘ e)) := by
  simp only [ClockJoint.check, Bool.and_eq_true_iff] at checked
  exact attachedOfBuild built (by tauto) clock (by tauto) ec ecoOk reads

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Eco
