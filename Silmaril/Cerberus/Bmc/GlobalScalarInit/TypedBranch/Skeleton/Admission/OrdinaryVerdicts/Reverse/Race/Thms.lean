module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdictComplete
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.ClockJoint.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race

/-- Defining equations only; this does not prove a UB or admission verdict. -/
theorem holds_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (threads : checkThreads η = true) (memory : checkMemory η = true)
    (input : Hb.checkInputs η e = true)
    (clock : V → Int) (s : ClockJoint.Slice)
    (ok : indexed s (fun a => η.set .w (e a)) (fun a => η.set .a (e a)) = true) :
    Hb.Holds s.cat (Mo.withClocks x clock) ∧ Holds s (Mo.withClocks x clock) :=
  ⟨fun r hr => ClockJoint.eval_preserved_of_build built clock s.cat.rf.ast 56 r.term (.bool true)
    (hbRoots built input s.cat s.queue (by simp only [indexed, Bool.and_eq_true_iff] at ok; tauto) r hr),
   fun r hr => ClockJoint.eval_preserved_of_build built clock s.cat.rf.ast 56 r.term (.bool true) (raceRoots built threads memory s ok r hr)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race
