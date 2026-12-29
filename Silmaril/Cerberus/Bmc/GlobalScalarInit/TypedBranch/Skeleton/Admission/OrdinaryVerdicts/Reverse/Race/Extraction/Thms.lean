module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.RaceExtraction
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction

open GuardBinding.Semantics.Decision (wireName)

/-- Definition satisfaction and extraction agreement in one clocked source interpretation.
The checked projection has exactly one UB family. Neither the report nor this
interpretation is a claim about all solutions of the installed query. -/
theorem joint_of_build {n : Nat} {η : Cat.Env n} {e : V ≃ Fin n} {inv : Fin n → Fin n} {x : Extension}
    (built : build η e inv = some x) (threads : Race.checkThreads η = true)
    (memory : Race.checkMemory η = true) (input : Hb.checkInputs η e = true)
    (clock : V → Int) (s : ClockJoint.Slice) (p : Projected.Execution) (r : Projected.Relation)
    (raceIndex : Race.indexed s (fun a => η.set .w (e a)) (fun a => η.set .a (e a)) = true)
    (rel : p.relation "ub" (wireName "race") = some r)
    (checked : check p s (Mo.withClocks x clock) r η e = true) :
    (Hb.Holds s.cat (Mo.withClocks x clock) ∧ Race.Holds s (Mo.withClocks x clock)) ∧
      Agrees p s (Mo.withClocks x clock) r η e :=
  ⟨Race.holds_of_build built threads memory input clock s raceIndex, agreement rel checked⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.Race.Extraction
