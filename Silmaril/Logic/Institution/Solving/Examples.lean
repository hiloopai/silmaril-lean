module

import Silmaril.Logic.Institution.Solving.Thms
import Silmaril.Logic.SAT.Institution.Ordinary.Defs
import Silmaril.Logic.SAT.LRAT.Thms

/-! Check LRAT proofs and model witnesses against the same CNF institution. -/

namespace Silmaril.Logic.Institution.Solving.Examples

open CategoryTheory Silmaril.Logic.SAT
open Silmaril.Logic.SAT.Institution (Problem totalInstitution)

private abbrev R : Room := totalInstitution.obj Nat

private def sentences (F : CNF) : Set R.Sen := {Problem.ofCNF F}

private def refutationChecker : SoundChecker (fun F => R.Unsatisfiable (sentences F))
    (fun _ => List LRAT.Step) where
  check := LRAT.check
  sound {p _} h := by
    rintro ⟨M, holds⟩
    have evalTrue : (Problem.ofCNF p).eval (Discrete.as M) = true :=
      holds _ (Set.mem_singleton _)
    rw [Problem.eval_ofCNF, LRAT.check_sound h (Discrete.as M)] at evalTrue
    contradiction

private def modelChecker (F : CNF) :
    SoundChecker (fun M : R.Mod => M ∈ R.modelsOf (sentences F)) (fun _ => Unit) where
  check M _ := F.eval (Discrete.as M)
  sound {p _} h := by
    intro φ hφ
    rw [Set.mem_singleton_iff.mp hφ]
    exact (Problem.eval_ofCNF (Discrete.as p) F).trans h

example : (Room.checkUnsat sentences refutationChecker LRAT.fourClauses
    LRAT.fourClausesProof).isSome = true := rfl

example : Room.checkUnsat sentences refutationChecker LRAT.satTwo LRAT.fourClausesProof = none :=
  rfl

example : (Room.checkModel (sentences LRAT.satTwo) (modelChecker LRAT.satTwo)
    (Discrete.mk (fun _ => true)) ()).isSome = true := rfl

example : Room.checkModel (sentences LRAT.satTwo) (modelChecker LRAT.satTwo)
    (Discrete.mk (fun _ => false)) () = none := rfl

end Silmaril.Logic.Institution.Solving.Examples
