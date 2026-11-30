module

import Silmaril.Logic.Smt.NelsonOppen.Search.Refutation.Thms
meta import Silmaril.Logic.Smt.NelsonOppen.Search.Refutation.Thms

namespace Silmaril.Logic.Smt.NelsonOppen.SearchExamples

open Silmaril.Logic.Institution.Examples

private abbrev lang : Language Unit := ⟨fun _ _ _ => Empty, fun _ _ => Empty⟩
private abbrev ctx : Fin 2 → Unit := fun _ => ()
private abbrev theory : Set (FOL.Sentence lang.toFOL) := ∅
private abbrev Formulas := List (FOL.Formula lang.toFOL ctx)

private def p : PureProblem lang lang ctx := ([.not .tt], [])

private abbrev HasFalse (Φ : Formulas) := Bool × PLift (FOL.Formula.not .tt ∈ Φ)

private def localChecker : SoundChecker (fun Φ : Formulas => ¬ SideSat theory ctx Φ) HasFalse where
  check _ e := e.1
  sound {p e} _ := by
    rintro ⟨M, ρ, _, holds⟩
    exact holds (.not .tt) e.2.down trivial

private def evidence (includeDisequality accept : Bool) : RefutationEvidence HasFalse HasFalse p :=
  fun a =>
    if includeDisequality || a.equal ⟨0, rfl⟩ ⟨1, rfl⟩ then
      some (.inl (accept, ⟨List.mem_cons_of_mem _ List.mem_cons_self⟩))
    else none

#guard (refutationChecker localChecker localChecker).check p (evidence true true)
#guard !(refutationChecker localChecker localChecker).check p (evidence false true)
#guard !(refutationChecker localChecker localChecker).check p (evidence true false)

end Silmaril.Logic.Smt.NelsonOppen.SearchExamples
