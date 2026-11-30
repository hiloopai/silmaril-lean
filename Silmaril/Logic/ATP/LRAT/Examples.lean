module

import Silmaril.Logic.ATP.LRAT.Thms
import Silmaril.Logic.SAT.Institution.Ordinary.Defs

namespace Silmaril.Logic.ATP.LRAT.Examples

open CategoryTheory Silmaril.Consequence Silmaril.Consequence.Gentzen.Clausal
open Silmaril.Logic.Institution
open Silmaril.Logic.SAT.Institution (totalInstitution)

private abbrev R : Room := totalInstitution.obj Nat
private def presentation : Presentation totalInstitution.{0} := ⟨Nat, ∅⟩

private def positive : R.Sen := SAT.Institution.Problem.ofCNF [[1]]
private def negative : R.Sen := SAT.Institution.Problem.ofCNF [[-1]]
private def neg (_ : R.Sen) : R.Sen := negative

-- The same local assertion gives either a theorem query or a SAT query.
private def source (theoremQuery : Bool) : Problem presentation :=
  ⟨[positive], if theoremQuery then .theoremhood positive else .satisfiability⟩

private def interpret (M : R.Mod) (a : Nat) : Prop := M.as a = true

private theorem holds_positive (M : R.Mod) : R.Sat M positive ↔ interpret M 1 := by
  change (M.as 1 == true || false) && true = true ↔ M.as 1 = true
  cases M.as 1 <;> decide

private theorem holds_negative (M : R.Mod) : R.Sat M negative ↔ ¬ interpret M 1 := by
  change (M.as 1 == false || false) && true = true ↔ ¬ M.as 1 = true
  cases M.as 1 <;> decide

private def clauses (theoremQuery : Bool) : Clauses Nat :=
  if theoremQuery then [[.pos 1], [.neg 1]] else [[.pos 1]]

private def emit (theoremQuery : Bool) : {F : Clauses Nat // Coherent id F} :=
  ⟨clauses theoremQuery, by cases theoremQuery <;> decide⟩

private theorem preserves (b : Bool) (M : R.Mod) (hM : M ∈ R.modelsOf ((source b).refutation neg)) :
    CnfSat (Gentzen.signedSat interpret) M (emit b).val := by
  have hp : interpret M 1 := (holds_positive M).1 (hM positive (by
    have h : positive ∈ presentation.axioms ∪ (source b).localSentences :=
      Or.inr List.mem_cons_self
    cases b
    · exact h
    · exact Set.mem_insert_of_mem _ h))
  cases b
  · intro K hK
    have hK' : K = [Signed.pos 1] := by simpa [emit, clauses] using hK
    exact ⟨.pos 1, by simp [hK'], hp⟩
  · have hn : ¬ interpret M 1 := (holds_negative M).1 (hM negative (Set.mem_insert _ _))
    intro K hK
    change K ∈ [[Signed.pos 1], [Signed.neg 1]] at hK
    rcases List.mem_cons.mp hK with rfl | hK
    · exact ⟨.pos 1, List.mem_cons_self, hp⟩
    · obtain rfl := List.mem_singleton.mp hK
      exact ⟨.neg 1, List.mem_cons_self, hn⟩

private def backend :
    SoundReduction (fun b => R.Unsatisfiable ((source b).refutation neg)) SAT.CNF.Unsat :=
  (clausalReduction source interpret Subtype.val emit preserves).comp (dimacsReduction interpret id)

private def proof : List SAT.LRAT.Step := [.add 3 [] [1, 2]]

private theorem accepted : checker.check (encode id (emit true).val) proof = true := rfl

theorem unit_entails_unit : (source true).Valid := by
  refine (source true).valid_of_refutation (neg := neg) ?_ ?_
  · exact fun M h => (holds_negative M).2 (h ∘ (holds_positive M).2)
  apply backend.certifyChecked checker (p := true)
  intro q hq
  obtain ⟨c, hc, hq⟩ := hq
  change c ∈ ({emit true} : Set {F : Clauses Nat // Coherent id F}) at hc
  obtain rfl := Set.mem_singleton_iff.mp hc
  change q ∈ ({encode id (emit true).val} : Set SAT.CNF) at hq
  obtain rfl := Set.mem_singleton_iff.mp hq
  exact ⟨proof, accepted⟩

-- The SAT input lacks the negative unit and rejects the same evidence.
example : checker.check (encode id (emit false).val) proof = false := rfl

end Silmaril.Logic.ATP.LRAT.Examples
