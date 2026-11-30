module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Thms
import Silmaril.Logic.SAT.CNF.Thms

public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Search.Proofs

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {σ : Trail atoms} {l : Literal atoms} {F : Problem atoms}
variable {oracle : TheoryOracle atoms} {M : Uflia.Model A}

theorem fresh_count_lt (domain : List atoms.Index) (member : l.atom ∈ domain)
    (fresh : Fresh σ l.atom) :
    (domain.filter fun i => decide (Fresh (l :: σ) i)).length <
      (domain.filter fun i => decide (Fresh σ i)).length := by
  have eq : (domain.filter fun i => decide (Fresh (l :: σ) i)) =
      (domain.filter fun i => decide (Fresh σ i)).filter (fun i => decide (i ≠ l.atom)) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    rw [← Bool.decide_and, decide_eq_decide]
    simp [Fresh, beq_eq_false_iff_ne, ne_comm]
  rw [eq, List.length_filter_lt_length_iff_exists]
  exact ⟨l.atom, List.mem_filter.mpr ⟨member, decide_eq_true fresh⟩, by simp⟩

theorem modelLeaf (total : Total σ) (clear : ∀ C ∈ F, ¬ Falsifies σ C)
    (holds : M ∈ (Uflia.room A).modelsOf (trailTheory σ)) :
    Derivation oracle F σ (.sat M) := by
  have realizes := project_realizes atoms M
  have agrees := (holds_trail_iff realizes σ).mp (holds_trailTheory.mp holds)
  refine .model (project atoms M) realizes agrees ((SAT.CNF.eval_eq_true_iff _ _).mpr ?_)
  intro D hD
  obtain ⟨C, member, rfl⟩ := List.mem_map.mp hD
  exact Bool.eq_true_of_not_eq_false fun h => clear C member (falsifies_of_total total agrees h)

end Silmaril.Logic.Smt.DPLLT.Calculus.Search.Proofs
