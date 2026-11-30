module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Defs
import Silmaril.Logic.Smt.DPLLT.Thms
import Silmaril.Logic.SAT.CNF.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Calculus.Soundness

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Proofs

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {oracle : TheoryOracle atoms} {σ : Trail atoms} {F : Problem atoms}
variable {l : Literal atoms} {i : atoms.Index} {τ : Assignment}

private theorem mem_or_opposite (covered : ¬ Fresh σ l.atom) :
    l ∈ σ ∨ opposite l ∈ σ := by
  have h := Bool.eq_true_of_not_eq_false covered
  obtain ⟨k, hk, he⟩ := List.any_eq_true.mp h
  have eq : k.atom = l.atom := beq_iff_eq.mp he
  obtain ⟨i, p⟩ := l
  obtain ⟨j, q⟩ := k
  change j = i at eq
  subst j
  cases p <;> cases q <;> simp_all [opposite]

private theorem falsifies_of_total (total : Total σ) (agrees : σ.Agrees τ)
    {C : Clause atoms} (falseClause : (abstractClause atoms C).eval τ = false) :
    Falsifies σ C := by
  apply List.all_eq_true.mpr
  intro l hl
  have hf := (SAT.Clause.eval_eq_false_iff _ _).mp falseClause _ (List.mem_map_of_mem hl)
  apply contains_iff.mpr
  rcases mem_or_opposite (total l.atom) with h | h
  · rw [agrees l h] at hf
    cases hf
  · exact h

private theorem completeLeaf (total : Total σ)
    (answer : (oracle σ).isSome = true) : ∃ result, Derivation oracle F σ result := by
  classical
  cases h : oracle σ with
  | none => simp [h] at answer
  | some cert =>
    cases cert with
    | unsat refutes =>
      exact ⟨.unsat, .theoryConflict (core := σ) (fun _ hm => hm) ⟨refutes, h⟩⟩
    | sat model satisfies =>
      let M : Uflia.Model A := model
      let τ := project atoms M
      have hr := project_realizes atoms M
      have hσ := (holds_trail_iff hr σ).1 (holds_trailTheory.1 satisfies)
      by_cases hF : (abstract atoms F).eval τ = true
      · exact ⟨.sat M, .model τ hr hσ hF⟩
      · rw [SAT.CNF.eval_eq_true_iff] at hF
        push Not at hF
        obtain ⟨D, hD, falseClause⟩ := hF
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hD
        exact ⟨.unsat, .clauseConflict hC
          (falsifies_of_total total hσ (Bool.eq_false_of_not_eq_true falseClause))⟩

private theorem fresh_of_fresh_cons (fresh : Fresh (l :: σ) i) :
    Fresh σ i ∧ i ≠ l.atom := by
  simp only [Fresh, List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at fresh ⊢
  exact ⟨fresh.2, Ne.symm fresh.1⟩

private theorem completeAux (complete : oracle.Complete) (todo : List atoms.Index) (σ : Trail atoms)
    (cover : ∀ i, Fresh σ i → i ∈ todo) : ∃ result, Derivation oracle F σ result := by
  induction todo generalizing σ with
  | nil =>
    have total : Total σ := fun i h => List.not_mem_nil (cover i h)
    exact completeLeaf total (complete σ total)
  | cons i rest ih =>
    by_cases fresh : Fresh σ i
    · have descend (l : Literal atoms) (hi : l.atom = i) :
          ∃ result, Derivation oracle F (l :: σ) result := by
        apply ih
        intro j hj
        obtain ⟨old, different⟩ := fresh_of_fresh_cons hj
        exact (List.mem_cons.mp (cover j old)).resolve_left (hi ▸ different)
      let pos : Literal atoms := ⟨i, true⟩
      obtain ⟨result, branch⟩ := descend pos rfl
      cases result with
      | sat M => exact ⟨.sat M, .decideSat fresh branch⟩
      | unsat =>
        obtain ⟨result, second⟩ := descend (opposite pos) rfl
        exact ⟨result, .backtrack fresh branch second⟩
    · apply ih
      intro j hj
      exact (List.mem_cons.mp (cover j hj)).resolve_left (fun eq => fresh (eq ▸ hj))

theorem complete (h : oracle.Complete) (F : Problem atoms) (σ : Trail atoms) :
    ∃ result, Derivation oracle F σ result :=
  completeAux h (List.finRange atoms.formulas.size) σ (fun i _ => List.mem_finRange i)

theorem unsat_iff (h : oracle.Complete) (F : Problem atoms) :
    Derivation oracle F [] .unsat ↔ (recompose atoms F).Unsat := by
  constructor
  · exact fun d ⟨M, hM⟩ => sound d M (by simp [Trail.Holds]) hM
  · intro unsat
    obtain ⟨result, derivation⟩ := complete h F []
    cases result with
    | unsat => exact derivation
    | sat M => exact (unsat ⟨M, (sound derivation).2⟩).elim

end Silmaril.Logic.Smt.DPLLT.Calculus.Proofs
