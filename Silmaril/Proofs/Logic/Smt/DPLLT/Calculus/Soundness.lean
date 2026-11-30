module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Defs
public import Silmaril.Logic.Smt.DPLLT.Thms
public import Silmaril.Logic.SAT.CNF.Thms

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Proofs

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {σ core : Trail atoms} {F : Problem atoms} {C : Clause atoms}
variable {l : Literal atoms} {M : Uflia.Model A} {τ : Assignment}
variable {oracle : TheoryOracle atoms}

@[simp] theorem contains_iff : contains σ l = true ↔ l ∈ σ := by
  have eq_iff (k : Literal atoms) : sameLiteral l k = true ↔ l = k := by
    cases l
    cases k
    simp [sameLiteral]
  rw [contains, List.any_eq_true]
  exact ⟨fun ⟨k, hk, he⟩ => (eq_iff k).1 he ▸ hk,
    fun h => ⟨l, h, (eq_iff l).2 rfl⟩⟩

theorem eval_opposite (l : Literal atoms) (τ : Assignment) :
    (abstractLiteral atoms (opposite l)).eval τ = !(abstractLiteral atoms l).eval τ := by
  simp only [SAT.Lit.eval, abstractLiteral_var, abstractLiteral_pos, opposite]
  cases l.positive <;> cases τ (l.atom.val + 1) <;> rfl

theorem agrees_cons :
    Trail.Agrees (l :: σ) τ ↔ (abstractLiteral atoms l).eval τ = true ∧ σ.Agrees τ := by
  simp [Trail.Agrees]

theorem holds_cons :
    Trail.Holds (l :: σ) M ↔ M.Holds (liftLiteral atoms l).toFormula ∧ σ.Holds M := by
  simp [Trail.Holds]

theorem holds_decision (h : σ.Holds M) :
    Trail.Holds (l :: σ) M ∨ Trail.Holds (opposite l :: σ) M := by
  have hr := project_realizes atoms M
  simp only [holds_trail_iff hr, agrees_cons, (holds_trail_iff hr σ).1 h, and_true, eval_opposite]
  cases (abstractLiteral atoms l).eval (project atoms M) <;> decide

theorem holds_trailTheory :
    M ∈ (Uflia.room A).modelsOf (trailTheory σ) ↔ σ.Holds M := by
  change (∀ φ ∈ σ.map (fun l => (liftLiteral atoms l).toFormula), M.Holds φ) ↔ σ.Holds M
  simp only [List.forall_mem_map, Trail.Holds]

theorem refutes_sound (h : oracle.Refutes σ) (M : Uflia.Model A) : ¬ σ.Holds M := by
  obtain ⟨refutes, _⟩ := h
  exact fun hM => refutes ⟨M, holds_trailTheory.2 hM⟩

theorem theoryConflict_sound (support : core ⊆ σ) (h : oracle.Refutes core) :
    ¬ σ.Holds M :=
  fun hM => refutes_sound h M (fun l hl => hM l (support hl))

theorem theoryPropagate_sound (support : core ⊆ σ) (h : oracle.Refutes (opposite l :: core))
    (hσ : σ.Holds M) : Trail.Holds (l :: σ) M := by
  rcases holds_decision (l := l) hσ with first | second
  · exact first
  · refine (theoryConflict_sound (oracle := oracle) ?_ h second).elim
    intro k hk
    exact (List.mem_cons.mp hk).elim (fun he => he ▸ List.mem_cons_self)
      (fun hm => List.mem_cons_of_mem _ (support hm))

private theorem eval_mem_clause (h : (abstractClause atoms C).eval τ = true) :
    ∃ l ∈ C, (abstractLiteral atoms l).eval τ = true := by
  obtain ⟨k, hk, he⟩ := (SAT.Clause.eval_eq_true_iff _ _).1 h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
  exact ⟨l, hl, he⟩

theorem falsifies_sound (h : Falsifies σ C) (hσ : σ.Agrees τ) :
    (abstractClause atoms C).eval τ = false := by
  apply (SAT.Clause.eval_eq_false_iff _ _).2
  intro k hk
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hk
  have he := hσ (opposite l) (contains_iff.1 (List.all_eq_true.mp h l hl))
  simpa [eval_opposite] using he

theorem unit_sound (h : IsUnit σ C l) (hσ : σ.Agrees τ)
    (hC : (abstractClause atoms C).eval τ = true) : Trail.Agrees (l :: σ) τ := by
  obtain ⟨k, hk, he⟩ := eval_mem_clause hC
  have hcases := Bool.or_eq_true_iff.mp (List.all_eq_true.mp h.2.2 k hk)
  refine agrees_cons.2 ⟨?_, hσ⟩
  rcases hcases with hsame | hOpp
  · have hmem : l ∈ [k] := contains_iff.1 (by simpa [contains] using hsame)
    rwa [List.mem_singleton.mp hmem]
  · have hfalse := hσ (opposite k) (contains_iff.mp hOpp)
    simp [eval_opposite, he] at hfalse

theorem holds_clause_of_mem (hF : (recompose atoms F).Holds M) (hC : C ∈ F) :
    M.Holds (recomposeClause atoms C) :=
  hF _ (List.mem_map_of_mem hC)

theorem holds_learn_iff (valid : ValidClause atoms C) :
    (recompose atoms (C :: F)).Holds M ↔ (recompose atoms F).Holds M := by
  simp [recompose, Uflia.Problem.Holds, valid M]

private theorem of_forced {result : Outcome A}
    (forced : ∀ M : Uflia.Model A, σ.Holds M → (recompose atoms F).Holds M →
      Trail.Holds (l :: σ) M)
    (h : result.Holds F (l :: σ)) : result.Holds F σ := by
  cases result with
  | unsat => exact fun M hσ hF => h M (forced M hσ hF) hF
  | sat M => exact ⟨(holds_cons.1 h.1).2, h.2⟩

theorem sound {result : Outcome A} (derivation : Derivation oracle F σ result) :
    result.Holds F σ := by
  induction derivation with
  | clauseConflict member falsified =>
    intro M hσ hF
    have hr := project_realizes atoms M
    have hC := holds_clause_of_mem hF member
    have hf := falsifies_sound falsified ((holds_trail_iff hr _).1 hσ)
    simp only [Uflia.Model.Holds, eval_recomposeClause hr, hf] at hC
    cases hC
  | theoryConflict support conflict =>
    exact fun M hσ => (theoryConflict_sound support conflict hσ).elim
  | unit member unit _ ih =>
    refine of_forced (fun M hσ hF => ?_) ih
    have hr := project_realizes atoms M
    have hC := holds_clause_of_mem hF member
    rw [Uflia.Model.Holds, eval_recomposeClause hr] at hC
    exact (holds_trail_iff hr _).2 (unit_sound unit ((holds_trail_iff hr _).1 hσ) hC)
  | theoryPropagate _ support conflict _ ih =>
    exact of_forced (fun _ hσ _ => theoryPropagate_sound support conflict hσ) ih
  | @learn _ _ _ result valid _ ih =>
    cases result with
    | unsat => exact fun M hσ hF => ih M hσ (holds_learn_iff valid |>.2 hF)
    | sat M => exact ⟨ih.1, (holds_learn_iff valid).1 ih.2⟩
  | decideSat _ _ ih =>
    exact ⟨(holds_cons.1 ih.1).2, ih.2⟩
  | @backtrack _ _ _ result _ _ _ ih₁ ih₂ =>
    cases result with
    | unsat =>
      intro M hσ hF
      exact (holds_decision (M := M) hσ).elim (fun h => ih₁ M h hF) (fun h => ih₂ M h hF)
    | sat M => exact ⟨(holds_cons.1 ih₂.1).2, ih₂.2⟩
  | model _ realizes agrees satisfies =>
    exact ⟨(holds_trail_iff realizes _).2 agrees, (holds_recompose_iff realizes _).2 satisfies⟩

end Silmaril.Logic.Smt.DPLLT.Calculus.Proofs
