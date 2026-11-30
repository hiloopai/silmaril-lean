module

public import Silmaril.Logic.Smt.DPLLT.Defs
public import Silmaril.Logic.SAT.CNF.Thms

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Proofs

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {M : Uflia.Model A} {τ : Assignment}

theorem abstractLiteral_var (l : Literal atoms) :
    (abstractLiteral atoms l).var = l.atom.val + 1 := by
  obtain ⟨i, p⟩ := l
  cases p <;> rfl

theorem abstractLiteral_pos (l : Literal atoms) : (abstractLiteral atoms l).pos = l.positive := by
  obtain ⟨i, p⟩ := l
  cases p <;> simp [abstractLiteral, SAT.Lit.pos]

private theorem eval_abstractLiteral (l : Literal atoms) :
    (abstractLiteral atoms l).eval τ = (τ (l.atom.val + 1) == l.positive) := by
  rw [SAT.Lit.eval, abstractLiteral_var, abstractLiteral_pos]

theorem project_realizes (atoms : AtomMap A) (M : Uflia.Model A) :
    Realizes atoms M (project atoms M) := by
  intro i
  simp [project, i.isLt]

private theorem eval_not (φ : Uflia.Formula A) :
    M.eval (.app .not (fun _ => φ)) = !(M.eval φ) := rfl

private theorem eval_or (φ ψ : Uflia.Formula A) :
    M.eval (.app .or (Fin.cases φ (fun _ => ψ))) = (M.eval φ || M.eval ψ) := rfl

theorem eval_liftLiteral (h : Realizes atoms M τ) (l : Literal atoms) :
    M.eval (liftLiteral atoms l).toFormula = (abstractLiteral atoms l).eval τ := by
  rw [eval_abstractLiteral]
  obtain ⟨i, p⟩ := l
  cases p <;> simp [liftLiteral, SAT.Institution.Literal.rename, TheoryLiteral.toFormula,
    eval_not, ← h i]

theorem eval_recomposeClause (h : Realizes atoms M τ) (C : Clause atoms) :
    M.eval (recomposeClause atoms C) = (abstractClause atoms C).eval τ := by
  induction C with
  | nil => rfl
  | cons l C ih =>
    simp only [recomposeClause, eval_or, eval_liftLiteral h l, ih, abstractClause,
      List.map_cons, SAT.Clause.eval_cons]

theorem holds_recompose_iff (h : Realizes atoms M τ) (F : Problem atoms) :
    (recompose atoms F).Holds M ↔ (abstract atoms F).eval τ = true := by
  rw [SAT.CNF.eval_eq_true_iff]
  simp only [recompose, Uflia.Problem.Holds, abstract, List.forall_mem_map,
    Uflia.Model.Holds, eval_recomposeClause h]

theorem holds_trail_iff (h : Realizes atoms M τ) (σ : Trail atoms) :
    σ.Holds M ↔ σ.Agrees τ := by
  simp only [Trail.Holds, Trail.Agrees, Uflia.Model.Holds, eval_liftLiteral h]

theorem agrees_iff_eval_blockingClause_false (σ : Trail atoms) (τ : Assignment) :
    σ.Agrees τ ↔ (abstractClause atoms σ.blockingClause).eval τ = false := by
  rw [SAT.Clause.eval_eq_false_iff]
  simp only [Trail.Agrees, Trail.blockingClause, abstractClause, List.forall_mem_map]
  apply forall_congr'
  intro l
  apply imp_congr_right
  intro _
  simp only [eval_abstractLiteral]
  cases l.positive <;> cases τ (l.atom.val + 1) <;> decide

theorem valid_blockingClause_iff (σ : Trail atoms) :
    ValidClause atoms σ.blockingClause ↔ ∀ M : Uflia.Model A, ¬ σ.Holds M := by
  unfold ValidClause
  apply forall_congr'
  intro M
  have h := project_realizes atoms M
  rw [holds_trail_iff h, agrees_iff_eval_blockingClause_false]
  change M.eval (recomposeClause atoms σ.blockingClause) = true ↔ _
  rw [eval_recomposeClause h]
  cases (abstractClause atoms σ.blockingClause).eval (project atoms M) <;> simp

theorem eval_append_learned_iff (h : Realizes atoms M τ) (F G : Problem atoms)
    (hG : ∀ C ∈ G, ValidClause atoms C) :
    (abstract atoms F ++ abstract atoms G : SAT.CNF).eval τ = true ↔
      (abstract atoms F).eval τ = true := by
  have hg : (abstract atoms G).eval τ = true := by
    rw [← holds_recompose_iff h]
    intro φ hφ
    obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hφ
    exact hG C hc M
  simp [hg]

theorem sat_iff (F : Problem atoms) :
    (recompose atoms F).Sat ↔
      ∃ τ : Assignment, (abstract atoms F).eval τ = true ∧ Realizable atoms τ := by
  constructor
  · rintro ⟨M, hM⟩
    have h := project_realizes atoms M
    exact ⟨project atoms M, (holds_recompose_iff h F).1 hM, M, h⟩
  · rintro ⟨τ, hτ, M, h⟩
    exact ⟨M, (holds_recompose_iff h F).2 hτ⟩

theorem unsat_of_learned_unsat {F G : Problem atoms} (hG : ∀ C ∈ G, ValidClause atoms C)
    (h : SAT.CNF.Unsat (abstract atoms F ++ abstract atoms G)) : (recompose atoms F).Unsat := by
  rintro ⟨M, hM⟩
  have hr := project_realizes atoms M
  have hs := (eval_append_learned_iff hr F G hG).2 ((holds_recompose_iff hr F).1 hM)
  rw [h (project atoms M)] at hs
  cases hs

end Silmaril.Logic.Smt.DPLLT.Proofs
