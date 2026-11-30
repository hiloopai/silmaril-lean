module

public import Silmaril.Logic.Smt.DPLLT.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Basic

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {M : Uflia.Model A} {τ : Assignment}

@[simp] theorem abstractLiteral_var (l : Literal atoms) :
    (abstractLiteral atoms l).var = l.atom.val + 1 :=
  Proofs.abstractLiteral_var l

@[simp] theorem abstractLiteral_pos (l : Literal atoms) :
    (abstractLiteral atoms l).pos = l.positive :=
  Proofs.abstractLiteral_pos l

theorem abstractLiteral_ne_zero (l : Literal atoms) : abstractLiteral atoms l ≠ 0 := by
  intro h
  simpa [SAT.Lit.var] using (abstractLiteral_var l).symm.trans (congrArg SAT.Lit.var h)

theorem project_realizes (atoms : AtomMap A) (M : Uflia.Model A) :
    Realizes atoms M (project atoms M) :=
  Proofs.project_realizes atoms M

theorem eval_liftLiteral (h : Realizes atoms M τ) (l : Literal atoms) :
    M.eval (liftLiteral atoms l).toFormula = (abstractLiteral atoms l).eval τ :=
  Proofs.eval_liftLiteral h l

theorem eval_recomposeClause (h : Realizes atoms M τ) (C : Clause atoms) :
    M.eval (recomposeClause atoms C) = (abstractClause atoms C).eval τ :=
  Proofs.eval_recomposeClause h C

/-- Evaluation of the SAT abstraction and satisfaction of its SMT recomposition
agree for every assignment realized by the model. This includes the model's projection. -/
theorem holds_recompose_iff (h : Realizes atoms M τ) (F : Problem atoms) :
    (recompose atoms F).Holds M ↔ (abstract atoms F).eval τ = true :=
  Proofs.holds_recompose_iff h F

theorem holds_trail_iff (h : Realizes atoms M τ) (σ : Trail atoms) :
    σ.Holds M ↔ σ.Agrees τ :=
  Proofs.holds_trail_iff h σ

theorem Trail.holds_toUflia (σ : Trail atoms) :
    σ.toUflia.Holds M ↔ σ.Holds M := by
  simp only [Trail.toUflia, Uflia.Problem.Holds, List.forall_mem_map, Trail.Holds]

/-- A Boolean assignment falsifies the blocking clause exactly when it extends the trail. -/
theorem agrees_iff_eval_blockingClause_false (σ : Trail atoms) (τ : Assignment) :
    σ.Agrees τ ↔ (abstractClause atoms σ.blockingClause).eval τ = false :=
  Proofs.agrees_iff_eval_blockingClause_false σ τ

/-- The blocking clause is valid exactly when the trail is a theory conflict. -/
theorem valid_blockingClause_iff (σ : Trail atoms) :
    ValidClause atoms σ.blockingClause ↔ ∀ M : Uflia.Model A, ¬ σ.Holds M :=
  Proofs.valid_blockingClause_iff σ

/-- Adding theory-valid clauses preserves satisfaction for every realizable assignment. -/
theorem eval_append_learned_iff (h : Realizes atoms M τ) (F G : Problem atoms)
    (hG : ∀ C ∈ G, ValidClause atoms C) :
    (abstract atoms F ++ abstract atoms G : SAT.CNF).eval τ = true ↔
      (abstract atoms F).eval τ = true :=
  Proofs.eval_append_learned_iff h F G hG

/-- A model projects to a satisfying, realizable SAT assignment, and any
satisfying, realizable SAT assignment yields an SMT model. -/
theorem sat_iff (F : Problem atoms) :
    (recompose atoms F).Sat ↔
      ∃ τ : Assignment, (abstract atoms F).eval τ = true ∧ Realizable atoms τ :=
  Proofs.sat_iff F

/-- A Boolean refutation after appending theory-valid clauses refutes the SMT problem. -/
theorem unsat_of_learned_unsat {F G : Problem atoms} (hG : ∀ C ∈ G, ValidClause atoms C)
    (h : SAT.CNF.Unsat (abstract atoms F ++ abstract atoms G)) : (recompose atoms F).Unsat :=
  Proofs.unsat_of_learned_unsat hG h

end Silmaril.Logic.Smt.DPLLT
