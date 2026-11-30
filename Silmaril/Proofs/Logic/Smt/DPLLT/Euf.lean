module

public import Silmaril.Logic.Smt.DPLLT.Euf.Defs
import Silmaril.Logic.Smt.DPLLT.Thms
import Silmaril.Logic.Smt.Euf.Thms

public section

namespace Silmaril.Proofs.Logic.Smt.DPLLT

open Silmaril.Logic.Smt.DPLLT
open Silmaril.Logic.Smt

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}

theorem valid_blockingClause_of_euf_collapsed (σ : Trail atoms) (atom : atoms.Index → Euf.Atom A)
    (aligned : ∀ l ∈ σ, atoms.formulas[l.atom] = Euf.Atom.toSmt (atom l.atom))
    (conflict : (σ.toEuf atom).Collapsed) : ValidClause atoms σ.blockingClause := by
  apply (valid_blockingClause_iff σ).mpr
  intro M holds
  refine Euf.Problem.unsat_of_collapsed conflict ⟨M, fun φ hφ => ?_⟩
  rcases List.mem_append.mp hφ with h | h
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    obtain ⟨hσ, pos⟩ := List.mem_filter.mp hl
    simpa only [liftLiteral, Logic.SAT.Institution.Literal.rename, TheoryLiteral.toFormula, pos,
      ite_true, aligned l hσ] using holds l hσ
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
    obtain ⟨hσ, neg⟩ := List.mem_filter.mp hl
    have pos : l.positive = false := Eq.mp (Bool.not_eq_true' _) neg
    simpa only [liftLiteral, Logic.SAT.Institution.Literal.rename, TheoryLiteral.toFormula, pos,
      Bool.false_eq_true, ite_false, aligned l hσ, Euf.Atom.toSmtDisequality] using holds l hσ

end Silmaril.Proofs.Logic.Smt.DPLLT
