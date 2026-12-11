module

public import Silmaril.Logic.Isabelle.Logics.CCL.Adequacy.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Adequacy

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.CCL Computational

variable {t : Term} {v : Value}

/-- Rebuild the computation in the object logic. Only beta, equality
substitution and reflexivity are needed for the steps. -/
theorem result (h : Eval t v) : Deduces ObjectLaw [] (equal t v.term) := by
  induction h with
  | bit | pair | lam => exact Deduces.refl _
  | @app f x b c w _ _ hf hw =>
    have a := Deduces.binary_left (Symbol.body (.app .x .y) .tt) (quote x) hf
    exact Deduces.trans a (Deduces.trans (Law.applyB b c x).object hw)
  | @cases t d e p l c v w _ _ ht hw =>
    have a := Deduces.binary_left (Symbol.cases d e p l) (quote c) ht
    exact Deduces.trans a (Deduces.trans (Law.caseB v d e p l c).object hw)

theorem trm (h : Terminates t) : Deduces ObjectLaw [] (Trm t) := by
  obtain ⟨v, hv⟩ := h
  have eq : Deduces ObjectLaw [Dvg t] (equal v.term t) :=
    Deduces.weaken (by simp) (Deduces.symm (result hv))
  have bot : Deduces ObjectLaw [Dvg t] (Dvg t) := Deduces.hyp (by simp)
  have no : Deduces ObjectLaw [Dvg t] (Trm v.term) :=
    Deduces.weaken (by simp) (Law.distinct v).object
  exact Deduces.impI (Deduces.mp no (Deduces.trans eq bot))

theorem valid_trm (M : Model) (t : Term) : sat M (seq (Trm t)) ↔ Terminates t := by
  rw [valid_seq]
  change (¬ FOL.holds (firstOrder M) Fin.elim0 (equal t .bot)) ↔ _
  rw [← valid_seq, valid_equal, eq_bot_iff]
  simp [Diverges, Terminates]

end Silmaril.Proofs.Logic.Isabelle.Logics.CCL.Adequacy
