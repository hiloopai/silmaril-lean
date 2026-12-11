module

public import Silmaril.Logic.Isabelle.Logics.LK0.Native.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Native.Comparison
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Native.Substitution

/-! # Syntax and semantic comparisons with UFOL and Isabelle/FOL -/

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0.Native

open Institution.Examples
variable {k m : ℕ}

theorem ordinary_term (a : UFOL.Term signature k) : ordinary (term a) :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.ordinary_term a

theorem ordinary_formula (p : UFOL.Formula signature k) : ordinary (formula p) :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.ordinary_formula p

theorem read_term (a : UFOL.Term signature k) : read (term a) (ordinary_term a) = a :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.read_term a

theorem read_formula (p : UFOL.Formula signature k) :
    read (formula p) (ordinary_formula p) = FOL.Formula.ofUFOL p :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.read_formula p

theorem term_injective : Function.Injective (@term k) :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.term_injective

theorem formula_injective : Function.Injective (@formula k) :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.formula_injective

theorem formula_rename (p : UFOL.Formula signature k) (σ : Fin k → Fin m) :
    formula (p.rename σ) = (formula p).rename σ :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.formula_rename p σ

theorem formula_subst (p : UFOL.Formula signature k) (σ : Fin k → UFOL.Term signature m) :
    formula (p.subst σ) = (formula p).subst (term ∘ σ) :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.formula_subst p σ

theorem formula_inst (p : UFOL.Formula signature (k + 1)) (a : UFOL.Term signature k) :
    formula (p.inst a) = (formula p).inst (term a) :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.formula_inst p a

theorem eval_read {t} (M : Model) (ρ : Fin k → M.carrier) (e : Expr t k) (h : ordinary e) :
    eval M ρ (read e h) = e.eval M ρ :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.eval_read M ρ e h

/-- Ordinary syntax is independent of the behavior of descriptions. -/
theorem interpret_eq_eval {t} (M : DescriptionModel) (ρ : Fin k → M.base.carrier)
    (e : Expr t k) (h : ordinary e) : e.interpret M ρ = e.eval M.base ρ :=
  (Proofs.Logic.Isabelle.Logics.LK0.Native.interpret_read M ρ e h).symm.trans
    (eval_read M.base ρ e h)

theorem holds_formula (M : Model) (ρ : Fin k → M.carrier) (p : UFOL.Formula signature k) :
    (formula p).eval M ρ ↔ p.Holds M ρ :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.holds_formula M ρ p

theorem holds_read (M : Model) (ρ : Fin k → M.carrier) (p : Formula k) (h : ordinary p) :
    (FOL.Formula.toUFOL (read p h)).Holds M ρ ↔ p.eval M ρ :=
  (FOL.holds_toUFOL M ρ _).trans (eval_read M ρ p h).to_iff

theorem roundtrip (M : Model) (ρ : Fin k → M.carrier) (p : Formula k) (h : ordinary p) :
    (formula (FOL.Formula.toUFOL (read p h))).eval M ρ ↔ p.eval M ρ :=
  (holds_formula M ρ _).trans (holds_read M ρ p h)

theorem validIn (M : Model) (j : Consequence.FirstOrder.ND.Seq signature) :
    FirstOrder.sat M (judgment j) ↔ j.ValidIn M :=
  Proofs.Logic.Isabelle.Logics.LK0.Native.validIn M j

end Silmaril.Logic.Isabelle.Logics.LK0.Native
