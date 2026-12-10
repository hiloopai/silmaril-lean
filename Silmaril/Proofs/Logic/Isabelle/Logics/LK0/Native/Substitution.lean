module

public import Silmaril.Logic.Isabelle.Logics.LK0.Native.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Native

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Isabelle.Logics.LK0.Native
open Silmaril.Logic.Institution.Examples

variable {k m : ℕ}

private theorem term_rename (a : UFOL.Term signature k) (σ : Fin k → Fin m) :
    term (a.rename σ) = (term a).rename σ := by
  induction a <;> simp [term, UFOL.Term.rename, Expr.rename, *]

theorem formula_rename (p : UFOL.Formula signature k) (σ : Fin k → Fin m) :
    formula (p.rename σ) = (formula p).rename σ := by
  induction p generalizing m <;>
    simp [formula, ops, Ops.top, UFOL.Formula.rename, Expr.rename, term_rename, *]

private theorem term_subst (a : UFOL.Term signature k) (σ : Fin k → UFOL.Term signature m) :
    term (a.subst σ) = (term a).subst (term ∘ σ) := by
  induction a <;> simp [term, UFOL.Term.subst, Expr.subst, *]

private theorem lift_subst (σ : Fin k → UFOL.Term signature m) :
    term ∘ UFOL.liftSubst σ = Expr.lift (term ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [UFOL.liftSubst, Expr.lift, term, UFOL.Term.shift, Expr.shift, term_rename]

theorem formula_subst (p : UFOL.Formula signature k) (σ : Fin k → UFOL.Term signature m) :
    formula (p.subst σ) = (formula p).subst (term ∘ σ) := by
  induction p generalizing m <;>
    simp [formula, ops, Ops.top, UFOL.Formula.subst, Expr.subst, term_subst, lift_subst, *]

theorem formula_inst (p : UFOL.Formula signature (k + 1)) (a : UFOL.Term signature k) :
    formula (p.inst a) = (formula p).inst (term a) := by
  rw [UFOL.Formula.inst, formula_subst, Expr.inst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [term]

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Native
