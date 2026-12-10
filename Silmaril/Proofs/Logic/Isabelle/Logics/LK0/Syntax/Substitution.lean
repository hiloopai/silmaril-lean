module

public import Silmaril.Logic.Isabelle.Logics.LK0.Syntax.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples

variable {t : Kind} {k m : ℕ} (M : Model)

private theorem lifted_cancel (ρ : Fin k → Fin m) (σ : Fin m → Term k)
    (h : ∀ i, σ (ρ i) = .var i) (i : Fin (k + 1)) :
    Expr.lift σ (UFOL.liftRename ρ i) = .var i := by
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [Expr.lift, UFOL.liftRename, h, Expr.shift, Expr.rename]

private theorem cancel (e : Expr t k) (ρ : Fin k → Fin m) (σ : Fin m → Term k)
    (h : ∀ i, σ (ρ i) = .var i) : (e.rename ρ).subst σ = e := by
  induction e generalizing m <;>
    have hh := lifted_cancel ρ σ h
  all_goals simp (disch := assumption) only [Expr.rename, Expr.subst, *]

theorem inst_shift (e : Expr t k) (a : Term k) : e.shift.inst a = e :=
  cancel e Fin.succ (Fin.cases a Expr.var) (fun _ => rfl)

theorem inst_new (p : Formula (k + 1)) :
    (p.rename (UFOL.liftRename Fin.succ)).inst (.var 0) = p :=
  cancel p _ _ (Fin.cases rfl (fun _ => rfl))

private theorem lift_rename (σ : Fin k → Fin m) (ρ : Fin m → M.carrier) (x : M.carrier) :
    Fin.cons x ρ ∘ UFOL.liftRename σ = Fin.cons x (ρ ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [UFOL.liftRename]

theorem eval_rename (e : Expr t k) (σ : Fin k → Fin m) (ρ : Fin m → M.carrier) :
    (e.rename σ).eval M ρ = e.eval M (ρ ∘ σ) := by
  induction e generalizing m <;>
    simp only [Expr.rename, Expr.eval, *, lift_rename, Function.comp_apply]

theorem eval_shift (e : Expr t k) (ρ : Fin k → M.carrier) (x : M.carrier) :
    e.shift.eval M (Fin.cons x ρ) = e.eval M ρ := by
  rw [Expr.shift, eval_rename]
  simp

private theorem lift_subst (σ : Fin k → Term m) (ρ : Fin m → M.carrier) (x : M.carrier) :
    (fun i => (Expr.lift σ i).eval M (Fin.cons x ρ)) =
      Fin.cons x (fun i => (σ i).eval M ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Expr.lift, Expr.eval, eval_shift]

theorem eval_subst (e : Expr t k) (σ : Fin k → Term m) (ρ : Fin m → M.carrier) :
    (e.subst σ).eval M ρ = e.eval M (fun i => (σ i).eval M ρ) := by
  induction e generalizing m <;> simp only [Expr.subst, Expr.eval, *, lift_subst]

theorem eval_inst (e : Expr t (k + 1)) (a : Term k) (ρ : Fin k → M.carrier) :
    (e.inst a).eval M ρ = e.eval M (Fin.cons (a.eval M ρ) ρ) := by
  rw [Expr.inst, eval_subst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Expr.eval]

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0
