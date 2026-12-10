module

public import Silmaril.Logic.Isabelle.Logics.LK0.Syntax.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0

open Silmaril.Logic.Isabelle.Logics.LK0
open Silmaril.Logic.Institution.Examples

variable {t : Kind} {k m : ℕ} (M : DescriptionModel)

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

private theorem lift_rename (σ : Fin k → Fin m) (ρ : Fin m → M.base.carrier) (x : M.base.carrier) :
    Fin.cons x ρ ∘ UFOL.liftRename σ = Fin.cons x (ρ ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [UFOL.liftRename]

theorem interpret_rename (e : Expr t k) (σ : Fin k → Fin m) (ρ : Fin m → M.base.carrier) :
    (e.rename σ).interpret M ρ = e.interpret M (ρ ∘ σ) := by
  induction e generalizing m <;>
    simp only [Expr.rename, Expr.interpret, *, lift_rename, Function.comp_apply]

theorem interpret_shift (e : Expr t k) (ρ : Fin k → M.base.carrier) (x : M.base.carrier) :
    e.shift.interpret M (Fin.cons x ρ) = e.interpret M ρ := by
  rw [Expr.shift, interpret_rename]
  simp

private theorem lift_subst (σ : Fin k → Term m) (ρ : Fin m → M.base.carrier) (x : M.base.carrier) :
    (fun i => (Expr.lift σ i).interpret M (Fin.cons x ρ)) =
      Fin.cons x (fun i => (σ i).interpret M ρ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Expr.lift, Expr.interpret, interpret_shift]

theorem interpret_subst (e : Expr t k) (σ : Fin k → Term m) (ρ : Fin m → M.base.carrier) :
    (e.subst σ).interpret M ρ = e.interpret M (fun i => (σ i).interpret M ρ) := by
  induction e generalizing m <;> simp only [Expr.subst, Expr.interpret, *, lift_subst]

theorem interpret_inst (e : Expr t (k + 1)) (a : Term k) (ρ : Fin k → M.base.carrier) :
    (e.inst a).interpret M ρ = e.interpret M (Fin.cons (a.interpret M ρ) ρ) := by
  rw [Expr.inst, interpret_subst]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Expr.interpret]

/-- The defining predicate of If is uniquely inhabited, regardless of fallback. -/
theorem interpret_cond (p : Formula k) (x y : Term k) (ρ : Fin k → M.base.carrier) :
    (p.interpret M ρ → (Expr.cond p x y).interpret M ρ = x.interpret M ρ) ∧
    (¬ p.interpret M ρ → (Expr.cond p x y).interpret M ρ = y.interpret M ρ) := by
  have single (a : M.base.carrier) : M.select (fun b => b = a) = a := by
    have h : ∃! b, b = a := ⟨a, rfl, fun _ hb => hb⟩
    unfold DescriptionModel.select
    rw [dite_eq_left h]
    exact h.choose_spec.1
  simp only [Expr.cond, Expr.interpret, interpret_shift, Fin.cons_zero]
  constructor <;> intro hp <;> simp [hp, single]

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0
