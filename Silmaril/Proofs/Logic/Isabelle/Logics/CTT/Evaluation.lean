module

public import Silmaril.Logic.Isabelle.Logics.CTT.Sets

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.CTT

open Silmaril.Logic.Isabelle.Logics.CTT Sets
open Silmaril.Logic.TypeTheory.ExtensionalMLTT

universe u

variable {w : Bool} {k : Kind} (ρ : Env.{u})

@[simp] theorem push_tail (x : ZFSet.{u}) : push ρ x ∘ Nat.succ = ρ := rfl

@[simp] theorem push_head (x : ZFSet.{u}) : push ρ x 0 = x := rfl

@[simp] theorem push_succ (x : ZFSet.{u}) (i : ℕ) : push ρ x (i + 1) = ρ i := rfl

private theorem push_lift (x : ZFSet.{u}) (r : ℕ → ℕ) :
    push ρ x ∘ DeBruijn.lift r = push (ρ ∘ r) x := by
  funext i; cases i <;> rfl

theorem eval_rename (x : Expr w k) (r : ℕ → ℕ) :
    eval ρ (x.rename r) = eval (ρ ∘ r) x := by
  induction x generalizing ρ r <;> simp_all only [Expr.rename, eval, push_lift, Function.comp_apply]

private theorem eval_lift (x : ZFSet.{u}) (σ : ℕ → Term w) :
    eval (push ρ x) ∘ Expr.liftSub σ = push (eval ρ ∘ σ) x := by
  funext i
  cases i <;> simp [Expr.liftSub, eval, eval_rename]

theorem eval_subst (x : Expr w k) (σ : ℕ → Term w) :
    eval ρ (x.subst σ) = eval (eval ρ ∘ σ) x := by
  induction x generalizing ρ <;> simp_all only [Expr.subst, eval, eval_lift, Function.comp_apply]

theorem eval_one (x : Expr w k) (a : Term w) :
    eval ρ (x.one a) = eval (push ρ (eval ρ a)) x := by
  rw [Expr.one, eval_subst]
  congr 1
  funext i; cases i <;> rfl

theorem eval_two (x : Expr w k) (a b : Term w) :
    eval ρ (x.two a b) = eval (push (push ρ (eval ρ a)) (eval ρ b)) x := by
  rw [Expr.two, eval_subst]
  congr 1
  funext i
  match i with | 0 | 1 | _ + 2 => rfl

theorem eval_fibre1 (C : Ty w) (v : Term w) (x : ZFSet.{u}) :
    eval (push ρ x) (C.fibre 1 v) = eval (push ρ (eval (push ρ x) v)) C := by
  rw [Expr.fibre, eval_subst]
  congr 1
  funext i; cases i <;> rfl

theorem eval_fibre2 (C : Ty w) (v : Term w) (x y : ZFSet.{u}) :
    eval (push (push ρ x) y) (C.fibre 2 v) = eval (push ρ (eval (push (push ρ x) y) v)) C := by
  rw [Expr.fibre, eval_subst]
  congr 1
  funext i; cases i <;> rfl

theorem eval_num (n : ℕ) : eval ρ (Expr.num (w := w) n) = Silmaril.Logic.SetTheory.numeral n := by
  induction n <;> simp_all [Expr.num, eval, Silmaril.Logic.SetTheory.numeral, Silmaril.Logic.SetTheory.succ]

theorem weaken_sat {m : Unit} {j : Judgment true} (B : Ty true) (h : sat.{u} m j) :
    sat.{u} m (j.weaken B) := by
  cases j <;> intro ρ g
  case form => trivial
  all_goals simpa only [eval_rename] using h (ρ ∘ Nat.succ) g.1

end Silmaril.Proofs.Logic.Isabelle.Logics.CTT
