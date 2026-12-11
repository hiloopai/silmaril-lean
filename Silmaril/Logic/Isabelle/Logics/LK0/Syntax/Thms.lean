module

public import Silmaril.Logic.Isabelle.Logics.LK0.Syntax.Defs
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Syntax.Coding
import Silmaril.Proofs.Logic.Isabelle.Logics.LK0.Syntax.Substitution

public section

namespace Silmaril.Logic.Isabelle.Logics.LK0.Expr

variable {t : Kind} {k m : ℕ}

theorem number_injective : Function.Injective (@number t k) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.expr_injective

theorem inst_shift (e : Expr t k) (a : Term k) : e.shift.inst a = e :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.inst_shift e a

theorem inst_new (p : Formula (k + 1)) :
    (p.rename (Institution.Examples.UFOL.liftRename Fin.succ)).inst (.var 0) = p :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.inst_new p

section

variable (M : DescriptionModel)

theorem interpret_rename (e : Expr t k) (σ : Fin k → Fin m) (ρ : Fin m → M.base.carrier) :
    (e.rename σ).interpret M ρ = e.interpret M (ρ ∘ σ) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.interpret_rename M e σ ρ

theorem interpret_shift (e : Expr t k) (ρ : Fin k → M.base.carrier) (x : M.base.carrier) :
    e.shift.interpret M (Fin.cons x ρ) = e.interpret M ρ :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.interpret_shift M e ρ x

theorem interpret_subst (e : Expr t k) (σ : Fin k → Term m) (ρ : Fin m → M.base.carrier) :
    (e.subst σ).interpret M ρ = e.interpret M (fun i => (σ i).interpret M ρ) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.interpret_subst M e σ ρ

theorem interpret_inst (e : Expr t (k + 1)) (a : Term k) (ρ : Fin k → M.base.carrier) :
    (e.inst a).interpret M ρ = e.interpret M (Fin.cons (a.interpret M ρ) ρ) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.interpret_inst M e a ρ

theorem interpret_cond (p : Formula k) (x y : Term k) (ρ : Fin k → M.base.carrier) :
    (p.interpret M ρ → (cond p x y).interpret M ρ = x.interpret M ρ) ∧
    (¬ p.interpret M ρ → (cond p x y).interpret M ρ = y.interpret M ρ) :=
  Silmaril.Proofs.Logic.Isabelle.Logics.LK0.interpret_cond M p x y ρ

theorem select_nonunique (p : M.base.carrier → Prop) (h : ¬ ∃! x, p x) : M.select p = M.fallback p := by
  unfold DescriptionModel.select
  rw [dite_eq_right h]

theorem select_spec (p : M.base.carrier → Prop) (h : ∃! x, p x) :
    p (M.select p) := by
  unfold DescriptionModel.select
  rw [dite_eq_left h]
  exact h.choose_spec.1

theorem interpretation_classical (ρ : Fin k → M.base.carrier) :
    ClassicalValuation (ops k) (interpret M ρ) :=
  ⟨id, fun _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl, fun _ _ => .rfl⟩

end

variable (M : Model)

theorem eval_rename (e : Expr t k) (σ : Fin k → Fin m) (ρ : Fin m → M.carrier) :
    (e.rename σ).eval M ρ = e.eval M (ρ ∘ σ) :=
  interpret_rename (DescriptionModel.fixed M) e σ ρ

theorem eval_shift (e : Expr t k) (ρ : Fin k → M.carrier) (x : M.carrier) :
    e.shift.eval M (Fin.cons x ρ) = e.eval M ρ :=
  interpret_shift (DescriptionModel.fixed M) e ρ x

theorem eval_subst (e : Expr t k) (σ : Fin k → Term m) (ρ : Fin m → M.carrier) :
    (e.subst σ).eval M ρ = e.eval M (fun i => (σ i).eval M ρ) :=
  interpret_subst (DescriptionModel.fixed M) e σ ρ

theorem eval_inst (e : Expr t (k + 1)) (a : Term k) (ρ : Fin k → M.carrier) :
    (e.inst a).eval M ρ = e.eval M (Fin.cons (a.eval M ρ) ρ) :=
  interpret_inst (DescriptionModel.fixed M) e a ρ

theorem describe_spec (p : M.carrier → Prop) (h : ∃! x, p x) :
    p (describe M p) := select_spec (DescriptionModel.fixed M) p h

theorem classicalValuation (ρ : Fin k → M.carrier) :
    ClassicalValuation (ops k) (eval M ρ) :=
  interpretation_classical (DescriptionModel.fixed M) ρ

end Silmaril.Logic.Isabelle.Logics.LK0.Expr
